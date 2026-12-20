import CLATreeBase
import CLATreeRank

namespace C207
open Finset
open scoped Classical

variable {R : Type*} [CommRing R] {w : List ℕ} {n x a : ℕ}

theorem aboveA_low (hw : w ∈ words false (n+1)) (hx : x < top w) (hu : x ∉ w) (a : ℕ) :
    aboveA (x :: w) a = (aboveA w a).filter (· < x) := by
  ext t
  simp only [aboveA,sitesA_low hw hx,mem_filter,List.mem_cons]
  constructor
  · rintro ⟨⟨ht,hx',_⟩,ha,h⟩
    exact ⟨⟨ht,ha,fun hh => h (Or.inr hh)⟩,hx'⟩
  · rintro ⟨⟨ht,ha,hm⟩,hlt⟩
    exact ⟨⟨ht,hlt,hu⟩,ha,fun h => h.elim hlt.ne hm⟩

private theorem tA_low_single (hw : w ∈ words false (n+1)) (hx : x < top w) (y : R) :
    tA (x :: w) y = ∑ a ∈ sites false w,
      if a < x ∧ x ∉ w then y ^ ((aboveA w a).filter (· < x)).card else 0 := by
  rw [tA, sitesA_low hw hx, ← sum_filter]
  refine sum_congr rfl ?_
  intro a ha
  rw [aboveA_low hw hx (mem_filter.mp ha).2.2]

private theorem tA_low_flip (hw : w ∈ words false (n+1)) (a : ℕ) (y : R) :
    (∑ x ∈ (sites false w).filter (· < top w),
      if a < x ∧ x ∉ w then y ^ ((aboveA w a).filter (· < x)).card else 0) =
      ∑ i ∈ range (aboveA w a).card, y^i := by
  have hset : ((sites false w).filter (· < top w)).filter (fun x => a < x ∧ x ∉ w) =
      aboveA w a := by
    ext x
    simp only [aboveA,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hx,ha,hn⟩
      have hne : x ≠ top w := fun h => hn (h.symm ▸ top_mem hw)
      exact ⟨⟨hx,lt_of_le_of_ne (mem_siteA.mp hx).1 hne⟩,ha,hn⟩
  rw [← sum_filter, hset, rankA_lt]

theorem tA_low_sum (hw : w ∈ words false (n+1)) (y : R) :
    (1-y) * (∑ x ∈ (sites false w).filter (· < top w), tA (x :: w) y) =
      tA w 1 - tA w y := by
  have hsum := sum_congr (s₁ := (sites false w).filter (· < top w)) rfl
    (fun x hx => tA_low_single hw (mem_filter.mp hx).2 y)
  rw [hsum,sum_comm,tA,tA,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro a _
  rw [tA_low_flip hw a y, one_pow,mul_comm,geom_sum_mul_neg]

end C207
