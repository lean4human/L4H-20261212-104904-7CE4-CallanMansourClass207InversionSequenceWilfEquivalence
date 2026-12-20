import CLBase
import CLTotal

namespace C207
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {w : List ℕ} {n x a : ℕ}

def aboveA (w : List ℕ) (a : ℕ) :=
  (sites false w).filter fun x => a < x ∧ x ∉ w

def tA (w : List ℕ) (y : R) : R := ∑ a ∈ sites false w, y ^ (aboveA w a).card

theorem tA_one (w : List ℕ) : tA w (1 : R) = ((sites false w).card : R) := by
  simp [tA]

theorem mem_siteA : a ∈ sites false w ↔ a ≤ top w ∧ legal false w a := by
  simp [sites]

theorem topA_cons : top (x :: w) = max x (top w) := rfl

theorem legalA_cons : legal false (x :: w) a ↔
    (∀ t ∈ w, ¬ bad false t x a) ∧ legal false w a := List.pairwise_cons

theorem sitesA_low (hw : w ∈ words false (n+1)) (hx : x < top w) :
    sites false (x :: w) = (sites false w).filter (fun a => a < x ∧ x ∉ w) := by
  ext a
  rw [mem_siteA,topA_cons,max_eq_right hx.le,legalA_cons,mem_filter,mem_siteA]
  constructor
  · rintro ⟨ha,hn,hl⟩
    have h := hn _ (top_mem hw)
    simp only [bad,Bool.false_eq_true,ite_false] at h
    have hax : a < x := by omega
    exact ⟨⟨ha,hl⟩,hax,fun hm => hn x hm (Or.inr (Or.inl ⟨rfl,hax⟩))⟩
  · rintro ⟨⟨ha,hl⟩,hax,hm⟩
    refine ⟨ha,?_,hl⟩
    intro t ht
    have hne : t ≠ x := fun h => hm (h ▸ ht)
    simp only [bad,Bool.false_eq_true,ite_false]
    omega

theorem flagA_low (hw : w ∈ words false (n+1)) (hx : x < top w) :
    flag false (x :: w) = 0 := by
  have hn : ¬ legal false (x :: w) (top (x :: w)) := by
    intro h
    have ha := mem_siteA.mpr ⟨le_rfl,h⟩
    rw [sitesA_low hw hx] at ha
    have he := (mem_filter.mp ha).2.1
    rw [topA_cons] at he
    omega
  simp [flag,hn]

theorem sitesA_repeat (hw : w ∈ words false (n+1)) (hl : legal false w (top w)) :
    sites false (top w :: w) = {top w} := by
  ext a
  rw [mem_siteA,topA_cons,max_self,legalA_cons,mem_singleton]
  constructor
  · rintro ⟨ha,hn,_⟩
    exact le_antisymm ha (le_of_not_gt fun h =>
      hn _ (top_mem hw) (Or.inr (Or.inl ⟨rfl,h⟩)))
  · rintro rfl
    refine ⟨le_rfl,?_,hl⟩
    intro t ht
    have h := le_top ht
    simp only [bad,Bool.false_eq_true,ite_false]
    omega

theorem flagA_repeat (hw : w ∈ words false (n+1)) (hl : legal false w (top w)) :
    flag false (top w :: w) = 1 := by
  have h : top w ∈ sites false (top w :: w) := by simp [sitesA_repeat hw hl]
  rw [flag,topA_cons,max_self,ite_eq_left (mem_siteA.mp h).2]

theorem tA_repeat (hw : w ∈ words false (n+1)) (hl : legal false w (top w)) (y : R) :
    tA (top w :: w) y = 1 := by
  have h : aboveA (top w :: w) (top w) = ∅ := by
    ext a
    simp only [aboveA,sitesA_repeat hw hl,mem_filter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨rfl,he,_⟩
    exact (lt_irrefl _ he)
  simp [tA,sitesA_repeat hw hl,h]

end
end C207
