import CLTotal

namespace C207
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {w : List ℕ} {n : ℕ}

theorem legalAbove {a : ℕ} (ha : top w < a) : legal false w a := by
  have aux : ∀ u : List ℕ, (∀ t ∈ u, t < a) → legal false u a := by
    intro u
    induction u with
    | nil => simp [legal]
    | cons c u ih =>
      intro h
      refine List.pairwise_cons.mpr ⟨fun t ht => ?_, ih (fun t ht =>
        h t (List.mem_cons_of_mem _ ht))⟩
      have he := h t (List.mem_cons_of_mem _ ht)
      simp only [bad, Bool.false_eq_true, ite_false]
      omega
  exact aux w fun _ h => lt_of_le_of_lt (le_top h) ha

theorem splitA (hw : w ∈ words false (n+1)) (f : ℕ → R) :
    (∑ a ∈ choices false w, f a) = (∑ a ∈ sites false w, f a) +
      ∑ i ∈ range (slack w), f (top w + (i+1)) := by
  let g := fun i : ℕ => top w + (i+1)
  have ht := top_lt hw
  have he : choices false w = sites false w ∪ (range (slack w)).image g := by
    ext a
    simp only [choices, sites, mem_filter, mem_range, mem_union, mem_image, slack, g]
    constructor
    · rintro ⟨ha,hl⟩
      by_cases h : a ≤ top w
      · exact Or.inl ⟨by omega,hl⟩
      · exact Or.inr ⟨a-top w-1,by omega,by omega⟩
    · rintro (⟨ha,hl⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨by omega,hl⟩
      · exact ⟨by omega,legalAbove (by omega)⟩
  have hd : Disjoint (sites false w) ((range (slack w)).image g) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    have h := mem_range.mp (mem_filter.mp ha).1
    unfold g at h
    omega
  rw [he, sum_union hd, sum_image]
  intro i _ j _ h
  unfold g at h
  omega

def divPow (x y : R) (s : ℕ) := ∑ i ∈ range s, x^(s-1-i) * y^i

theorem divPow_mul (x y : R) (s : ℕ) :
    (x-y) * divPow x y s = x^s - y^s := by
  have he : divPow x y s = ∑ i ∈ range s, y^i * x^(s-1-i) := by
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  linear_combination -geom_sum₂_mul y x s

theorem divPow_one (x : R) (s : ℕ) :
    x^s = 1 + (x-1) * divPow x 1 s := by
  rw [divPow_mul, one_pow]
  ring

end
end C207
