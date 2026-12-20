import CLAWeight
import CLATree

namespace C207
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {w : List ℕ} {n : ℕ}

theorem siteA_split (w : List ℕ) (f : ℕ → R) :
    (∑ a ∈ sites false w, f a) =
    (∑ a ∈ (sites false w).filter (· < top w), f a) + (flag false w : R) * f (top w) := by
  let S := (sites false w).filter (· < top w)
  by_cases h : legal false w (top w)
  · have he : sites false w = insert (top w) S := by
      ext a
      simp only [S, mem_insert, mem_filter, mem_siteA]
      constructor
      · rintro ⟨ha,hl⟩
        exact (lt_or_eq_of_le ha).elim (fun e => Or.inr ⟨⟨ha,hl⟩,e⟩) Or.inl
      · rintro (rfl | he)
        · exact ⟨le_rfl,h⟩
        · exact he.1
    conv_lhs => rw [he,sum_insert (by simp [S])]
    rw [flag, ite_eq_left h, Nat.cast_one, one_mul, add_comm]
  · have he : S = sites false w := by
      apply filter_true_of_mem
      intro a ha
      obtain ⟨ha,hl⟩ := mem_siteA.mp ha
      exact lt_of_le_of_ne ha (by rintro rfl; contradiction)
    change _ = (∑ a ∈ S, f a) + _
    rw [he, flag, ite_eq_right h, Nat.cast_zero, zero_mul, add_zero]

theorem siteA_sum (hw : w ∈ words false (n+1)) (z x y : R) :
    (∑ a ∈ sites false w, wA z x y (a :: w)) =
      x^(slack w+1) * ((1-y)*(flag false w : R) - (1-z*x)*tA w y) := by
  let S := (sites false w).filter (· < top w)
  have hlow : (∑ a ∈ S, wA z x y (a :: w)) =
      x^(slack w+1) * ((1-z*x)*((1-y)*(∑ a ∈ S, tA (a :: w) y) - (S.card : R))) := by
    rw [mul_sum, show (S.card : R) = ∑ _a ∈ S, (1:R) by simp, ← sum_sub_distrib,
        mul_sum, mul_sum]
    exact sum_congr rfl fun a ha => wA_lower hw z x y (mem_filter.mp ha).2
  have hr : (flag false w : R) * wA z x y (top w :: w) =
      (flag false w : R) * (x^(slack w+1) * (z*x-y)) := by
    by_cases h : legal false w (top w)
    · rw [wA_repeat hw z x y h]
    · simp [flag,h]
  have ht : tA w (1:R) = (S.card : R) + (flag false w : R) := by
    simpa [tA_one, S] using siteA_split w (fun _ => (1:R))
  rw [siteA_split, hlow, hr, tA_low_sum hw y, ht]
  ring

theorem highA_single (hw : w ∈ words false (n+1)) (z x y : R)
    {i : ℕ} (hi : i < slack w) :
    wA z x y ((top w+(i+1)) :: w) =
      x * ((1-z*x)*uA w y * (x^(slack w-1-i)*y^i) + (1-y)*x^(slack w-1-i)) := by
  have hs : slack ((top w+(i+1)) :: w) = slack w - 1 - i + 1 := by
    have ht := top_lt hw
    unfold slack at *
    rw [List.length_cons, topA_cons]
    omega
  have hu : uA ((top w+(i+1)) :: w) y = y^i * uA w y + (1-y) := by
    rw [uA, uA, tA_high (Nat.succ_pos i), Nat.succ_sub_one]
    linear_combination geom_sum_mul_neg y i
  rw [wA,hs,hu,flagA_high (Nat.succ_pos i),Nat.cast_one,pow_succ]
  ring

theorem highA_sum (hw : w ∈ words false (n+1)) (z x y : R) :
    (∑ i ∈ range (slack w), wA z x y ((top w+(i+1)) :: w)) =
    x * ((1-z*x)*uA w y*divPow x y (slack w) + (1-y)*divPow x 1 (slack w)) := by
  simp only [divPow, one_pow, mul_one, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => highA_single hw z x y (mem_range.mp hi)

theorem stepA (hw : w ∈ words false (n+1)) {z x y : R}
    (hk : (1-y)*(x-y) + z*x*(x-1) = 0) :
    (1-y) * (wA z x y w - z * ∑ a ∈ choices false w, wA z x y (a :: w)) =
    (1-z*x)*(1-y+z*x)*(y^slack w*uA w y) + z*x*(1-z*x)*1 -
      z*x*(1-x)*(2-y)*divPow x 1 (slack w) := by
  rw [splitA hw, siteA_sum hw, highA_sum hw, mul_one]
  exact wA_kernel hk (slack w) (tA w y) (flag false w : R)

end
end C207
