import CLBase

namespace C207
open Finset
open scoped Classical
noncomputable section

variable {b : Bool} {n x : ℕ} {w : List ℕ}

theorem le_top (hx : x ∈ w) : x ≤ top w := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    rw [show top (a :: w) = max a (top w) from rfl]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem word_bounds (hw : w ∈ words b n) :
    w.length = n ∧ ∀ a ∈ w, a < n := by
  induction n generalizing w with
  | zero =>
    simp only [words, mem_singleton] at hw
    simp [hw]
  | succ n ih =>
    rw [words, mem_biUnion] at hw
    obtain ⟨u, hu, h⟩ := hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    obtain ⟨hl, hb⟩ := ih hu
    refine ⟨by simp [hl], fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | he
    · simpa only [hl] using mem_range.mp (mem_filter.mp ha).1
    · exact Nat.lt_succ_of_lt (hb c he)

theorem top_mem (hw : w ∈ words b (n+1)) : top w ∈ w := by
  have h : w ≠ [] := by
    have e := (word_bounds hw).1
    rintro rfl
    simp at e
  clear hw
  induction w with
  | nil => exact (h rfl).elim
  | cons a u ih =>
    rw [show top (a :: u) = max a (top u) from rfl]
    rcases le_total (top u) a with ha | ha
    · simp [max_eq_left ha]
    · by_cases he : u = []
      · simp [he, top]
      rw [max_eq_right ha]
      exact List.mem_cons_of_mem a (ih he)

theorem top_lt (hw : w ∈ words b (n+1)) : top w < w.length := by
  rw [(word_bounds hw).1]
  exact (word_bounds hw).2 _ (top_mem hw)

variable {R : Type*} [CommRing R] {N : ℕ} {z : R}

theorem words_sum (b : Bool) (n : ℕ) (f : List ℕ → R) :
    (∑ w ∈ words b (n+1), f w) =
      ∑ w ∈ words b n, ∑ x ∈ choices b w, f (x :: w) := by
  rw [words, sum_biUnion]
  · apply sum_congr rfl
    intro u _
    exact sum_image (fun a _ c _ h => (List.cons.inj h).1)
  · intro u _ v _ h
    apply disjoint_left.mpr
    intro w hu hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hu
    obtain ⟨c, _, he⟩ := mem_image.mp hv
    exact h (List.cons.inj he).2.symm

theorem total_step (hz : z^N = 0) (f : List ℕ → R) :
    total b N z f = z * f [0] + z * total b N z
      (fun w => ∑ x ∈ choices b w, f (x :: w)) := by
  let F := fun n : ℕ => z^(n+1) * ∑ w ∈ words b (n+1), f w
  have h0 : F 0 = z * f [0] := by
    have hnil : choices b [] = {0} := by
      ext x
      simp [choices, legal]
    simp [F, words, hnil]
  have he : F N = 0 := by simp [F, pow_succ, hz]
  have hs := sum_range_succ F N
  rw [he, add_zero, sum_range_succ', h0, add_comm] at hs
  unfold total
  rw [← hs, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp [F]
  rw [words_sum b (i+1), pow_succ z (i+1), mul_comm _ z, mul_assoc]

theorem total_congr {f g : List ℕ → R}
    (h : ∀ n, ∀ w ∈ words b (n+1), f w = g w) :
    total b N z f = total b N z g := by
  unfold total
  refine sum_congr rfl fun i _ => congrArg _ ?_
  exact sum_congr rfl (h i)

theorem total_add (f g : List ℕ → R) :
    total b N z (fun w => f w + g w) = total b N z f + total b N z g := by
  simp only [total, sum_add_distrib, mul_add]

theorem total_sub (f g : List ℕ → R) :
    total b N z (fun w => f w - g w) = total b N z f - total b N z g := by
  simp only [total, sum_sub_distrib, mul_sub]

theorem total_mul (c : R) (f : List ℕ → R) :
    total b N z (fun w => c * f w) = c * total b N z f := by
  simp only [total, ← mul_sum]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end
end C207
