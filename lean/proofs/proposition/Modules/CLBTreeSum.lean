import CLBTree

namespace C207.BTree
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {z x v : R} {n : ℕ} {w : List ℕ}

def weight (x : R) (w : List ℕ) := x ^ (slack w + flag true w - 1)

def peak (x y : R) (w : List ℕ) :=
  if flag true w = 1 then x ^ (slack w - 1) * y ^ (lower w).card else 0

def valley (x y : R) (w : List ℕ) :=
  if flag true w = 0 then x ^ (slack w - 1) * y ^ (lower w).card else 0

theorem telescope (f g : ℕ → R) {a b : ℕ} (h : a ≤ b)
    (hd : ∀ i ∈ Ico a b, f i = g i - g (i + 1)) :
    ∑ i ∈ Ico a b, f i = g a - g b := by
  calc
    _ = ∑ i ∈ Ico a b, (g i - g (i + 1)) := sum_congr rfl hd
    _ = g a - g b := by
      clear hd
      induction b, h using Nat.le_induction with
      | base => simp
      | succ b h ih => rw [sum_Ico_succ_top h, ih]; ring

theorem split_sum (hw : w ∈ words true (n + 1)) (f : ℕ → R) :
    ∑ i ∈ choices true w, f i =
      ∑ i ∈ lower w, f i + ∑ i ∈ Ico (start w) (w.length + 1), f i := by
  rw [split_choices (top_lt hw), sum_union]
  exact disjoint_left.mpr fun i hi hj =>
    (mem_lower.mp hi).1.not_ge (le_trans start_le.1 (mem_Ico.mp hj).1)

theorem peak_local (hw : w ∈ words true (n + 1)) (x y : R) :
    (x - y) * ∑ i ∈ choices true w, peak x y (i :: w) =
      x * weight x w - y * weight y w := by
  have ht := top_lt hw
  have hs : start w ≤ top w + 1 := start_le.2
  have hsl : w.length + 1 - start w = slack w + flag true w - 1 + 1 := by
    unfold slack start flag
    split <;> omega
  rw [split_sum hw, sum_eq_zero (s := lower w), zero_add, mul_sum]
  · let g := fun i => x ^ (w.length + 1 - i) * y ^ (i - start w)
    calc
      _ = g (start w) - g (w.length + 1) := by
        refine telescope _ _ (by omega) ?_
        intro i hi
        obtain ⟨ha,hb⟩ := mem_Ico.mp hi
        obtain ⟨h₁,h₂,h₃⟩ := high_step (top_mem hw) ha
        simp only [peak, h₁, h₂, h₃, ite_true, g]
        rw [show i + 1 - start w = i - start w + 1 by omega,
          show w.length + 1 - (i+1) = w.length - i by omega,
          show w.length + 1 - i - 1 = w.length - i by omega,
          show w.length + 1 - i = w.length - i + 1 by omega,
          pow_succ, pow_succ]
        ring
      _ = _ := by simp [g, hsl, weight, pow_succ, mul_comm]
  · intro i hi
    simp [peak, (low_step ht.le (top_mem hw) hi).2.1]

theorem valley_children (hw : w ∈ words true (n + 1)) (hv : (1 - z*x)*v = 1) :
    z * ∑ i ∈ choices true w, valley x v (i :: w) =
      x ^ (slack w - 1) * v ^ (lower w).card - x ^ (slack w - 1) := by
  have ht := top_lt hw
  obtain ⟨a,ha,he⟩ := lower_interval (top_mem hw)
  rw [split_sum hw, sum_eq_zero (s := Ico _ _), add_zero, he, mul_sum]
  · let g := fun i => x ^ (slack w - 1) * v ^ (top w - i)
    calc
      _ = g a - g (top w) := by
        refine telescope _ _ ha ?_
        intro i hi
        have hi' := (mem_Ico.mp hi).2
        obtain ⟨h₁,h₂,h₃⟩ := low_step ht.le (top_mem hw) (show i ∈ lower w by rwa [he])
        simp only [valley, h₁, h₂, h₃, ite_true, Nat.add_sub_cancel, g]
        have hs : slack w - 1 + 1 = slack w := by unfold slack; omega
        rw [show top w - i = top w - (i+1) + 1 by omega, pow_succ v]
        have hp : x ^ slack w = x ^ (slack w - 1) * x := by rw [← pow_succ, hs]
        rw [hp]
        linear_combination -(x ^ (slack w - 1) * v ^ (top w - (i+1))) * hv
      _ = _ := by simp [g, Nat.card_Ico]
  · intro i hi
    simp [valley, (high_step (top_mem hw) (mem_Ico.mp hi).1).2.1]

theorem valley_local (hw : w ∈ words true (n + 1)) (hv : (1 - z*x)*v = 1) :
    z * ∑ i ∈ choices true w, valley x v (i :: w) =
      (x - 1) * peak x 1 w + peak x v w + valley x v w - weight x w := by
  rw [valley_children hw hv]
  have ht := top_lt hw
  have hs : slack w - 1 + 1 = slack w := by unfold slack; omega
  have hp : x ^ slack w = x ^ (slack w - 1) * x := by rw [← pow_succ, hs]
  unfold peak valley weight flag
  split <;> simp [hp]
  ring

end
end C207.BTree
