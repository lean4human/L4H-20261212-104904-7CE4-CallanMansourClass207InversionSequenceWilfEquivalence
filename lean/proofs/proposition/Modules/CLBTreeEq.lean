import CLBTreeSum

namespace C207

open Finset BTree
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {N : ℕ} {z x v : R}

def fB (N : ℕ) (z x : R) :=
  total true N z (fun w => x ^ (slack w + flag true w - 1))

namespace BTree

theorem peak_eq (hz : z ^ N = 0) (x y : R) :
    (x-y) * total true N z (peak x y) =
      z * (x-y) + z * (x * fB N z x - y * fB N z y) := by
  have h := total_congr (b := true) (N := N) (z := z)
    (fun _ _ hw => peak_local hw x y)
  rw [total_mul, total_sub, total_mul, total_mul] at h
  have hr : peak x y [0] = 1 := by
    simp [peak, flag, slack, top, lower, legal]
  rw [total_step hz, hr]
  change _ = z * (x-y) + z * (x * total true N z (weight x) - y * total true N z (weight y))
  rw [← h]
  ring

theorem join_eq (hz : z ^ N = 0) (hv : (1 - z*x)*v = 1) :
    fB N z x =
      (x-1) * total true N z (peak x 1) + total true N z (peak x v) := by
  have h := total_congr (b := true) (N := N) (z := z)
    (fun _ _ hw => valley_local hw hv)
  rw [total_mul, total_sub, total_add, total_add, total_mul] at h
  have hr : valley x v [0] = 0 := by simp [valley, flag, top, legal]
  have hs := total_step (b := true) hz (valley x v)
  rw [hr, mul_zero, zero_add, h] at hs
  change total true N z (weight x) = _
  linear_combination hs

theorem eliminate {a b c p q : R} (hv : (1 - z*x)*v = 1)
    (hs : a = (x-1)*p + q)
    (h₁ : (x-1)*p = z*(x-1) + z*(x*a - 1*b))
    (h₂ : (x-v)*q = z*(x-v) + z*(x*a - v*c)) :
    z * c = (1 - z*x) * (1 - x + z*x + z*x^2) * a +
      z * (1 - x + z*x^2) * (b - x) := by
  have h : z*v*c = z*(x-v) + z*x*a - (x-v)*(a - (z*(x-1) + z*(x*a - b))) := by
    linear_combination h₂ + (x-v) * (hs + h₁)
  linear_combination (1-z*x) * h + (a - z*x*a + z*b - z*x - z*c) * hv

end BTree

theorem fB_eq (hz : z ^ N = 0) (hv : (1 - z*x)*v = 1) :
    z * fB N z v = (1 - z*x) * (1 - x + z*x + z*x^2) * fB N z x +
      z * (1 - x + z*x^2) * (fB N z 1 - x) :=
  BTree.eliminate hv (join_eq hz hv) (peak_eq hz x 1) (peak_eq hz x v)

end
end C207
