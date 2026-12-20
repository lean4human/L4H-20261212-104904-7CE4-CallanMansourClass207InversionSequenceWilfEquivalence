import CLAChoices
import CLATreeBase

namespace C207
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {w : List ℕ} {n : ℕ}

def uA (w : List ℕ) (y : R) := (1-y) * tA w y - 1

def wA (z x y : R) (w : List ℕ) :=
  x ^ slack w * ((1-z*x)*uA w y + z*x*(1-y)*(flag false w : R))

theorem wA_root (z x y : R) : wA z x y [0] = x * (z*x-y) := by
  have h : sites false [0] = {0} := by
    ext a
    simp [sites, top, legal]
  have ht : tA [0] y = 1 := by
    have he : aboveA [0] 0 = ∅ := by
      ext a
      simp [aboveA, h]
      omega
    simp [tA, h, he]
  have hf : flag false [0] = 1 := by simp [flag, legal]
  rw [wA, uA, ht, hf, show slack [0] = 1 from rfl, pow_one, Nat.cast_one]
  ring

theorem wA_lower (hw : w ∈ words false (n+1)) (z x y : R)
    {a : ℕ} (ha : a < top w) :
    wA z x y (a :: w) = x^(slack w+1) * ((1-z*x)*uA (a :: w) y) := by
  have hs : slack (a :: w) = slack w + 1 := by
    have ht := top_lt hw
    simp only [slack, List.length_cons, topA_cons, max_eq_right ha.le]
    omega
  simp [wA, hs, flagA_low hw ha]

theorem wA_repeat (hw : w ∈ words false (n+1)) (z x y : R)
    (hl : legal false w (top w)) :
    wA z x y (top w :: w) = x^(slack w+1) * (z*x-y) := by
  have hs : slack (top w :: w) = slack w + 1 := by
    have ht := top_lt hw
    simp only [slack, List.length_cons, topA_cons, max_self]
    omega
  rw [wA, hs, uA, tA_repeat hw hl, flagA_repeat hw hl, Nat.cast_one]
  ring

theorem wA_kernel {z x y : R} (hk : (1-y)*(x-y) + z*x*(x-1) = 0)
    (s : ℕ) (t h : R) :
    (1-y) * (x^s * ((1-z*x)*((1-y)*t-1) + z*x*(1-y)*h) -
      z * (x^(s+1) * ((1-y)*h - (1-z*x)*t) +
        x * ((1-z*x)*((1-y)*t-1)*divPow x y s + (1-y)*divPow x 1 s))) =
    (1-z*x)*(1-y+z*x)*(y^s*((1-y)*t-1)) + z*x*(1-z*x) -
      z*x*(1-x)*(2-y)*divPow x 1 s := by
  have hd : z*x*(1-y)*divPow x y s = (1-y+z*x)*(x^s-y^s) := by
    rw [← divPow_mul]
    linear_combination -divPow x y s * hk
  have he := divPow_one x s
  rw [pow_succ]
  linear_combination -(1-z*x)*((1-y)*t-1) * hd +
    z*x*(1-z*x)*he - z*x*divPow x 1 s * hk

end
end C207
