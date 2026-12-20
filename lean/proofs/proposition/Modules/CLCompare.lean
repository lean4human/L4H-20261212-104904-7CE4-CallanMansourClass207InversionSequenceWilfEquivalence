import CLBFinal
import CLExtract

namespace C207
open Finset
noncomputable section

variable {R : Type} [CommRing R] {N : ℕ} {q z : R}

private theorem root_approx (q : R) (n : ℕ) :
    ∃ r c : R, q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = q^n*c := by
  induction n with
  | zero => exact ⟨0, q, by ring⟩
  | succ n ih =>
    obtain ⟨r,c,h⟩ := ih
    refine ⟨r-q^n*c, c*(2+2*q-q^2-2*q*r+q*(q^n*c)), ?_⟩
    rw [pow_succ]
    linear_combination h

theorem compare_root (hq : q^N = 0) :
    ∃ r : R, r^N = 0 ∧ q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0 := by
  obtain ⟨r,c,hr⟩ := root_approx q N
  rw [hq,zero_mul] at hr
  refine ⟨r,?_,hr⟩
  have h : (1-2*q-2*q^2+q^3+q^2*r)*r = -q := by linear_combination hr
  apply ((BSub.root_unit hq r).pow N).mul_left_cancel
  rw [mul_zero, ← mul_pow, h, neg_pow, hq, mul_zero]

private theorem compare_common {a b u : R} (hz : z*(1+q)^2 = q)
    (ha : (z*a-1)*u = q^3) (hb : (z*b-1)*u = q^3) :
    q^4 * (a-b) = 0 := by
  linear_combination (1+q)^2*((z*b-1)*ha - (z*a-1)*hb) - q^3*(a-b)*hz

theorem compare_counts
    (ha : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (N : ℕ) (q z r : R),
      q^N = 0 → z^N = 0 → z*(1+q)^2 = q →
      q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0 →
      (z * allCount false N z - 1) * (q^2*(1+q)^2+(1-q)^3*(1+q)^3*
        (∑ j ∈ range N, BCert.term (q^(j+1)*r))) = q^3) :
    ∀ n : ℕ, (words false (n+1)).card = (words true (n+1)).card := by
  apply extract_counts 4
  intro S _ _ m x y hx hy hxy
  obtain ⟨r,_,hr⟩ := compare_root hx
  exact compare_common hxy (ha S m x y r hx hy hxy hr) (b_final hx hxy hr)

end
end C207
