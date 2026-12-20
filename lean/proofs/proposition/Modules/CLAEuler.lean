import CLAEulerBase

namespace C207
open Polynomial Euler Finset
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℚ R] {N : ℕ} {q r : R}

private theorem euler_diff (hr : IsNilpotent r) (f : Polynomial R) (a b c : R)
    (he : ∀ u, f.eval u - f.eval (q*u) = a*u + b*u^2 + c*(r*u*Ring.inverse (1-r*u)))
    (u : R) :
    (E (E f)).eval u - (E (E f)).eval (q*u) - a*u - 4*b*u^2 =
      c * BCert.term (u*r) := by
  let g := f - f.comp (C q * X) - C a * X - C b * X^2
  have hg : (1-C r * X)*g = C c * (C r * X) := by
    apply sub_eq_zero.mp
    apply poly_nat_zero _ 0
    intro i _
    have hi := (BCert.nil_prod hr (i : R)).isUnit_one_sub
    simp only [g,eval_sub,eval_mul,eval_comp,eval_one,eval_C,eval_X,eval_pow,he]
    linear_combination (c * (r * i)) * Ring.mul_inverse_cancel _ hi
  have h := eval_E hr hg u
  unfold g at h
  rw [E_residual] at h
  simpa only [eval_sub,eval_mul,eval_comp,eval_C,eval_X,eval_pow,eval_ofNat] using h

omit [Algebra ℚ R] in
private theorem sum_diff (q : R) (W : R → R) (n : ℕ) :
    ∑ j ∈ range n, (W (q^(j+1)) - W (q*q^(j+1))) = W q - W (q*q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← pow_succ']
    abel

theorem euler_sum (hq : q^N = 0) (hr : IsNilpotent r) (f : Polynomial R) (A B C : R)
    (hf : q * (derivative (X * derivative f)).eval q = 0)
    (he : ∀ u, f.eval u - f.eval (q*u) = A*u + B*u^2 + C*(r*u*Ring.inverse (1-r*u))) :
    A*q*(1+q)+4*B*q^2+C*(1-q^2)*(∑ j ∈ range N, BCert.term (q^(j+1)*r)) = 0 := by
  let W := fun u : R => (1-q^2) * (E (E f)).eval u - A*u*(1+q) - 4*B*u^2
  have hw : ∀ u, W u - W (q*u) = C*(1-q^2)*BCert.term (u*r) := by
    intro u
    unfold W
    linear_combination (1-q^2)*euler_diff hr f A B C he u
  have ht := sum_diff q W N
  simp only [hw,← Finset.mul_sum,hq,mul_zero] at ht
  have h0 : (E (E f)).eval 0 = 0 := by simp [E]
  have h1 : (E (E f)).eval q = 0 := by
    rw [E,eval_mul,eval_X]
    exact hf
  unfold W at ht
  rw [h0,h1] at ht
  linear_combination ht

end
end C207
