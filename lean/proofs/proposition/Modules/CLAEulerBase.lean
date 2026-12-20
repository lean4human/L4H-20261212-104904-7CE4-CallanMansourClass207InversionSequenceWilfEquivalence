import CLUnique
import CLBCertBase

namespace C207.Euler
open Polynomial
noncomputable section

variable {R : Type} [CommRing R]

def E (p : Polynomial R) : Polynomial R := X * derivative p

theorem E_add (p s : Polynomial R) : E (p+s) = E p + E s := by
  rw [E,E,E,map_add,mul_add]

theorem E_zero : E (0 : Polynomial R) = 0 := by simp [E]

theorem E_sub (p s : Polynomial R) : E (p-s) = E p - E s := by
  rw [E,E,E,map_sub,mul_sub]

theorem E_mul (p s : Polynomial R) : E (p*s) = E p * s + p * E s := by
  rw [E,E,E,derivative_mul]
  ring

theorem E_one : E (1 : Polynomial R) = 0 := by simp [E]

theorem E_c (a : R) (p : Polynomial R) : E (C a * p) = C a * E p := by
  rw [E_mul]
  simp [E]

theorem E_X : E (X : Polynomial R) = X := by simp [E]

theorem E_scale (q : R) (p : Polynomial R) :
    E (p.comp (C q * X)) = (E p).comp (C q * X) := by
  rw [E,E,derivative_comp,mul_comp,X_comp,derivative_mul,derivative_C,derivative_X]
  ring

theorem E_quad (b : R) : E (E (C b * X^2)) = 4 * C b * X^2 := by
  simp only [pow_two,E_mul,E_X]
  simp [E,derivative_mul]
  ring

theorem E_residual (q a b : R) (p : Polynomial R) :
    E (E (p - p.comp (C q * X) - C a * X - C b * X^2)) =
    E (E p) - (E (E p)).comp (C q * X) - C a * X - 4 * C b * X^2 := by
  rw [E_sub,E_sub,E_sub,E_sub,E_sub,E_sub,E_scale,E_scale,E_c,E_X,E_c,E_X,E_quad]

theorem rational_E {s y u v c : R}
    (h : (1-s)*y = c*s) (h1 : (0-s)*y + (1-s)*u = c*s)
    (h2 : (0-s)*y + (0-s)*u + ((0-s)*u + (1-s)*v) = c*s)
    (hs : IsNilpotent s) : v = c * BCert.term s := by
  apply (hs.isUnit_one_sub.pow 3).mul_left_cancel
  rw [mul_comm _ (c * BCert.term s),mul_assoc,BCert.term_mul hs]
  linear_combination (1-s)^2 * h2 + 2*s*(1-s) * h1 + (s*(1-s)+2*s^2) * h

theorem eval_E {r c : R} (hr : IsNilpotent r) {g : Polynomial R}
    (h : (1-C r * X)*g = C c * (C r * X)) (u : R) :
    (E (E g)).eval u = c * BCert.term (u*r) := by
  have h1 := congrArg E h
  rw [E_mul,E_sub,E_one,E_c,E_X,E_c,E_c,E_X] at h1
  have h2 := congrArg E h1
  rw [E_add,E_mul,E_mul,E_sub,E_zero,E_sub,E_one,E_c,E_X,E_c,E_c,E_X] at h2
  rw [mul_comm u r]
  apply rational_E (s := r*u) (y := g.eval u) (u := (E g).eval u)
    _ _ _ (BCert.nil_prod hr u)
  · simpa only [eval_mul,eval_sub,eval_one,eval_C,eval_X] using congrArg (eval u) h
  · simpa only [eval_mul,eval_add,eval_sub,eval_one,eval_zero,eval_C,eval_X] using
      congrArg (eval u) h1
  · simpa only [eval_mul,eval_add,eval_sub,eval_one,eval_zero,eval_C,eval_X] using
      congrArg (eval u) h2

end
end C207.Euler
