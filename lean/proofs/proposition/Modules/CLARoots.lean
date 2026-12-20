import CLAKernel
import CLBSubPoly

namespace C207.ASub
noncomputable section
variable {R : Type*} [CommRing R] {q u v z : R}

def xx (q t : R) := 1 - (t-2*q)*Ring.inverse ((1-q)^2)
def yy (q d : R) := 1 + q*d*Ring.inverse ((1-q)^2*(1+q))

theorem units (hq : IsNilpotent q) : IsUnit (1-q) ∧ IsUnit (1+q) :=
  ⟨hq.isUnit_one_sub, by simpa using hq.neg.isUnit_one_sub⟩

theorem xe (hq : IsNilpotent q) (t : R) :
    (1-q)^2 * (1 - xx q t) = t-2*q := by
  rw [xx, sub_sub_cancel, mul_left_comm, Ring.mul_inverse_cancel _ ((units hq).1.pow 2), mul_one]

theorem ye (hq : IsNilpotent q) (d : R) :
    (1-q)^2*(1+q)*(yy q d - 1) = q*d := by
  rw [yy, add_sub_cancel_left, mul_left_comm,
    Ring.mul_inverse_cancel _ (((units hq).1.pow 2).mul (units hq).2), mul_one]

theorem xs (hq : IsNilpotent q) (u v : R) :
    (1-q)^2 * (xx q (u+q*v) + xx q (v+q*u) - 1) = (1+q)*(1+q-u-v) := by
  linear_combination -xe hq (u+q*v) - xe hq (v+q*u)

theorem xd (hq : IsNilpotent q) (u v : R) :
    (1-q) * (xx q (v+q*u) - xx q (u+q*v)) = u-v := by
  apply (units hq).1.mul_right_cancel
  linear_combination xe hq (u+q*v) - xe hq (v+q*u)

theorem xp (hq : IsNilpotent q) (huv : u*v=q) :
    (1-q)^2 * xx q (u+q*v) = (1-u)*(1-q*v) := by
  linear_combination -xe hq (u+q*v) - q * huv

theorem xprod (hq : IsNilpotent q) (huv : u*v=q) :
    xx q (u+q*v) * xx q (v+q*u) =
    yy q (1+q-u-v) * (xx q (u+q*v) + xx q (v+q*u) - 1) := by
  have h₁ : (1-q*v)*(1-q*u) = (1-q)^2*(1+q)*yy q (1+q-u-v) := by
    linear_combination q^2*huv - ye hq (1+q-u-v)
  have h₂ : (1-u)*(1-v) = 1+q-u-v := by linear_combination huv
  apply ((units hq).1.pow 4).mul_left_cancel
  rw [show (1-q)^4 = (1-q)^2 * (1-q)^2 by ring, mul_mul_mul_comm,
    xp hq huv, xp hq (show v*u=q by rw [mul_comm,huv]),
    mul_mul_mul_comm (1-u), h₁, h₂]
  linear_combination -(1-q)^2 * yy q (1+q-u-v) * xs hq u v

theorem yrel (hq : IsNilpotent q) (hz : z*(1+q)^2=q) (u v : R) :
    yy q (1+q-u-v) - 1 = z*(xx q (u+q*v)+xx q (v+q*u)-1) := by
  apply (((units hq).1.pow 2).mul (units hq).2).mul_right_cancel
  linear_combination ye hq (1+q-u-v) - z*(1+q)*xs hq u v - (1+q-u-v)*hz

theorem root_aux {x t y : R} (hy : y-1=z*(x+t-1)) (hp : x*t=y*(x+t-1)) :
    (1-y)*(x-y)+z*x*(x-1) = 0 := by
  linear_combination (y-x)*hy - z*hp

end
end C207.ASub
