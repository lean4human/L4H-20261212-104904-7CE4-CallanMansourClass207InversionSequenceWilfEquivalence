import CLBTreeEq

namespace C207
noncomputable section
variable {R : Type*} [CommRing R] {N : ℕ} {z q r : R}

def xB (q v : R) := (1+q)*(1-v)*Ring.inverse (1-q*v)

def yB (N : ℕ) (z q v : R) := 1 + fB N z (xB q v)

def dB (q r : R) := -((1+q)^2)*Ring.inverse (1-2*q-2*q^2+q^3+q^2*r)

namespace BSub

theorem den_unit (hq : q^N = 0) (v : R) : IsUnit (1-q*v) := by
  have h : IsNilpotent (q*v) := ⟨N, by rw [mul_pow, hq, zero_mul]⟩
  exact h.isUnit_one_sub

theorem plus_unit (hq : q^N = 0) : IsUnit (1+q) := by
  simpa using den_unit hq (-1)

theorem root_unit (hq : q^N = 0) (r : R) : IsUnit (1-2*q-2*q^2+q^3+q^2*r) := by
  rw [show 1-2*q-2*q^2+q^3+q^2*r = 1-q*(2+2*q-q^2-q*r) by ring]
  exact den_unit hq _

theorem z_nil (hq : q^N = 0) (hz : z*(1+q)^2 = q) : z^N = 0 := by
  apply ((plus_unit hq).pow 2 |>.pow N).mul_left_cancel
  rw [mul_zero, mul_comm, ← mul_pow, hz, hq]

theorem x_mul (hq : q^N = 0) (v : R) : xB q v * (1-q*v) = (1+q)*(1-v) := by
  rw [xB, mul_assoc, Ring.inverse_mul_cancel _ (den_unit hq v), mul_one]

theorem d_mul (hq : q^N = 0) (r : R) :
    dB q r * (1-2*q-2*q^2+q^3+q^2*r) = -((1+q)^2) := by
  rw [dB, mul_assoc, Ring.inverse_mul_cancel _ (root_unit hq r), mul_one]

theorem zd (hq : q^N = 0) (hz : z*(1+q)^2 = q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0) : z*dB q r = r := by
  apply (root_unit hq r).mul_left_cancel
  linear_combination z * d_mul hq r - hz - hr

theorem f_shift {x y : R} (hz : z ^ N = 0) (hy : (1-z*x)*y = 1) :
    z * (1+fB N z y) =
      (1-z*x)*(1-x+z*x+z*x^2)*(1+fB N z x) +
      (1-x+z*x^2)*(z*allCount true N z - 1) := by
  have h : allCount true N z = 1 + fB N z 1 := by simp [allCount, fB]
  rw [h]
  linear_combination fB_eq hz hy

end BSub
end
end C207
