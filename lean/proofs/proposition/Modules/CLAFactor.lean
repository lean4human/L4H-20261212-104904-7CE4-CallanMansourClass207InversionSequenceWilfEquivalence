import CLADiff
import CLBCert

namespace C207.ASub
noncomputable section
variable {R : Type*} [CommRing R] {N : ℕ} {q r u v z : R}

def part (r u : R) := r*u*Ring.inverse (1-r*u)

theorem den_unit (hq : IsNilpotent q) (u v : R) : IsUnit (den q u v) := by
  rw [show den q u v = 1-q*(2+2*q-q^2-u-v) by unfold den; ring]
  exact (BCert.nil_prod hq _).isUnit_one_sub

theorem den_r (huv : u*v=q) (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2=0) :
    den q u v * r = -q*(1-r*u)*(1-r*v) := by
  unfold den
  linear_combination hr + q*r^2*huv

theorem den_part (hs : IsNilpotent r) (huv : u*v=q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2=0) :
    den q u v * (part r u-part r v) = -q*(u-v) := by
  have hp (x : R) : (1-r*x)*part r x = r*x := by
    rw [part, mul_left_comm, Ring.mul_inverse_cancel _ (BCert.nil_prod hs x).isUnit_one_sub,
      mul_one]
  apply ((BCert.nil_prod hs u).isUnit_one_sub.mul
    (BCert.nil_prod hs v).isUnit_one_sub).mul_left_cancel
  linear_combination den q u v*(1-r*v)*hp u - den q u v*(1-r*u)*hp v +
    (u-v)*den_r huv hr

def g1 (q c : R) := -q*(1+q)^2*(q-(1-q)^2*c)
def g2 (q : R) := q^2*(1+q)
def g3 (q c : R) := (1-q)^4*(1+q)^3*c

def rhs (q r c u : R) := g1 q c*u + g2 q*u^2 + g3 q c*part r u

theorem factor_aux (a b q u v c D F H : R)
    (hd : D = a^2*b-q*(b-u-v))
    (hf : D*F=(u-v)*(b-u-v)*(b*D + a^2*b^2*c))
    (hh : D*H = -q*(u-v)) :
    D*(-q^2*F) = D*(-q*b^2*(q-a^2*c)*(u-v)+q^2*b*(u^2-v^2)+a^4*b^3*c*H) := by
  linear_combination -q^2*hf - a^4*b^3*c*hh - q*b^2*a^2*c*(u-v)*hd

theorem factor (hq : IsNilpotent q) (hs : IsNilpotent r) (hz : z*(1+q)^2=q)
    (hz0 : z^N=0) (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2=0) (huv : u*v=q) :
    -q^2*((1-q)^3*(ff N z (xx q (u+q*v))-ff N z (xx q (v+q*u)))) =
    rhs q r (z*allCount false N z-1) u - rhs q r (z*allCount false N z-1) v := by
  apply (den_unit hq u v).mul_left_cancel
  have hh := factor_aux (1-q) (1+q) q u v _ (den q u v) _ _ rfl
    (scaled_diff hq hz hz0 huv) (den_part hs huv hr)
  unfold rhs g1 g2 g3
  linear_combination hh

end
end C207.ASub
