import CLUnique
import CLBSub
import CLBCert

namespace C207
open Finset BCert
noncomputable section

variable {R : Type} [CommRing R] {N : ℕ} {q z r : R}

namespace BFinal

theorem p_value (hq : IsNilpotent q) (hs : IsNilpotent r)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0) :
    p q r * ((1-q)^3*(1+q)) = -(q^2) := by
  apply ((hq.isUnit_one_sub.mul hs.isUnit_one_sub).mul
    (nil_prod hq r).isUnit_one_sub).mul_left_cancel
  linear_combination (1-q)^3*(1+q) * p_mul hq hs + q*(1-q)*hr

theorem cancel_d {a c : R} (hq : q^N = 0) (hz : z*(1+q)^2 = q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0)
    (h : r*a - dB q r*c = 0) : z*a = c := by
  apply ((BSub.plus_unit hq).pow 2).mul_left_cancel
  linear_combination -(1-2*q-2*q^2+q^3+q^2*r)*(h + a*BSub.zd hq hz hr) +
    (z*a-c)*BSub.d_mul hq r

theorem finish {a c s : R} (hz : z*(1+q)^2 = q)
    (hp : a*((1-q)^3*(1+q)) = -(q^2)) (h : z*a = c*(a-s)) :
    c * (q^2*(1+q)^2+(1-q)^3*(1+q)^3*s) = q^3 := by
  linear_combination (1-q)^3*(1+q)^3*h - (z-c)*(1+q)^2*hp + q^2*hz

variable [Algebra ℚ R]

theorem compare_at_one {c : R} (hq : q^N = 0) (hs : IsNilpotent r)
    (hy : ∀ v, r*(1-q*v)^3*yB N z q (q*v) -
      (1-q^2*v)*(r-v)*(1-q*r*v)*yB N z q v = c*(1-q)^2*v*(1-q*v)) :
    r*p q r - c*Z N q r 1 = 0 := by
  let F := fun v => r*p q r*yB N z q v - c*Z N q r v
  have hp : ∃ P : Polynomial R, ∀ v, F v = P.eval v := by
    obtain ⟨P,hP⟩ := yB_poly hq z
    obtain ⟨Q,hQ⟩ := BCert.poly hq r
    refine ⟨Polynomial.C (r*p q r)*P - Polynomial.C c*Q, fun v => ?_⟩
    simp only [F, hP, hQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  have he : ∀ v, r*(1-q*v)^3*F (q*v) = (1-q^2*v)*(r-v)*(1-q*r*v)*F v := by
    intro v
    have hm := BCert.main hq hs v
    unfold BCert.d at hm
    unfold F
    linear_combination r*p q r*hy v - c*hm
  simpa only [F, yB_one, mul_one] using unique_zero ⟨N,hq⟩ hs F hp he

end BFinal

theorem b_final [Algebra ℚ R] (hq : q^N = 0) (hz : z*(1+q)^2 = q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0) :
    (z * allCount true N z - 1) * (q^2*(1+q)^2+(1-q)^3*(1+q)^3*
      (∑ j ∈ range N, BCert.term (q^(j+1)*r))) = q^3 := by
  have hs : IsNilpotent r := by
    rw [← BSub.zd hq hz hr]
    exact nil_prod ⟨N,BSub.z_nil hq hz⟩ _
  have h := BFinal.compare_at_one hq hs (yB_eq hq hz hr)
  rw [BCert.endpoint hq hs, mul_assoc (dB q r)] at h
  exact BFinal.finish hz (BFinal.p_value ⟨N,hq⟩ hs hr) (BFinal.cancel_d hq hz hr h)

end
end C207
