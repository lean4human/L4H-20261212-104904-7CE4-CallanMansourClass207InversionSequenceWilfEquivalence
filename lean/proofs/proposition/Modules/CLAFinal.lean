import CLAPoly
import CLAEuler
import CLSep
import CLBSub

namespace C207
open Polynomial Finset
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℚ R] {N : ℕ} {q r z : R}

namespace ASub

omit [Algebra ℚ R] in
theorem gap_poly (hs : IsNilpotent r) (q c : R) (f : Polynomial R) :
    ∃ P : Polynomial R, ∀ u, f.eval u - f.eval (q*u) - rhs q r c u = P.eval u := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨Q,hQ⟩ := BSub.inv_poly (N := k) (P := C r * X) (by
    intro v
    simp [mul_pow,hk])
  refine ⟨f - f.comp (C q*X) -
    (C (g1 q c)*X + C (g2 q)*X^2 + C (g3 q c)*(C r*X*Q)), fun u => ?_⟩
  have he := hQ u
  simp only [eval_mul,eval_C,eval_X] at he
  simp only [rhs,part,eval_sub,eval_comp,eval_mul,eval_C,eval_X,eval_add,eval_pow,he]

theorem force (hq : IsNilpotent q) (hs : IsNilpotent r) (hz : z*(1+q)^2=q)
    (hz0 : z^N=0) (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2=0)
    {f : Polynomial R} {c : R}
    (hf : ∀ u v : R, u*v=q^2 → value N z q (u+v)=f.eval u+f.eval v+c) :
    ∀ u, f.eval u - f.eval (q*u) = rhs q r (z*allCount false N z-1) u := by
  let d := z*allCount false N z-1
  let F := fun u => f.eval u - f.eval (q*u) - rhs q r d u
  have he : ∀ u v, u*v=q → IsUnit u → F u = F v := by
    intro u v huv _
    have hx := hf u (q*v) (by linear_combination q * huv)
    have ht := hf v (q*u) (by linear_combination q * huv)
    unfold value at hx ht
    unfold F d
    linear_combination -hx + ht + factor hq hs hz hz0 hr huv
  have h0 : F 0 = 0 := by simp [F,rhs,part]
  exact fun u => sub_eq_zero.mp (separate_zero q F (gap_poly hs q d f) h0 he u)

omit [Algebra ℚ R] in
theorem finish (hq : IsNilpotent q) (c s : R)
    (h : g1 q c*q*(1+q)+4*g2 q*q^2+g3 q c*(1-q^2)*s=0) :
    c*(q^2*(1+q)^2+(1-q)^3*(1+q)^3*s)=q^3 := by
  apply (((units hq).1.pow 2).mul (units hq).2).mul_left_cancel
  unfold g1 g2 g3 at h
  linear_combination h

end ASub

open ASub

theorem a_final (hq : q^N=0) (hz0 : z^N=0) (hz : z*(1+q)^2=q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2=0) :
    (z * allCount false N z - 1) * (q^2*(1+q)^2+(1-q)^3*(1+q)^3*
      (∑ j ∈ range N, BCert.term (q^(j+1)*r))) = q^3 := by
  have hs : IsNilpotent r := by
    rw [← BSub.zd hq hz hr]
    exact BCert.nil_prod ⟨N,hz0⟩ _
  obtain ⟨f,c,hf,he⟩ := cheb hz0 (show IsNilpotent q from ⟨N,hq⟩)
  let d := z*allCount false N z-1
  exact finish ⟨N,hq⟩ d _ (euler_sum hq hs f (g1 q d) (g2 q) (g3 q d) he
    (force ⟨N,hq⟩ hs hz hz0 hr hf))

end
end C207
