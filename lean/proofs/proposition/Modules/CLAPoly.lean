import CLAFactor
import CLACheb

namespace C207.ASub
open Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R] {N : ℕ} {z q : R}

theorem p_poly (hz : z^N=0) (q : R) :
    ∃ P : Polynomial R, ∀ t, pA N z (xx q t) = P.eval t := by
  let U : Polynomial R := 1-(X-C (2*q))*C (Ring.inverse ((1-q)^2))
  have hu (t : R) : U.eval t = xx q t := by simp [U,xx]
  obtain ⟨Q,hQ⟩ := BSub.inv_poly (P := C z * U) (N := N) (by
    intro t
    simp [mul_pow,hz])
  refine ⟨Q * (C z * U * (1+vA N (C z) U)),fun t => ?_⟩
  have he := hQ t
  simp only [eval_mul,eval_C,hu] at he
  rw [pA,he]
  simp only [vA,total,divPow,← coe_evalRingHom,map_add,map_mul,map_one,map_sum,map_pow]
  simp only [coe_evalRingHom,eval_C,hu]

def value (N : ℕ) (z q t : R) := -q^2*((1-q)^3*ff N z (xx q t))

theorem rep (hz : z^N=0) (hq : IsNilpotent q) :
    ∃ P : Polynomial R, ∀ t, value N z q t = (t-2*q)^2*P.eval t := by
  obtain ⟨P,hP⟩ := p_poly hz q
  refine ⟨C (-q^2 * (1-q)^3 * Ring.inverse ((1-q)^2)^2) * P, fun t => ?_⟩
  rw [eval_mul,eval_C,← hP, value,ff]
  have he := xe hq t
  have hx : 1-xx q t = (t-2*q)*Ring.inverse ((1-q)^2) := by
    rw [← he, mul_right_comm, Ring.mul_inverse_cancel _ ((units hq).1.pow 2), one_mul]
  rw [hx]
  ring

theorem cheb (hz : z^N=0) (hq : IsNilpotent q) :
    ∃ f : Polynomial R, ∃ c : R, (∀ u v : R, u*v=q^2 →
      value N z q (u+v)=f.eval u+f.eval v+c) ∧
    q*(derivative (X*derivative f)).eval q=0 := by
  obtain ⟨P,hP⟩ := rep hz hq
  obtain ⟨f,c,hf,hqf⟩ := cheb_separate q P
  exact ⟨f,c,fun u v h => (hP _).trans (hf u v h),hqf⟩

end
end C207.ASub
