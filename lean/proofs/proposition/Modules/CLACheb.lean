import CLBase

namespace C207
open Polynomial
variable {R : Type*} [CommRing R]

private def separates (q : R) (Q : Polynomial R) : Prop :=
  ∃ f : Polynomial R, ∃ c : R,
    (∀ u v : R, u*v = q^2 → Q.eval (u+v) = f.eval u + f.eval v + c) ∧
    q * (derivative (X * derivative f)).eval q = q * (derivative Q).eval (2*q)

private theorem separates_X (q : R) (Q : Polynomial R) (h : separates q Q) :
    separates q (Q * X) := by
  obtain ⟨f,c,hf,hd⟩ := h
  obtain ⟨g,a,rfl⟩ : ∃ g : Polynomial R, ∃ a : R, f = X*g + C a :=
    ⟨f.divX, f.coeff 0, (X_mul_divX_add f).symm⟩
  refine ⟨(X*X+C (q^2))*g + X*C (a+a+c),0,?_,?_⟩
  · intro u v huv
    rw [eval_mul,hf u v huv]
    simp only [eval_X,eval_add,eval_mul,eval_C,← huv]
    ring
  have he := hf q q (by ring)
  rw [← two_mul] at he
  simp only [derivative_mul,map_add,derivative_C,derivative_X,derivative_one,map_zero,
    eval_zero,eval_one,eval_mul,eval_add,eval_C,eval_X] at he hd ⊢
  linear_combination 2*q*hd - q*he

theorem cheb_general (q : R) (Q : Polynomial R) :
    ∃ f : Polynomial R, ∃ c : R,
      (∀ u v : R, u*v = q^2 → Q.eval (u+v) = f.eval u + f.eval v + c) ∧
      q * (derivative (X * derivative f)).eval q = q * (derivative Q).eval (2*q) := by
  change separates q Q
  induction Q using Polynomial.induction_on with
  | C a => exact ⟨0,a,by simp,by simp⟩
  | add P Q hP hQ =>
    obtain ⟨f,c,hf,hd⟩ := hP
    obtain ⟨g,b,hg,hb⟩ := hQ
    refine ⟨f+g,c+b,?_,?_⟩
    · intro u v h
      rw [eval_add,hf u v h,hg u v h,eval_add,eval_add]
      ring
    simp only [map_add,mul_add,eval_add,hd,hb]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    exact separates_X q _ ih

theorem cheb_separate (q : R) (P : Polynomial R) :
    ∃ f : Polynomial R, ∃ c : R,
      (∀ u v : R, u*v = q^2 →
        (u+v-2*q)^2 * P.eval (u+v) = f.eval u + f.eval v + c) ∧
      q * (derivative (X * derivative f)).eval q = 0 := by
  obtain ⟨f,c,hf,hd⟩ := cheb_general q ((X-C (2*q))^2 * P)
  refine ⟨f,c,?_,?_⟩
  · intro u v h
    simpa only [eval_mul,eval_pow,eval_sub,eval_C,eval_X] using hf u v h
  rw [hd]
  simp [sq,derivative_mul]

end C207
