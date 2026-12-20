import CLUnique

namespace C207
open Polynomial
noncomputable section

variable {R : Type} [CommRing R]

private theorem reverse_eval [Nontrivial R] (q : R) (P : Polynomial R) :
    ∃ d : ℕ, ∃ Q : Polynomial R, Q.natDegree ≤ d ∧
      ∀ u v : R, u*v = q → u^d * P.eval v = Q.eval u := by
  induction P using Polynomial.induction_on' with
  | add P S hp hs =>
    obtain ⟨d,Q,hd,hq⟩ := hp
    obtain ⟨e,T,he,ht⟩ := hs
    refine ⟨d+e,X^e * Q + X^d * T,?_,?_⟩
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    · intro u v h
      simp only [eval_add,eval_mul,eval_pow,eval_X,← hq u v h,← ht u v h,pow_add]
      ring
  | monomial n a =>
    refine ⟨n,C (a*q^n),by rw [natDegree_C]; exact Nat.zero_le _,?_⟩
    intro u v h
    rw [eval_monomial,eval_C,← h,mul_pow]
    ring

variable [Algebra ℚ R]

theorem separate_zero (q : R) (f : R → R) (hp : ∃ P : Polynomial R, ∀ u, f u = P.eval u)
    (hf : f 0 = 0) (he : ∀ u v, u*v = q → IsUnit u → f u = f v) :
    ∀ u, f u = 0 := by
  by_cases ht : Subsingleton R
  · exact fun _ => Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp ht
  obtain ⟨P,hP⟩ := hp
  obtain ⟨d,Q,hd,hQ⟩ := reverse_eval q P
  have heq : X^d * P = Q := by
    apply sub_eq_zero.mp
    apply poly_nat_zero _ 0
    intro i hi
    have hu : IsUnit (i : R) := unit_nat i hi.ne'
    obtain ⟨v,hv⟩ : (i : R) ∣ q := hu.dvd
    rw [eval_sub,eval_mul,eval_pow,eval_X,← hP,he _ v hv.symm hu,hP,hQ _ v hv.symm,sub_self]
  have hzero : P = 0 := by
    by_contra hn
    have hl : (X^d : Polynomial R).leadingCoeff * P.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_X_pow,one_mul]
      exact leadingCoeff_ne_zero.mpr hn
    rw [← heq,natDegree_mul' hl,natDegree_X_pow] at hd
    have hc := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    have h0 : P.coeff 0 = 0 := by
      rw [hP,hc,eval_C] at hf
      exact hf
    exact hn (hc.trans (by rw [h0,map_zero]))
  intro u
  rw [hP,hzero,eval_zero]

end
end C207
