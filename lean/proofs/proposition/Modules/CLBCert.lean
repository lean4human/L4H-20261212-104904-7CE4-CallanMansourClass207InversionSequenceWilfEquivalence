import CLBCertMain
import CLBSubPoly

namespace C207.BCert
open Finset

variable {R : Type*} [CommRing R] {q s : R} {N : ℕ}

private theorem coef (hq : IsNilpotent q) (hs : IsNilpotent s) :
    (1-q*s)*(p q s-p q (q*s)-term (q*s)) = (1-q)*D q s := by
  apply ((nil_prod hq (q*s)).isUnit_one_sub.mul
    ((nil_prod hq s).isUnit_one_sub.pow 2)).mul_left_cancel
  have hd := D_mul hq s
  unfold d at hd
  linear_combination -(1-q*s)^3 * p_shift hq hs -
    (1-q*(q*s)) * term_mul (nil_prod hq s) -
    (1-q)*(1-q*s) * hd + (1+q*s)*(1-q*(q*s)) * p_mul hq hs

private theorem at_one (hq : IsNilpotent q) (hs : IsNilpotent s) :
    Z (N+1) q s 1 = Z N q (q*s) 1 + (p q s-p q (q*s)-term (q*s)) := by
  apply (nil_prod hq s).isUnit_one_sub.mul_left_cancel
  linear_combination step (N := N) hq s 1 - coef hq hs

private theorem endpoint_aux (hq : IsNilpotent q) (hs : IsNilpotent s) (h : q^N*s = 0) :
    Z N q s 1 = p q s - ∑ j ∈ range N, term (q^(j+1)*s) := by
  induction N generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at h
    simp [Z,h,p]
  | succ N ih =>
    have ht : q^N*(q*s) = 0 := by rw [← mul_assoc,← pow_succ,h]
    have hsum : (∑ j ∈ range (N+1), term (q^(j+1)*s)) =
        (∑ j ∈ range N, term (q^(j+1)*(q*s))) + term (q*s) := by
      rw [sum_range_succ' (fun j => term (q^(j+1)*s))]
      refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
      · intro i _
        rw [pow_succ q (i+1),mul_assoc]
      · rw [Nat.zero_add,pow_one]
    rw [at_one hq hs, ih (nil_prod hq s) ht, hsum]
    ring

theorem endpoint (hq : q^N = 0) (hs : IsNilpotent s) :
    Z N q s 1 = p q s - ∑ j ∈ range N, term (q^(j+1)*s) :=
  endpoint_aux ⟨N,hq⟩ hs (by rw [hq,zero_mul])

open Polynomial

private theorem poly_aux (hq : IsNilpotent q) (s : R) :
    ∃ P : Polynomial R, ∀ v, Z N q s v = P.eval v := by
  induction N generalizing s with
  | zero => exact ⟨0,fun v => by simp [Z]⟩
  | succ N ih =>
    obtain ⟨P,hP⟩ := ih (q*s)
    obtain ⟨m,hm⟩ := nil_prod hq s
    have he (v : R) : ((C (q*s)*X).eval v)^m = 0 := by
      rw [eval_mul,eval_C,eval_X,mul_pow,hm,zero_mul]
    obtain ⟨Q,hQ⟩ := BSub.inv_poly he
    refine ⟨((X-C (q*s))*P + (1-C q*X)*C (D q s))*Q,fun v => ?_⟩
    have hv := hQ v
    rw [eval_mul,eval_C,eval_X] at hv
    simp only [Z, hP, hv, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]

theorem poly (hq : q^N = 0) (s : R) :
    ∃ P : Polynomial R, ∀ v, Z N q s v = P.eval v :=
  poly_aux ⟨N,hq⟩ s

end C207.BCert
