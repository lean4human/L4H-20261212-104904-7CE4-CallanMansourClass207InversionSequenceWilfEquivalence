import CLBase

namespace C207
open Finset
open scoped Classical
noncomputable section

private theorem countLine {R : Type} [CommRing R] (q z : R) (k N : ℕ) :
    q^k * (allCount false N z - allCount true N z) =
      ∑ i ∈ range N, q^k * (z^(i+1) *
        (((words false (i+1)).card : R) - (words true (i+1)).card)) := by
  simp only [allCount,total,add_sub_add_left_eq_sub,sum_const,nsmul_eq_mul,mul_one,
    ← Finset.sum_sub_distrib,Finset.mul_sum,← mul_sub]

private theorem isolateTerm {R : Type} [CommRing R] {q z : R} (k n : ℕ)
    (hq : q^(k+n+2) = 0) (hz : z * (1+q)^2 = q)
    (hd : q ∣ z)
    (h : q^k * (allCount false (k+n+2) z - allCount true (k+n+2) z) = 0)
    (ih : ∀ i, i < n → (words false (i+1)).card = (words true (i+1)).card) :
    q^(k+n+1) * (((words false (n+1)).card : R) - (words true (n+1)).card) = 0 := by
  rw [countLine,Finset.sum_eq_single n] at h
  · have he := congrArg (fun x => x * ((1+q)^2)^(n+1)) h
    rw [zero_mul] at he
    have hpow : q^(n+1) = z^(n+1) * ((1+q)^2)^(n+1) := by rw [← mul_pow,hz]
    rw [Nat.add_assoc,pow_add,hpow]
    convert he using 1
    ring
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · rw [ih i hl,sub_self,mul_zero,mul_zero]
    · obtain ⟨u,hu⟩ := hd
      have he : q^(k+(i+1)) = 0 := pow_eq_zero_of_le (by omega) hq
      rw [hu,mul_pow,← mul_assoc,← mul_assoc,← pow_add,he,zero_mul,zero_mul]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

private theorem coeffTop (m a b : ℕ) :
    let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X^(m+1)}
    let q := Ideal.Quotient.mk I Polynomial.X
    q^m * ((a : Polynomial ℚ ⧸ I) - b) = 0 → a = b := by
  intro I q h
  have he : Ideal.Quotient.mk I
      (Polynomial.X^m * ((a : Polynomial ℚ) - (b : Polynomial ℚ))) = 0 := by
    simpa only [map_mul,map_pow,map_sub,map_natCast] using h
  have hd : Polynomial.X^(m+1) ∣ Polynomial.X^m * ((a : Polynomial ℚ) - (b : Polynomial ℚ)) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨P,hP⟩ := hd
  rw [pow_succ,mul_assoc] at hP
  have hh := mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) hP
  have hc := congrArg (Polynomial.evalRingHom (0 : ℚ)) hh
  rw [map_sub,map_natCast,map_natCast,map_mul,Polynomial.coe_evalRingHom,Polynomial.eval_X,
    zero_mul] at hc
  exact_mod_cast sub_eq_zero.mp hc

private theorem nilParam {R : Type} [CommRing R] (q : R) (N : ℕ) (hq : q^N = 0) :
    ∃ z : R, z^N = 0 ∧ z * (1+q)^2 = q ∧ q ∣ z := by
  let u := ∑ i ∈ range N, (-q)^i
  have he : u * (1+q) = 1 := by
    have h : u * (-q - 1) = (-q)^N - 1 := geom_sum_mul (-q) N
    rw [neg_pow,hq,mul_zero] at h
    linear_combination -h
  refine ⟨q*u^2,by rw [mul_pow,hq,zero_mul],?_,dvd_mul_right _ _⟩
  rw [mul_assoc,← mul_pow,he,one_pow,mul_one]

theorem extract_counts (k : ℕ)
    (h : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (N : ℕ) (q z : R),
      q^N = 0 → z^N = 0 → z * (1+q)^2 = q →
      q^k * (allCount false N z - allCount true N z) = 0) :
    ∀ n : ℕ, (words false (n+1)).card = (words true (n+1)).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let I : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X^(k+n+2)}
    let q := Ideal.Quotient.mk I Polynomial.X
    have hq : q^(k+n+2) = 0 := by
      rw [show q = Ideal.Quotient.mk I Polynomial.X from rfl,← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨z,hz,he,hd⟩ := nilParam q _ hq
    apply coeffTop (k+n+1)
    exact isolateTerm k n hq he hd (h _ _ q z hq hz he) ih

end
end C207
