import CLBase

namespace C207
open Polynomial
noncomputable section

variable {R : Type} [CommRing R]

private theorem unit_cancel_zero {u x : R} (hu : IsUnit u) (h : u * x = 0) : x = 0 := by
  obtain ⟨v,rfl⟩ := hu
  have h' := congrArg (fun y : R => ↑(v⁻¹) * y) h
  simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] using h'

private theorem sub_cancel_zero {u r x : R} (hu : IsUnit u) (hr : IsNilpotent r)
    (h : (u-r) * x = 0) : x = 0 := by
  obtain ⟨N,hN⟩ := hr
  have he : u*x = r*x := sub_eq_zero.mp (by rw [← sub_mul,h])
  have hp : ∀ m : ℕ, u^m*x = r^m*x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,pow_succ,mul_assoc,he,mul_left_comm,ih,← mul_assoc r (r^m),mul_comm r (r^m)]
  apply unit_cancel_zero (hu.pow N)
  rw [hp,hN,zero_mul]

private theorem nil_factor {s : R} (hs : IsNilpotent s) (a : R) : IsNilpotent (s*a) := by
  obtain ⟨N,hN⟩ := hs
  exact ⟨N,by rw [mul_pow,hN,zero_mul]⟩

variable [Algebra ℚ R]

theorem unit_nat (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R) := by
  have hq : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  simpa only [map_natCast] using hq.map (algebraMap ℚ R)

theorem poly_nat_zero (P : Polynomial R) (m : ℕ)
    (hP : ∀ i : ℕ, m < i → P.eval (i : R) = 0) : P = 0 := by
  by_cases ht : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp ht
  suffices h : ∀ d : ℕ, ∀ Q : Polynomial R, Q.natDegree < d →
      ∀ a : ℕ, (∀ i : ℕ, a < i → Q.eval (i : R) = 0) → Q = 0 from
    h _ P (Nat.lt_succ_self _) m hP
  intro d
  induction d with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    intro Q hd a h
    obtain ⟨S,hS⟩ := (dvd_iff_isRoot.mpr (h (a+1) (by omega)))
    by_cases hs : S = 0
    · rw [hS,hs,mul_zero]
    have hd' : S.natDegree < d := by
      have hlead : (X - C (↑(a+1) : R)).leadingCoeff * S.leadingCoeff ≠ 0 := by
        rw [leadingCoeff_X_sub_C,one_mul]
        exact leadingCoeff_ne_zero.mpr hs
      rw [hS,natDegree_mul' hlead,natDegree_X_sub_C] at hd
      omega
    refine False.elim (hs (ih S hd' (a+1) ?_))
    intro i hi
    have h0 := h i (by omega)
    rw [hS,eval_mul,eval_sub,eval_X,eval_C] at h0
    apply unit_cancel_zero _ h0
    rw [← Nat.cast_sub hi.le]
    exact unit_nat _ (by omega)

theorem unique_zero {q r : R} (hq : IsNilpotent q) (hr : IsNilpotent r) (Y : R → R)
    (hp : ∃ P : Polynomial R, ∀ v, Y v = P.eval v)
    (he : ∀ v, r * (1-q*v)^3 * Y (q*v) = (1-q^2*v) * (r-v) * (1-q*r*v) * Y v) :
    Y 1 = 0 := by
  obtain ⟨P,hP⟩ := hp
  have reduce : ∀ n : ℕ, (∀ v, r^(n+1) * Y v = 0) → ∀ v, r^n * Y v = 0 := by
    intro n ih
    have hn : ∀ a : ℕ, 0 < a → r^n * Y (a : R) = 0 := by
      intro a ha
      let v := (a : R)
      have hz : (1-q^2*v) * ((v-r) * ((1-q*(r*v)) * (r^n * Y v))) = 0 := by
        calc
          _ = -(r^n * ((1-q^2*v) * (r-v) * (1-q*r*v) * Y v)) := by ring
          _ = -(r^(n+1) * Y (q*v) * (1-q*v)^3) := by rw [← he]; ring
          _ = 0 := by rw [ih,zero_mul,neg_zero]
      have hz' : (1-q*(q*v)) * ((v-r) * ((1-q*(r*v)) * (r^n * Y v))) = 0 := by
        rwa [pow_two,mul_assoc q q v] at hz
      exact sub_cancel_zero isUnit_one (nil_factor hq (r*v))
        (sub_cancel_zero (unit_nat a ha.ne') hr
          (sub_cancel_zero isUnit_one (nil_factor hq (q*v)) hz'))
    have hp0 : C (r^n) * P = 0 := by
      apply poly_nat_zero _ 0
      intro i hi
      rw [eval_mul,eval_C,← hP]
      exact hn i hi
    intro v
    rw [hP]
    simpa only [eval_mul,eval_C,eval_zero] using congrArg (eval v) hp0
  obtain ⟨N,hN⟩ := hr
  have h : ∀ l : ℕ, (∀ v, r^l * Y v = 0) → Y 1 = 0 := by
    intro l
    induction l with
    | zero => exact fun h => by simpa using h 1
    | succ l ih => exact fun h => ih (reduce l h)
  exact h N (fun _ => by rw [hN,zero_mul])

end
end C207
