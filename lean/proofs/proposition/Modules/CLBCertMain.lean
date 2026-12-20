import CLBCertBase

namespace C207.BCert
variable {R : Type*} [CommRing R] {q s : R} {N : ℕ}

theorem D_scaled (hq : IsNilpotent q) (hs : IsNilpotent s) :
    (1-q*s)^2 * D q s = s*(d q s + q*s*d q (q*s)) := by
  apply (nil_prod hq (q*s)).isUnit_one_sub.mul_left_cancel
  linear_combination (1-q*s) * D_mul hq s - s*(q*s) * d_shift hq hs

private theorem residue (hq : IsNilpotent q) (hs : IsNilpotent s) (v : R) :
    (v-s)*(q*s)*d q (q*s) + (1-q^2*v)*(1-q*s)^2*D q s =
      (1-q*s*(q*v))*s*d q s := by
  linear_combination (1-q^2*v)*D_scaled hq hs + v*(q*s)*d_shift hq hs

private theorem transfer (hq : IsNilpotent q) (s v : R) :
    (1-q*s*(q*v)) *
      (s*(1-q*v)^3*Z (N+1) q s (q*v) -
       (1-q^2*v)*(s-v)*(1-q*s*v)*Z (N+1) q s v) =
    (v-s)*((q*s)*(1-q*v)^3*Z N q (q*s) (q*v) -
        (1-q^2*v)*(q*s-v)*(1-q*(q*s)*v)*Z N q (q*s) v) +
      v*(1-q*v)*(1-q^2*v)*(1-q*s)^2*D q s := by
  linear_combination s*(1-q*v)^3 * step (N := N) hq s (q*v) -
    (1-q*s*(q*v))*(1-q^2*v)*(s-v) * step (N := N) hq s v

private theorem main_aux (hq : IsNilpotent q) (hs : IsNilpotent s)
    (h : q^N*s = 0) (v : R) :
    s*(1-q*v)^3*Z N q s (q*v) - (1-q^2*v)*(s-v)*(1-q*s*v)*Z N q s v =
      s*d q s*v*(1-q*v) := by
  induction N generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at h
    simp [h,Z]
  | succ N ih =>
    have ht : q^N*(q*s) = 0 := by rw [← mul_assoc,← pow_succ,h]
    apply (nil_prod (nil_prod hq s) (q*v)).isUnit_one_sub.mul_left_cancel
    rw [transfer hq,ih (nil_prod hq s) ht]
    linear_combination v*(1-q*v)*residue hq hs v

theorem main (hq : q^N = 0) (hs : IsNilpotent s) (v : R) :
    s*(1-q*v)^3*Z N q s (q*v) - (1-q^2*v)*(s-v)*(1-q*s*v)*Z N q s v =
      s*d q s*v*(1-q*v) :=
  main_aux ⟨N,hq⟩ hs (by rw [hq,zero_mul]) v

end C207.BCert
