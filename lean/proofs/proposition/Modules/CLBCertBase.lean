import CLBase

namespace C207.BCert
noncomputable section

variable {R : Type*} [CommRing R] {q s : R} {N : ℕ}

def p (q s : R) := q*s * Ring.inverse ((1-q)*(1-s)*(1-q*s))

def d (q s : R) := (1-q)^2 * p q s

def D (q s : R) := d q s * s * (1+q*s) * Ring.inverse ((1-q*(q*s))*(1-q*s))

def term (a : R) := a * (1+a) * Ring.inverse ((1-a)^3)

def Z : ℕ → R → R → R → R
  | 0, _, _, _ => 0
  | n+1, q, s, v =>
    ((v-q*s)*Z n q (q*s) v + (1-q*v)*D q s) * Ring.inverse (1-q*s*v)

theorem nil_prod (hq : IsNilpotent q) (s : R) : IsNilpotent (q*s) := by
  obtain ⟨n,h⟩ := hq
  exact ⟨n, by rw [mul_pow,h,zero_mul]⟩

theorem p_mul (hq : IsNilpotent q) (hs : IsNilpotent s) :
    p q s * ((1-q)*(1-s)*(1-q*s)) = q*s := by
  have hu := (hq.isUnit_one_sub.mul hs.isUnit_one_sub).mul (nil_prod hq s).isUnit_one_sub
  rw [p,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]

theorem D_mul (hq : IsNilpotent q) (s : R) :
    D q s * ((1-q*(q*s))*(1-q*s)) = d q s * s * (1+q*s) := by
  have hu := (nil_prod hq (q*s)).isUnit_one_sub.mul (nil_prod hq s).isUnit_one_sub
  rw [D,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]

theorem term_mul (hs : IsNilpotent s) :
    term s * (1-s)^3 = s*(1+s) := by
  rw [term,mul_assoc,Ring.inverse_mul_cancel _ (hs.isUnit_one_sub.pow 3),mul_one]

theorem step (hq : IsNilpotent q) (s v : R) :
    (1-q*s*v)*Z (N+1) q s v = (v-q*s)*Z N q (q*s) v + (1-q*v)*D q s := by
  have hu := (nil_prod (nil_prod hq s) v).isUnit_one_sub
  rw [Z,mul_comm, mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]

theorem p_shift (hq : IsNilpotent q) (hs : IsNilpotent s) :
    (1-q*(q*s)) * p q (q*s) = q*(1-s) * p q s := by
  apply (hq.isUnit_one_sub.mul (nil_prod hq s).isUnit_one_sub).mul_left_cancel
  linear_combination p_mul hq (nil_prod hq s) - q * p_mul hq hs

theorem d_shift (hq : IsNilpotent q) (hs : IsNilpotent s) :
    (1-q*(q*s)) * d q (q*s) = q*(1-s) * d q s := by
  unfold d
  linear_combination (1-q)^2 * p_shift hq hs

end
end C207.BCert
