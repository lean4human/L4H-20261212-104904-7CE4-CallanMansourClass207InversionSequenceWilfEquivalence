import CLAStep

namespace C207
open Finset
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {N : ℕ} {z x y : R}

def vA (N : ℕ) (z x : R) :=
  total false N z (fun w => divPow x 1 (slack w))

def pA (N : ℕ) (z x : R) :=
  Ring.inverse (1-z*x) * (z*x*(1+vA N z x))

def boundaryA (N : ℕ) (z y : R) :=
  total false N z (fun w => y^slack w*uA w y)

theorem totalA (hz : z^N = 0) (hk : (1-y)*(x-y)+z*x*(x-1) = 0) :
    (1-y)*(z*(x*(z*x-y))) =
    (1-z*x)*(1-y+z*x)*boundaryA N z y +
    z*x*(1-z*x)*total false N z (fun _ => 1) -
    z*x*(1-x)*(2-y)*vA N z x := by
  have he := total_congr (N := N) (z := z) (b := false)
    (fun _ _ hw => stepA hw hk)
  rw [total_mul, total_sub, total_mul, total_sub, total_add, total_mul,
    total_mul, total_mul] at he
  rw [total_step hz (wA z x y), wA_root, add_sub_cancel_right] at he
  exact he

theorem boundaryA_aux (t x y g V U P : R)
    (hu : IsUnit (1-t))
    (hk : (1-y)*(x-y)+t*(x-1) = 0)
    (hp : (1-t)*P = t*(1+V))
    (he : (1-y)*(t*(t-y)) = (1-t)*(1-y+t)*U + t*(1-t)*g -
      t*(1-x)*(2-y)*V) :
    (1-y)^2*(U+g+1-y) =
      (1-y)*(1-x)*(1+g-x) + (2-y)*(1-x)^2*P := by
  apply hu.mul_right_cancel
  linear_combination -(1-x) * he - (2-y)*(1-x)^2 * hp +
    (t*(y-1)-x-y+2+(1-t)*(U+g)) * hk

theorem kernelA (hz : z^N = 0) (hk : (1-y)*(x-y)+z*x*(x-1) = 0) :
    (1-y)^2*(boundaryA N z y + total false N z (fun _ => 1)+1-y) =
    (1-y)*(1-x)*(allCount false N z-x) + (2-y)*(1-x)^2*pA N z x := by
  have hu : IsUnit (1-z*x) := (show IsNilpotent (z*x) from
    ⟨N,by rw [mul_pow,hz,zero_mul]⟩).isUnit_one_sub
  refine boundaryA_aux (z*x) x y _ (vA N z x) _ _ hu hk ?_ ?_
  · rw [pA, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  · simpa only [mul_assoc] using totalA hz hk

end
end C207
