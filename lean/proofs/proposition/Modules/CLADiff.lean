import CLARoots

namespace C207.ASub
noncomputable section
variable {R : Type*} [CommRing R] {N : ℕ} {q u v z : R}

def ff (N : ℕ) (z x : R) := (1-x)^2 * pA N z x

theorem diff {x t y : R} (hz : z^N=0) (hy : y-1=z*(x+t-1)) (hp : x*t=y*(x+t-1)) :
    (2-y)*(ff N z x-ff N z t) =
      (1-y)*(x-t)*(allCount false N z-(x+t-1)) := by
  have hx := kernelA hz (root_aux hy hp)
  rw [add_comm x t] at hy hp
  rw [mul_comm x t] at hp
  have ht := kernelA hz (root_aux hy hp)
  unfold ff
  linear_combination ht - hx

theorem scaled (a b d m x t y g F z q : R)
    (hd : (2-y)*F = (1-y)*(x-t)*(g-(x+t-1)))
    (hx : a*(t-x)=m) (hs : a^2*(x+t-1)=b*d)
    (hy : a^2*b*(y-1)=q*d) (hz : z*b^2=q) :
    (a^2*b-q*d)*(a^3*F) =
      m*d*(b*(a^2*b-q*d)+a^2*b^2*(z*g-1)) := by
  linear_combination a^5*b*hd + a^3*(F+(t-x)*(g-(x+t-1)))*hy +
    q*d*a^2*(g-(x+t-1))*hx - m*q*d*hs - m*d*a^2*g*hz

def den (q u v : R) := (1-q)^2*(1+q)-q*(1+q-u-v)

theorem scaled_diff (hq : IsNilpotent q) (hz : z*(1+q)^2=q) (hz0 : z^N=0)
    (huv : u*v=q) :
    den q u v * ((1-q)^3*(ff N z (xx q (u+q*v))-ff N z (xx q (v+q*u)))) =
    (u-v)*(1+q-u-v)*((1+q)*den q u v+(1-q)^2*(1+q)^2*(z*allCount false N z-1)) :=
  scaled _ _ _ _ _ _ _ _ _ _ _ (diff hz0 (yrel hq hz u v) (xprod hq huv))
    (xd hq u v) (xs hq u v) (ye hq _) hz

end
end C207.ASub
