import CLBSubPoly

namespace C207
noncomputable section

variable {R : Type*} [CommRing R] {N : ℕ} {q z r : R}

namespace BSub

theorem zx_mul (hq : q^N = 0) (hz : z*(1+q)^2 = q) (v : R) :
    z*xB q v*(1+q)*(1-q*v) = q*(1-v) := by
  linear_combination z*(1+q)*x_mul hq v + (1-v)*hz

theorem a_mul (hq : q^N = 0) (hz : z*(1+q)^2 = q) (v : R) :
    (1-z*xB q v)*(1+q)*(1-q*v) = 1-q^2*v := by
  linear_combination -zx_mul hq hz v

theorem xy (hq : q^N = 0) (hz : z*(1+q)^2 = q) (v : R) :
    (1-z*xB q v)*xB q (q*v) = 1 := by
  apply (den_unit hq (q*v)).mul_left_cancel
  linear_combination (1-z*xB q v)*x_mul hq (q*v) + a_mul hq hz v

theorem b_mul (hq : q^N = 0) (hz : z*(1+q)^2 = q) (v : R) :
    (1-xB q v+z*xB q v^2)*(1-q*v)^2 = (1-q)^2*v := by
  linear_combination (-(1-q*v) + z*(xB q v*(1-q*v)+(1+q)*(1-v))) * x_mul hq v +
    (1-v)^2 * hz

theorem k_mul (hq : q^N = 0) (hz : z*(1+q)^2 = q) (v : R) :
    (1-xB q v+z*xB q v+z*xB q v^2)*(1+q)*(1-q*v)^2 =
      q + (1-2*q-2*q^2+q^3)*v + q^2*v^2 := by
  linear_combination (1+q)*b_mul hq hz v + (1-q*v)*zx_mul hq hz v

theorem factor (hq : q^N = 0) (hz : z*(1+q)^2 = q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0) (v : R) :
    dB q r * (q + (1-2*q-2*q^2+q^3)*v + q^2*v^2) = (1+q)^2*(r-v)*(1-q*r*v) := by
  have h : dB q r*q = (1+q)^2*r := by
    linear_combination (1+q)^2 * zd hq hz hr - dB q r * hz
  linear_combination (1+q*v^2-q*v*r)*h + v*d_mul hq r

theorem scaled (hq : q^N = 0) (hz : z*(1+q)^2 = q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0) (v : R) :
    dB q r*(1-q*v)^3*((1-z*xB q v)*(1-xB q v+z*xB q v+z*xB q v^2)) =
      (1-q^2*v)*(r-v)*(1-q*r*v) := by
  apply ((plus_unit hq).pow 2).mul_left_cancel
  calc
    _ = ((1-z*xB q v)*(1+q)*(1-q*v)) *
        (dB q r*((1-xB q v+z*xB q v+z*xB q v^2)*(1+q)*(1-q*v)^2)) := by ring
    _ = _ := by rw [a_mul hq hz, k_mul hq hz, factor hq hz hr]; ring

theorem combine {d a b c y w v : R}
    (h : z*w = a*y+b*c)
    (hs : d*(1-q*v)^3*a = (1-q^2*v)*(r-v)*(1-q*r*v))
    (hb : b*(1-q*v)^2 = (1-q)^2*v)
    (hd : z*d = r) :
    r*(1-q*v)^3*w - (1-q^2*v)*(r-v)*(1-q*r*v)*y =
      d*c*(1-q)^2*v*(1-q*v) := by
  linear_combination d*(1-q*v)^3*h + y*hs + d*c*(1-q*v)*hb - (1-q*v)^3*w*hd

end BSub

theorem yB_eq (hq : q^N = 0) (hz : z*(1+q)^2 = q)
    (hr : q+(1-2*q-2*q^2+q^3)*r+q^2*r^2 = 0) (v : R) :
    r*(1-q*v)^3*yB N z q (q*v) - (1-q^2*v)*(r-v)*(1-q*r*v)*yB N z q v =
      dB q r*(z*allCount true N z - 1)*(1-q)^2*v*(1-q*v) :=
  BSub.combine (BSub.f_shift (BSub.z_nil hq hz) (BSub.xy hq hz v))
    (BSub.scaled hq hz hr v) (BSub.b_mul hq hz v) (BSub.zd hq hz hr)

end
end C207
