import Goldbach.Research.PairedContinuation.CardanoToroidalDihedralQuarticTurnoverBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Goldbach.Research.PairedContinuation.CardanoToroidalDihedralQuarticTurnoverBridge
variable {a b c d : ℤ}

/-- E, F, G are the elementary symmetric sums of degrees one, two and three.
    w is the square of the doubled radius. -/
def radialCubic (x E F G w : ℤ) :=
  (w+4*x)*(w+E*G)^2 - (F*w+x*E^2+G^2)^2

theorem radial_origin (x E F G : ℤ) :
    radialCubic x E F G 0 = -(x*E^2-G^2)^2 := by
  unfold radialCubic
  ring

theorem reflected_resolvent (x E F G t : ℤ) :
    let f := fun T => T^3-F*T^2+(E*G-4*x)*T-(E^2*x+G^2-4*F*x)
    radialCubic x E F G (t^2-4*x) = -(f t * f (-t)) := by
  dsimp only [radialCubic]
  ring

/-- Evaluate the two signs of the midpoint and remove it entirely. -/
theorem ferrari_radius_filter (hab : a < b) (hbc : b < c) (hcd : c < d) (t : ℤ) :
    let x := b*c*d*a
    let E := b+c+d+a
    let F := b*c+b*d+b*a+c*d+c*a+d*a
    let G := b*c*d+b*c*a+b*d*a+c*d*a
    let w := t^2-4*x
    radialCubic x E F G w =
      (w-(a*d-b*c)^2)*(w-(b*d-a*c)^2)*(w-(c*d-a*b)^2) := by
  dsimp only
  rw [reflected_resolvent]
  dsimp only
  rw [(cardano_ferrari_resolvent_strict_pos_of_ordered_quartic hab hbc hcd 0 t).2.1,
      (cardano_ferrari_resolvent_strict_pos_of_ordered_quartic hab hbc hcd 0 (-t)).2.1]
  have h (r s : ℤ) : (t-(r+s))*(-t-(r+s)) = -(t^2-4*r*s-(s-r)^2) := by ring
  have h1 := h (b*c) (d*a)
  have h2 := h (b*d) (c*a)
  have h3 := h (c*d) (b*a)
  rw [show 4*(b*c)*(d*a) = 4*(b*c*d*a) by ring, mul_comm d a] at h1
  rw [show 4*(b*d)*(c*a) = 4*(b*c*d*a) by ring,
      show (c*a-b*d)^2 = (b*d-a*c)^2 by ring] at h2
  rw [show 4*(c*d)*(b*a) = 4*(b*c*d*a) by ring,
      show (b*a-c*d)^2 = (c*d-a*b)^2 by ring] at h3
  rw [neg_eq_iff_eq_neg,show -((t^2-4*(b*c*d*a)-(a*d-b*c)^2) *
      (t^2-4*(b*c*d*a)-(b*d-a*c)^2) * (t^2-4*(b*c*d*a)-(c*d-a*b)^2)) =
      -(t^2-4*(b*c*d*a)-(a*d-b*c)^2) * -(t^2-4*(b*c*d*a)-(b*d-a*c)^2) *
      -(t^2-4*(b*c*d*a)-(c*d-a*b)^2) by ring,←h1,←h2,←h3]
  rw [mul_comm d a,mul_comm c a,mul_comm b a]
  ac_rfl

/-- The sign discarded by squaring is exactly the orientation of the third pair. -/
theorem star_orientation (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let x := a*b*c*d
    let E := a+b+c+d
    let G := a*b*c+a*b*d+a*c*d+b*c*d
    x*E^2 < G^2 ↔ a*d < b*c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h1 : 0 < c*d-a*b := sub_pos.mpr
    (mul_lt_mul (hab.trans hbc) (hbc.trans hcd).le hb hc.le)
  have h2 : 0 < b*d-a*c := sub_pos.mpr (mul_lt_mul hab hcd.le hc hb.le)
  dsimp only
  rw [←sub_neg,show a*b*c*d*(a+b+c+d)^2-(a*b*c+a*b*d+a*c*d+b*c*d)^2 =
    (c*d-a*b)*(b*d-a*c)*(a*d-b*c) by ring]
  have hh := mul_pos h1 h2
  constructor
  · intro he
    exact lt_of_not_ge fun hu => he.not_ge (mul_nonneg hh.le (sub_nonneg.mpr hu))
  exact fun hu => mul_neg_of_pos_of_neg hh (sub_neg.mpr hu)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
