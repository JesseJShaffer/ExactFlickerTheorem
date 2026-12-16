import Goldbach.Research.LegendreContactSweep.ReciprocalStep
import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}
open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

def raySlope (X d s k : ℕ) : ℚ := ((k:ℚ)*X/d) / (s*(s:ℚ))

theorem ray_slope_pulse (X d s k : ℕ) :
    raySlope X d s k = (k:ℚ)*X / ((d*s^2:ℕ):ℚ) := by
  unfold raySlope
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,sq]
  ring

theorem ray_slope_le (hd : 0 < d) (hs : 0 < s) (hx : X ≤ d*A*s^2) (k : ℕ) :
    raySlope X d s k ≤ (k:ℚ)*A := by
  rw [ray_slope_pulse,div_le_iff₀ (by positivity)]
  exact_mod_cast (show k*X ≤ k*A*(d*s^2) by
    linarith only [Nat.mul_le_mul_left k hx])

theorem reciprocal_curvature {R u w : ℚ} (hr : 0 ≤ R) (hu : 0 < u) (hl : u ≤ w) :
    R/(u*u) - R/(w*w) ≤ R/(u*u) * (w-u) * 2 / w := by
  have hw := hu.trans_le hl
  rw [reciprocal_slope_drop R u w hu hw]
  calc
    _ ≤ R*(w-u)*(2*w)/(u*u*w*w) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr (sub_nonneg.mpr hl))) (by positivity)
    _ = _ := by field_simp

theorem ray_clamp (hd : 0 < d) (hs : 0 < s) (x k e i : ℕ) :
    raySlope x d (s+i+e*k) k ≤ crossSlope x d e s k i ∧
    crossSlope x d e s k i ≤ raySlope x d s k := by
  unfold crossSlope
  rw [ray_slope_pulse,ray_slope_pulse]
  push_cast
  have hi : (s:ℚ) ≤ s+(i:ℚ) := le_add_of_nonneg_right (by positivity)
  have he : (s:ℚ)+i ≤ s+(i:ℚ)+e*k := le_add_of_nonneg_right (by positivity)
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hi (hi.trans he) (by positivity) (by positivity))
      (by positivity)

theorem shifted_clamp (hd : 0 < d) (hs : 0 < s) (hB : 0 < B) (hk : k ≤ B)
    (hx : X ≤ d*A*s^2) (hroom : 4*A*e*B^7 ≤ s) (hi : i+e*k ≤ e*B^4) :
    raySlope X d s k - crossSlope X d e s k i ≤ 1/(2*(B:ℚ)^2) := by
  let w := s+i+e*k
  have hw : (s:ℚ) ≤ w := by exact_mod_cast (show s ≤ w by unfold w; linarith [Nat.zero_le (e*k)])
  have hw' : (0:ℚ) < w := lt_of_lt_of_le (Nat.cast_pos.mpr hs) hw
  have hl : (w:ℚ)-s ≤ e*(B:ℚ)^4 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show w ≤ e*B^4+s by unfold w; linarith)
  have hq := (ray_slope_le hd hs hx k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _))
  refine (sub_le_sub_left (ray_clamp hd hs X k e i).1 _).trans ?_
  refine (reciprocal_curvature (R := (k:ℚ)*X/d) (by positivity) (Nat.cast_pos.mpr hs) hw).trans ?_
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hq hl (sub_nonneg.mpr hw) (by positivity)) (by norm_num)) hw'.le) ?_
  rw [div_le_div_iff₀ hw' (by positivity)]
  have hu : 4*(A:ℚ)*e*B^7 ≤ w := le_trans (by exact_mod_cast hroom) hw
  linarith only [hu]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
