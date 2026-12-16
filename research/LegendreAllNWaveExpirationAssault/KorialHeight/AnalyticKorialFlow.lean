import AnalyticHeightGain
import AnalyticHeightCurve
import AnalyticHeadDrop
import AnalyticKorialMoments
import AnalyticClipSupports
import AnalyticStrikeFold
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

theorem drop_transpose (b : ℕ) (L : ℝ) :
    railArea (pulseBank b) (fun S =>
      railTop L S ^ 2 - ∑ p ∈ pulseBank b, dropCost (railTop L S) p) ≤
      railFlow (pulseBank b) L := by
  simp only [railFlow,railArea,mul_sub,mul_sum,sum_sub_distrib]
  refine sub_le_sub le_rfl ?_
  rw [sum_comm (s:=(pulseBank b).powerset)]
  refine sum_le_sum fun p _ => ?_
  rw [div_eq_mul_inv,sum_mul]
  have hh := powerset_mono.mpr (erase_subset p (pulseBank b))
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hh ?_)
  · exact sum_congr rfl fun S _ => by unfold dropCost railDrop; ring
  exact fun S _ _ => mul_nonneg (rail_mass_nonneg S) (div_nonneg (sq_nonneg _) (by positivity))

theorem curve_flow (hx : 10^12 ≤ Real.log b) (h : 59999994*Real.log b ≤ 70000000*L)
    (hl : L ≤ Real.log b) :
    L^2 * railArea (pulseBank b) (fun S => heightPrice (railTop L S/L)) -
      (Real.log b/500000+7)*stepMoment b L 1 ≤ railFlow (pulseBank b) L := by
  refine le_trans ?_ (drop_transpose b L)
  simp only [stepMoment,railArea,mul_sum,←sum_sub_distrib,pow_one]
  refine sum_le_sum fun S _ => ?_
  rw [mul_left_comm (L^2),mul_left_comm (Real.log b/500000+7),←mul_sub]
  exact mul_le_mul_of_nonneg_left (height_price_read hx h hl (le_max_right ..)
    (max_le (sub_le_self L (rail_log_nonneg S)) (by linarith))) (rail_mass_nonneg S)

/-- This margin is uniform before paying the two physical clip costs. -/
theorem korial_flow_gain (hx : 10^12 ≤ Real.log b) (hb : 1 ≤ b)
    (h : 59999994*Real.log b ≤ 70000000*L) (hl : L ≤ Real.log b) :
    (Real.log b)^3/10000 ≤ railFlow (pulseBank b) L := by
  have hp : 0 < L := by linarith
  have hr := mul_le_mul_of_nonneg_left (curve_total hx hb hl (by linarith)) (sq_nonneg L)
  rw [heightMoment,pow_one,show L^2 * (stepMoment b L 1 / L / 500) =
    L/500 * stepMoment b L 1 by field_simp] at hr
  have hm : 85/100 * Real.log b ≤ L := by linarith
  have h2 := (pow_le_pow_left₀ (by linarith : 0 ≤ 85/100*Real.log b) hm 2)
  have hs : 9/100 * (Real.log b)^2 ≤ stepMoment b L 1 :=
    by linarith only [h2,moment_first_lower hb hp hl,sq_nonneg (Real.log b)]
  have he : 16/10000 * Real.log b ≤ L/500 - (Real.log b/500000+7) := by linarith
  have ha := mul_le_mul he hs (by positivity : 0 ≤ (9:ℝ)/100*(Real.log b)^2) (by linarith)
  linarith only [ha,hr,curve_flow hx h hl,pow_nonneg (Real.log_natCast_nonneg b) 3]

theorem korial_flow_relative (hx : 10^12 ≤ Real.log b) (hb : 1 ≤ b)
    (h : 59999994*Real.log b ≤ 70000000*L) (hl : L ≤ Real.log b) :
    16/10000 * Real.log b * stepMoment b L 1 ≤ railFlow (pulseBank b) L := by
  have hp : 0 < L := by linarith
  have hr := mul_le_mul_of_nonneg_left (curve_total hx hb hl (by linarith)) (sq_nonneg L)
  rw [heightMoment,pow_one,show L^2 * (stepMoment b L 1 / L / 500) =
    L/500 * stepMoment b L 1 by field_simp] at hr
  have he : 16/10000 * Real.log b ≤ L/500 - (Real.log b/500000+7) := by linarith
  linarith only [mul_le_mul_of_nonneg_right he (step_nonneg b 1 L),hr,curve_flow hx h hl]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
