import AnalyticHeightCurve
import AnalyticKorialMoments
import AnalyticClipSupports
import AnalyticRailBand
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

/-- A positive margin follows from four adjacent replacement equations. -/
theorem moment_price_floor (hx : 10^12 ≤ Real.log b) (hb : 1 ≤ b)
    (hl : L ≤ Real.log b) (hr : Real.log b ≤ 2*L) :
    heightMoment b L 1/500 ≤ -(heightMoment b L 1/4) -
      293/600*heightMoment b L 2 + 3/2*heightMoment b L 3 -
      heightMoment b L 4/2 + heightMoment b L 5/12 := by
  have h (i : ℕ) (hi : 1 ≤ i) := abs_le.mp (normalized_step hi hx hb hl hr)
  have h1 := h 1 le_rfl
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

theorem height_area (b k : ℕ) (L : ℝ) :
    heightMoment b L k = railArea (pulseBank b) (fun S => (railTop L S/L)^k) := by
  simp only [heightMoment,stepMoment,railArea,mul_pow,inv_pow,div_eq_mul_inv,sum_mul,mul_assoc]

theorem curve_total (hx : 10^12 ≤ Real.log b) (hb : 1 ≤ b)
    (hl : L ≤ Real.log b) (hr : Real.log b ≤ 2*L) :
    heightMoment b L 1/500 ≤
      railArea (pulseBank b) (fun S => heightPrice (railTop L S/L)) := by
  refine (moment_price_floor hx hb hl hr).trans_eq ?_
  simp only [height_area,railArea,heightPrice,pow_one,div_eq_mul_inv,
    sum_mul,←sum_neg_distrib,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem moment_first_lower (hb : 1 ≤ b) (hL : 0<L) (hl : L ≤ Real.log b) :
    L^2/8 ≤ stepMoment b L 1 := by
  have he := rail_prefix_mass hb (show L/2 ≤ Real.log b by linarith)
  have hh : railPrefix b (L/2) ⊆ (pulseBank b).powerset := filter_subset ..
  have h : L/2 * (∑ S ∈ railPrefix b (L/2), railMass S) ≤ stepMoment b L 1 := by
    unfold stepMoment railArea
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh ?_)
    · refine sum_le_sum fun S hs => ?_
      dsimp only
      rw [pow_one,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans
        (by linarith [(mem_filter.mp hs).2] : L/2 ≤ L-railLog S)
        (le_max_left ..)) (rail_mass_nonneg _)
    exact fun S _ _ => mul_nonneg (rail_mass_nonneg S)
      (pow_nonneg (show 0 ≤ railTop L S from le_max_right ..) _)
  linarith only [h,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L/2)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
