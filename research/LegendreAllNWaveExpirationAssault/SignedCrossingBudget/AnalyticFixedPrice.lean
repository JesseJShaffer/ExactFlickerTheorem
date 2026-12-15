import FixedScreenColumns
import RemainingCrossings
import AnalyticCrossingPotential
import AnalyticSignedCrossingBound
import AnalyticSignedHead
import AnalyticGridDescent
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section

variable {N b t : ℕ}

/-- One coefficient on a positive column. On a negative column only the
    growth since the split can contribute a fall. -/
def fixedTariff (N b t : ℕ) : ℝ :=
  headGain (gridRoot N) * (headGain t * max 0 (fixedCharge N (t+1):ℝ) +
    (headGain t - headGain b) * max 0 (-(fixedCharge N (t+1):ℝ)))

def suffixRefund (N b t : ℕ) : ℝ :=
  headGain (gridRoot N) * ((headGain t - headGain b) * max 0 (-(unspent N t:ℝ)))

theorem one_signed_price {a u v x y : ℝ} (ha : 0 ≤ a) (hu : a ≤ u) (hv : u ≤ v) :
    max 0 (u*x-v*y) + (u-a)*max 0 (-x) ≤
      (u*max 0 (x-y) + (u-a)*max 0 (-(x-y))) + (v-a)*max 0 (-y) := by
  have h1 : max 0 (-x) ≤ max 0 (-(x-y)) + max 0 (-y) :=
    max_le (add_nonneg (le_max_left ..) (le_max_left ..))
      (by linarith only [le_max_right 0 (-(x-y)),le_max_right 0 (-y)])
  have h2 : max 0 (u*x-v*y) ≤ u*max 0 (x-y) + (v-u)*max 0 (-y) := by
    have h0 := ha.trans hu
    apply max_le (add_nonneg (mul_nonneg h0 (le_max_left ..))
      (mul_nonneg (sub_nonneg.mpr hv) (le_max_left ..)))
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (x-y)) h0,
      mul_le_mul_of_nonneg_left (le_max_right 0 (-y)) (sub_nonneg.mpr hv)]
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu)]

theorem single_column_price (hn : 4 ≤ N) (hb : N.sqrt ≤ b)
    (ht : b ≤ t) (hz : t < gridRoot N) :
    max 0 (crossingMass N t - crossingMass N (t+1)) + suffixRefund N b t ≤
      fixedTariff N b t + suffixRefund N b (t+1) := by
  have h := one_signed_price (x:=(unspent N t:ℝ)) (y:=(unspent N (t+1):ℝ))
    (gain_pos b).le (bank_gain_order ht) (bank_gain_order t.le_succ)
  have he := congrArg (Int.cast (R:=ℝ)) (fixed_charge_step hn (hb.trans ht) hz)
  rw [Int.cast_sub] at he
  rw [he] at h
  have hp := (gain_pos (gridRoot N)).le
  have hh := mul_le_mul_of_nonneg_left h hp
  rw [mul_add,mul_max_of_nonneg _ _ hp,mul_zero,mul_sub,←mul_assoc,←mul_assoc] at hh
  unfold crossingMass fixedTariff suffixRefund
  rw [←mul_add (headGain (gridRoot N)) _ ((headGain (t+1)-headGain b)*_)]
  exact hh

/-- No sequence of owner screens is needed on the late portion. -/
theorem fixed_owner_upper (hn : 4 ≤ N) (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    ownerFalls N b ≤ ∑ t ∈ Ico b (gridRoot N), fixedTariff N b t := by
  have h := sum_le_sum (s:=Ico b (gridRoot N)) fun t ht =>
    single_column_price hn hb (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
  have he := sum_Ico_sub (suffixRefund N b) hz
  have h0 : suffixRefund N b b = 0 := by simp [suffixRefund]
  have h1 : suffixRefund N b (gridRoot N) = 0 := by simp [suffixRefund,unspent_terminal]
  rw [sum_sub_distrib,h0,h1] at he
  rw [sum_add_distrib,sum_add_distrib] at h
  unfold ownerFalls
  linarith only [he,h]

theorem fixed_screen_falls_cap (hn : 4 ≤ N) (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    gridFalls N ≤ initialFalls N b + columnPotential N b +
      ∑ t ∈ Ico b (gridRoot N), fixedTariff N b t :=
  (signed_crossing_cap hb hz).trans (add_le_add le_rfl (fixed_owner_upper hn hb hz))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
