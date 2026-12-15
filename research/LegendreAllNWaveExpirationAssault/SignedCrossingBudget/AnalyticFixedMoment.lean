import AnalyticFixedPrice
import AnalyticSignedCrossingBound
import AnalyticCrossingPotential
import AnalyticSignedHead
import AnalyticHeadGain
import AnalyticGridDescent
import FixedScreenColumns
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave
noncomputable section

variable {N b t : ℕ}

/-- No estimate of the prime density is needed to normalize the column squares. -/
theorem gain_square_tick (hp : (t+1).Prime) :
    2 * headGain t ^ 2 ≤ (headGain (t+1)^2 - headGain t^2) * t := by
  have ht : (0:ℝ) < t := by exact_mod_cast Nat.lt_of_succ_lt_succ hp.one_lt
  rw [gain_tick,ite_eq_left hp,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith only [sq_nonneg (headGain t)]

theorem signed_tariff_square (hn : 4 ≤ N) (hb : N.sqrt ≤ b) (ht : b ≤ t)
    (hz : t < gridRoot N) :
    fixedTariff N b t ^ 2 ≤ (headGain (t+1)^2-headGain t^2) *
      (headGain (gridRoot N)^2/2 * ((t:ℝ) * (fixedCharge N (t+1):ℝ)^2)) := by
  by_cases hp : (t+1).Prime
  · let c : ℝ := fixedCharge N (t+1)
    have ha : (headGain t * max 0 c + (headGain t-headGain b)*max 0 (-c))^2 ≤
        headGain t^2 * c^2 := by
      rcases le_total 0 c with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),mul_zero,add_zero,mul_pow]
      rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),mul_zero,zero_add,mul_pow,neg_sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (bank_gain_order ht))
        (sub_le_self _ (gain_pos b).le) 2) (sq_nonneg _)
    rw [fixedTariff,mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_right (gain_square_tick hp)
      (mul_nonneg (sq_nonneg (headGain (gridRoot N))) (sq_nonneg c))
    unfold c at hm ⊢
    linarith only [hm]
  simp [fixedTariff,charge_composite_zero hn (hb.trans ht) hz hp]

theorem fixed_moment_cs (hn : 4 ≤ N) (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    2 * (∑ t ∈ Ico b (gridRoot N), fixedTariff N b t)^2 ≤ headGain (gridRoot N)^2 *
      (headGain (gridRoot N)^2 - headGain b^2) * (fixedMoment N b:ℝ) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (Ico b (gridRoot N))
    (f:=fun t => headGain (t+1)^2-headGain t^2)
    (g:=fun t => headGain (gridRoot N)^2/2 * ((t:ℝ) * (fixedCharge N (t+1):ℝ)^2))
    (fun t _ => sub_nonneg.mpr (pow_le_pow_left₀ (gain_pos t).le (bank_gain_order t.le_succ) 2))
    (fun t _ => by positivity)
    (fun t ht => signed_tariff_square hn hb (mem_Ico.mp ht).1 (mem_Ico.mp ht).2)
  rw [sum_Ico_sub (fun i => headGain i^2) hz,←mul_sum] at h
  simp only [fixedMoment,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  linarith only [h]

theorem falls_moment_bound (hn : 4 ≤ N) (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    2 * (max 0 (gridFalls N - (initialFalls N b + columnPotential N b)))^2 ≤
      headGain (gridRoot N)^2 * (headGain (gridRoot N)^2 - headGain b^2) *
        (fixedMoment N b:ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left ..)
    (max_le ?_ ?_) 2) (by norm_num)) (fixed_moment_cs hn hb hz)
  · apply sum_nonneg
    intro t ht
    have h := sub_nonneg.mpr (bank_gain_order (mem_Ico.mp ht).1)
    exact mul_nonneg (gain_pos _).le (add_nonneg (mul_nonneg (gain_pos _).le (le_max_left ..))
      (mul_nonneg h (le_max_left ..)))
  linarith only [fixed_screen_falls_cap hn hb hz]

theorem missed_fixed_moment (hn : 1 ≤ N) (hm : ¬ShellPrime N)
    (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    2 * (max 0 ((N:ℝ)*(headGain (gridRoot N)+2/9) + gridRoot N -
      (initialFalls N b + columnPotential N b)))^2 ≤
    headGain (gridRoot N)^2 * (headGain (gridRoot N)^2 - headGain b^2) *
      (fixedMoment N b:ℝ) := by
  have hn' : 30 ≤ N := le_of_not_gt fun h => hm (first_thirty_shells hn h)
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left ..)
    (max_le_max le_rfl (sub_le_sub (missed_wheel_price hn hm hb hz).1 le_rfl)) 2)
    (by norm_num)) (falls_moment_bound (by linarith) hb hz)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
