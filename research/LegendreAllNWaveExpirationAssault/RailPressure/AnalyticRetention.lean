import AnalyticWheelStep
import ChartRate
import ChartHead
import SignedPressure
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import RiemannHypothesis.Research.PegBoard.Erdos1141MertensThird

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open PegBoard
variable {t a b n : ℕ}

theorem log_retention_step (t : ℕ) (hn : 3 ≤ n) :
    -(if (n+1).Prime then (chartRateAt t (n+1):ℝ) else 0) -
      (4/n-4/((n+1:ℕ):ℝ)) ≤ Real.log (chartStep t (n+1)) := by
  have h1 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ)<n := by linarith
  have h2 := chart_rate_short t (n+1)
  push_cast at h2 ⊢
  have hi : 0 ≤ (chartRateAt t (n+1):ℝ) := Rat.cast_nonneg.mpr (chartRateAt_nonneg ..)
  have h3 : 2/((n:ℝ)+1+1) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he : (2/((n:ℝ)+1+1))^2 ≤ 4/n-4/((n:ℝ)+1) := by
    field_simp
    linarith
  rw [chartStep]
  split
  · push_cast
    linarith only [he,pow_le_pow_left₀ hi h2 2,log_factor_lower hi (h2.trans h3)]
  simp
  linarith [sq_nonneg (2/((n:ℝ)+1+1))]

theorem chart_log_retention (t : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) :
    -(chartRate t a b:ℝ) - (4/a - 4/b) ≤ Real.log (chartRetention t a b) := by
  have he (k : ℕ) :
      (chartRate t a k:ℝ) = ∑ p ∈ Ioc a k,
        if p.Prime then (chartRateAt t p:ℝ) else 0 := by
    rw [chartRate,gapPrimes,Rat.cast_sum,sum_filter]
  rw [he]
  induction b,hab using Nat.le_induction with
  | base => simp [chartRetention]
  | succ n hn ih =>
    have hs : (0:ℝ) < chartRetention t a n := Rat.cast_pos.mpr (chart_retention_pos t ha n)
    have hp : (0:ℝ) < chartStep t (n+1) := by
      have hi := chart_retention_pos t (ha.trans hn) (n+1)
      rw [chartRetention,prod_Ioc_succ_top le_rfl,Ioc_self,prod_empty,one_mul] at hi
      exact Rat.cast_pos.mpr hi
    have ht : chartRetention t a (n+1) = chartRetention t a n * chartStep t (n+1) :=
      prod_Ioc_succ_top hn _
    rw [ht,Rat.cast_mul,Real.log_mul hs.ne' hp.ne',sum_Ioc_succ_top hn]
    linarith only [ih,log_retention_step t (ha.trans hn)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
