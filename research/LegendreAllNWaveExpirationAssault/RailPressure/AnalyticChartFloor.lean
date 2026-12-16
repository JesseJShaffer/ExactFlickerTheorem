import AnalyticRetention
import AnalyticWheelStep
import AnalyticChartRate
import ChartCharacters
import ChartHead
import SignedPressure
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
variable {t a b : ℕ}

theorem chart_tail_floor (ht : t ∈ chartLabels) (ha : 400 ≤ a)
    (hl : 63/2 ≤ Real.log a) (hab : a ≤ b) :
    Real.log a / (3 * Real.log b) ≤ (chartRetention t a b:ℝ) := by
  have ha' : (400:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : 0 < Real.log a := by linarith
  have hb0 := Real.log_pos (show 1 < (b:ℝ) by exact_mod_cast (show 1<b by linarith))
  have h3 : 3 ≤ a := by linarith
  have hc : (0:ℝ)<chartRetention t a b := Rat.cast_pos.mpr (chart_retention_pos t h3 b)
  have hh : 31/Real.log a ≤ 31/(63/2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  have hd : (4:ℝ)/a ≤ 4/400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha'
  have hr := chart_rate_bound ht (show 2 ≤ a by linarith) hab
  rw [Real.log_div hb0.ne' ha0.ne'] at hr
  rw [←Real.log_le_log_iff (by positivity) hc,Real.log_div ha0.ne' (by positivity),
    Real.log_mul (by norm_num) hb0.ne']
  linarith only [hh,hd,hr,chart_log_retention t h3 hab,
    log_ge_pade22_cubic (by norm_num : (1:ℝ)≤3),show (0:ℝ) ≤ 4/b by positivity]

theorem chart_retention_floor (ht : t ∈ chartLabels) (hb : 3 ≤ b) :
    1 / (96 * Real.log b) ≤ (chartRetention t 3 b:ℝ) := by
  let m : ℕ := 2^46
  have hm : 400 ≤ m := by norm_num [m]
  have h3 : 3 ≤ m := by linarith
  have hu : Real.log m ≤ 32 ∧ 63/2 ≤ Real.log m := by
    rw [show (m:ℝ)=2^46 by simp only [m,Nat.cast_pow,Nat.cast_ofNat],Real.log_pow]
    norm_num
    constructor <;> linarith [log_two_atanh_threeTerm_sandwich.1,
      log_two_atanh_threeTerm_sandwich.2]
  have ha : 0 < Real.log m := lt_of_lt_of_le (by norm_num : (0:ℝ)<63/2) hu.2
  have h0 := Real.log_pos (show 1 < (b:ℝ) by exact_mod_cast (show 1<b by linarith))
  rcases le_total m b with h|h
  · have he : chartRetention t 3 b = chartRetention t 3 m * chartRetention t m b :=
      (prod_Ioc_consecutive _ h3 h).symm
    rw [he,Rat.cast_mul]
    refine le_trans ?_ (mul_le_mul (chart_wheel_floor t h3) (chart_tail_floor ht hm hu.2 h)
      (by positivity) (Rat.cast_nonneg.mpr (chart_retention_pos t le_rfl m).le))
    field_simp
    linarith [hu.1]
  refine le_trans ?_ (chart_wheel_floor t hb)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<b) (show (b:ℝ)≤m by exact_mod_cast h)
  field_simp
  linarith [hu.1]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
