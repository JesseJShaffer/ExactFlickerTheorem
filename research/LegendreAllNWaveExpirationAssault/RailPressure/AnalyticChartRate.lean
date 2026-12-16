import AnalyticLogCut
import AnalyticRailMass
import ChartCharacters
import ChartRate
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
variable {a b t N : ℕ}

theorem chart_rate_bound (ht : t ∈ chartLabels) (ha : 2 ≤ a) (hab : a ≤ b) :
    (chartRate t a b:ℝ) ≤ Real.log (Real.log b / Real.log a) + 31/Real.log a := by
  have hs (d : ℕ) : (0:ℝ) ≤ 1+chartSign t d := by
    have h : (-1:ℝ) ≤ chartSign t d := by exact_mod_cast (abs_le.mp (chart_sign_small t d)).1
    linarith
  refine le_trans ?_ (damped_split_upper ht ha hab)
  unfold chartRate gapPrimes
  rw [Rat.cast_sum,sum_filter]
  refine sum_le_sum fun d hd => ?_
  have h1 : 1 < (d:ℝ) := by exact_mod_cast (show 1<d by linarith [(mem_Ioc.mp hd).1])
  have hi := Real.log_pos h1
  by_cases h : d.Prime
  · have he : mangoldtReal d = Real.log d := by
      rw [mangoldtReal,ite_eq_left h.isPrimePow,h.minFac_eq]
    rw [ite_eq_left h,chartRateAt,splitLogWeight,he]
    push_cast
    rw [mul_div_right_comm, mul_assoc _ (Real.log _), mul_inv_cancel₀ hi.ne', mul_one]
    exact div_le_div_of_nonneg_left (hs d) (by linarith) (by linarith)
  rw [ite_eq_right h,splitLogWeight]
  exact mul_nonneg (div_nonneg (mul_nonneg (hs d) (rail_mangoldt_nonneg d)) (by positivity))
    (by positivity)

theorem floor_log_ratio (ha : 2 ≤ a) (hab : a ≤ b) (hb : b < (a+1)^2) :
    Real.log (Real.log b / Real.log a) ≤ Real.log 2 + 1/Real.log a := by
  have hi := Real.log_pos (show (1:ℝ)<a by exact_mod_cast ha)
  have hj := Real.log_pos (show (1:ℝ)<b by exact_mod_cast ha.trans hab)
  have ha' : (1:ℝ)<a := by exact_mod_cast ha
  have hb' : (1:ℝ)<b := by exact_mod_cast ha.trans hab
  have hmul : (b:ℝ) ≤ (2*a)^2 := by
    have h : (b:ℝ) < (a+1:ℝ)^2 := by exact_mod_cast hb
    exact h.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h := Real.log_le_log (by linarith : (0:ℝ)<b) hmul
  rw [Real.log_pow,Real.log_mul (by norm_num) (by linarith)] at h
  have h' := Real.log_le_sub_one_of_pos (div_pos (div_pos hj hi) (by norm_num : (0:ℝ)<2))
  rw [Real.log_div (div_pos hj hi).ne' (by norm_num : (2:ℝ)≠0)] at h'
  have he : Real.log b/Real.log a/2 - 1 ≤ 1/Real.log a := by
    field_simp
    norm_num at h
    linarith only [h,log_two_atanh_threeTerm_sandwich.2]
  linarith only [h',he]

/-- Uniform complete-grid rate for each chart on the actual integer square-root cut. -/
theorem chart_rate_three_quarters (ht : t ∈ chartLabels) (hn : 2^2048 ≤ N) :
    chartRate t N.sqrt N ≤ 3/4 := by
  have hs : 2^1024 ≤ N.sqrt :=
    Nat.le_sqrt.mpr ((show 2^1024*2^1024=2^2048 by rw [←pow_add]).trans_le hn)
  have h2 : 2 ≤ N.sqrt := by
    have hstep (j : ℕ) (hj : 1 ≤ j) (h : 2^j ≤ N.sqrt) : 2 ≤ N.sqrt :=
      (Nat.le_self_pow (Nat.ne_of_gt hj) 2).trans h
    exact hstep 1024 (by norm_num) hs
  have he := Real.log_le_log (by positivity : (0:ℝ) < 2^1024)
    (show (2:ℝ)^1024 ≤ N.sqrt by exact_mod_cast hs)
  rw [Real.log_pow] at he
  have hl : 700 ≤ Real.log N.sqrt := by
    norm_num at he
    linarith only [he,log_two_atanh_threeTerm_sandwich.1]
  have hm : N < (N.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt N
  have h := chart_rate_bound ht h2 (Nat.sqrt_le_self N)
  have hi := floor_log_ratio h2 (Nat.sqrt_le_self N) hm
  have hd : 1/Real.log N.sqrt ≤ 1/700 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  rw [show 31 / Real.log N.sqrt = 31 * (1 / Real.log N.sqrt) by ring] at h
  linarith only [h,hi,hd,log_two_atanh_threeTerm_sandwich.2]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
