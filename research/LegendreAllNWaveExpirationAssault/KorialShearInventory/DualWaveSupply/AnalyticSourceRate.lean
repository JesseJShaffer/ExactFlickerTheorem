import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

theorem log_nine_quarters : Real.log ((9:ℝ)/4) ≤ 811/1000 := by
  rw [show (9:ℝ)/4 = (2/(4/3))^2 by norm_num,Real.log_pow,Real.log_div (by norm_num) (by norm_num)]
  norm_num
  linarith only [log_two_atanh_threeTerm_sandwich.2, log_four_thirds_atanh_threeTerm_sandwich.1]

/-- Uniform on every clipped interval of source labels with this power ratio. -/
theorem window_factorial_rate {n y v : ℕ} (hn : 128 ≤ n) (hy : 2^n ≤ y)
    (hv : v^4 ≤ 2^12*y^9) :
    recipPrimeSum y v ≤ 811/1000 + 6/(n:ℝ) := by
  by_cases h : y ≤ v
  · have h0 : 2 ≤ y := le_trans (by norm_num : 2 ≤ (2:ℕ)^1)
      ((Nat.pow_le_pow_right Nat.two_pos (by linarith : 1 ≤ n)).trans hy)
    have hv0 : 1 < (v:ℝ) := by exact_mod_cast (by linarith : 1 < v)
    have hy0 : 1 < (y:ℝ) := by exact_mod_cast (by linarith : 1 < y)
    have hlog := Real.log_pos hy0
    have hlog' := Real.log_pos hv0
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by linarith)
    have hg := Real.log_le_log (by positivity : (0:ℝ) < 2^n)
      (show (2:ℝ)^n ≤ y by exact_mod_cast hy)
    rw [Real.log_pow] at hg
    have hl := Real.log_le_log (by positivity : (0:ℝ) < (v:ℝ)^4)
      (show (v:ℝ)^4 ≤ 2^12*(y:ℝ)^9 by exact_mod_cast hv)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hl
    norm_num at hl
    have hc := Real.log_le_sub_one_of_pos (show 0 < Real.log v / Real.log y / (9/4) by positivity)
    rw [Real.log_div (by positivity) (by norm_num : (9:ℝ)/4 ≠ 0)] at hc
    have hb : Real.log v / Real.log y / (9/4) - 1 ≤ 1 / Real.log y := by
      field_simp
      linarith only [hl,log_two_atanh_threeTerm_sandwich.2]
    have hd : 1 / Real.log y ≤ (3/2)/(n:ℝ) := by
      rw [div_le_div_iff₀ hlog hp]
      linarith only [hg,mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1 hp.le]
    have hu := (reciprocal_prime_sum_elementary_bounds h0 h).2
    simp only [div_eq_mul_inv] at hd hu hb hc ⊢
    linarith only [hu,hb,hd,hc,log_nine_quarters]
  · have he : Ioc y v = ∅ := Ioc_eq_empty_of_le (le_of_not_ge h)
    rw [recipPrimeSum,he,filter_empty,sum_empty]
    positivity

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
