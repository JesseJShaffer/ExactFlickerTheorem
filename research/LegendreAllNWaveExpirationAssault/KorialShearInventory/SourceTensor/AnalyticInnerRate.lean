import SourcePowers
import ContactSplit
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Park01Legendre942
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

theorem inner_rate_ceiling {n : ℕ} (hn : 32768 ≤ n) : innerRate n ≤ 1387/2000 := by
  let y := scanY n 2
  have hy : 2^n ≤ y := window_head_power (by linarith)
  have h0 : 2 ≤ y := le_trans (by norm_num : 2 ≤ (2:ℕ)^1)
    ((Nat.pow_le_pow_right Nat.two_pos (by linarith : 1 ≤ n)).trans hy)
  have h1 : 1 < (y:ℝ) := by exact_mod_cast (show 1 < y by linarith)
  have he := Real.log_le_log (by positivity : (0:ℝ) < 2^n)
    (show (2:ℝ)^n ≤ y by exact_mod_cast hy)
  rw [Real.log_pow] at he
  have hl : 20000 ≤ Real.log y := by
    have h : (32768:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [he,h,mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1
      (Nat.cast_nonneg n)]
  have hd : 3 / Real.log y ≤ 3/20000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  have hu := (reciprocal_prime_sum_elementary_bounds h0 (Nat.le_self_pow (by norm_num : 2 ≠ 0) y)).2
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,mul_div_cancel_right₀ _ (Real.log_pos h1).ne'] at hu
  have h : recipPrimeSum y (y^2) ≤ 1387/2000 := by
    linarith only [hu,hd,log_two_atanh_threeTerm_sandwich.2]
  unfold innerRate
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
