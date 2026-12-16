import WavePowerGain
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942

theorem wave_prefix_lower (k : ℕ) : 64^k ≤ genPrimorial (64+k) := by
  induction k with
  | zero => exact le_trans (by norm_num) (genPrimorial_two_le _)
  | succ k ih =>
    rw [pow_succ',← Nat.add_assoc,genPrimorial_succ]
    exact Nat.mul_le_mul (le_trans (show 64 ≤ 64+k+1 by linarith) (genPrimeAt_strictMono.id_le _)) ih

theorem wave_threshold {n : ℕ} (hn : 256 ≤ n) :
    2^185 * (n+2)^108 ≤ genPrimorial n := by
  induction hn with
  | refl => exact le_trans (by norm_num) (wave_prefix_lower 192)
  | @step n hn ih =>
    change 256 ≤ n at hn
    have he : (n+1+2)^108 ≤ 2*(n+2)^108 := by
      have hh : 258*(n+1+2) ≤ 259*(n+2) := by linarith
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 258^108 by positivity)
      rw [← mul_pow]
      refine (Nat.pow_le_pow_left hh _).trans ?_
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by norm_num)
    rw [genPrimorial_succ]
    exact (Nat.mul_le_mul_left (2^185) he).trans (by
      rw [mul_left_comm]
      exact Nat.mul_le_mul (genPrimeAt_prime _).two_le ih)

theorem wave_subcritical {n : ℕ} (hn : 256 ≤ n) :
    2 * (n+2)^3 * ((genPrimorial n).sqrt * scanY n 2) ≤ genPrimorial n := by
  let W := genPrimorial n
  apply le_of_not_gt
  intro hh
  have h := Nat.pow_lt_pow_left hh (by norm_num : (36:ℕ) ≠ 0)
  apply h.not_ge
  rw [mul_pow]
  calc
    _ ≤ (2*(n+2)^3)^36 * (2^149 * W^35) := Nat.mul_le_mul_left _ (wave_stage_power_gain n)
    _ = (2^185 * (n+2)^108)*W^35 := by
      rw [mul_pow,← pow_mul,← mul_assoc,mul_right_comm (2^36),← pow_add]
    _ ≤ W*W^35 := Nat.mul_le_mul_right _ (wave_threshold hn)
    _ = W^36 := (pow_succ' W 35).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
