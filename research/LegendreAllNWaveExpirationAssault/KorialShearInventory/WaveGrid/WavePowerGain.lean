import WaveScanScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FirstWave LegendreCubeLPFGeode Park01Legendre942 LegendreHeadCapAndAdaptiveGeode

/-- The clock can run deeper than the stage. Its bottom is the 2-ruler. -/
theorem wave_power_tail (k n : ℕ) :
    genPrimeAt (n+1)^k ≤ tailCost k * genPrimorial n := by
  induction k generalizing n with
  | zero =>
    rw [tailCost,pow_zero,one_mul]
    exact le_trans (by norm_num) (genPrimorial_two_le n)
  | succ k ih =>
    cases n with
    | zero =>
      by_cases hk : k = 0
      · subst k
        exact Nat.le_of_ble_eq_true rfl
      have he : genPrimeAt 1 ≤ 2^(k+1) :=
        (show genPrimeAt 1 ≤ 2^2 from Nat.le_of_ble_eq_true rfl).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.pos_of_ne_zero hk)))
      rw [tailCost,mul_assoc,pow_succ']
      exact Nat.mul_le_mul he (ih 0)
    | succ n =>
      calc
        _ ≤ (2*genPrimeAt (n+1))^(k+1) :=
          Nat.pow_le_pow_left (genPrimeAt_lt_two_mul _).le _
        _ = 2^(k+1)*genPrimeAt (n+1)*genPrimeAt (n+1)^k := by
          rw [mul_pow,pow_succ' (genPrimeAt (n+1)),mul_assoc]
        _ ≤ 2^(k+1)*genPrimeAt (n+1)*(tailCost k*genPrimorial n) := Nat.mul_le_mul_left _ (ih n)
        _ = _ := by rw [tailCost,genPrimorial_succ n]; ring

theorem wave_ninth (n : ℕ) : scanY n 2 ^ 9 ≤ scanTop n 2 ^ 2 := by
  let U := scanTop n 2
  let z := scanCut n 2
  let y := scanY n 2
  have he : (z+1)*y^3 ≤ U := (yCubeAll_spec z U).1
  have hi : U < (z+1)^3 := (wave_cut_bracket n).2
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.succ_pos z) 3)
  calc
    (z+1)^3 * y^9 = ((z+1)*y^3)^3 := by ring
    _ ≤ U^3 := Nat.pow_le_pow_left he _
    _ = U*U^2 := pow_succ' U 2
    _ ≤ _ := Nat.mul_le_mul_right _ hi.le

/-- Exact distance from the half power. The free parameter controls the
    saving against the stage width without an estimate of the prime density. -/
theorem wave_head_power (n k : ℕ) :
    scanY n 2 ^ (9*k) ≤ 9^k * tailCost (4*k) * genPrimorial n ^ (4*k+1) := by
  let W := genPrimorial n
  let q := genPrimeAt (n+1)
  have hh := (wave_ninth n).trans (Nat.pow_le_pow_left (scanTop_dual_lt n).le 2)
  calc
    _ ≤ ((3*q^2*W^2)^2)^k := by rw [pow_mul]; exact Nat.pow_le_pow_left hh _
    _ = 9^k * q^(4*k) * W^(4*k) := by
      rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
      exact congrArg (·^k) (by ring)
    _ ≤ 9^k * (tailCost (4*k) * W) * W^(4*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (wave_power_tail _ _))
    _ = _ := by rw [pow_succ]; unfold W; ring

theorem wave_stage_power_gain (n : ℕ) :
    ((genPrimorial n).sqrt * scanY n 2)^36 ≤ 2^149 * genPrimorial n ^ 35 := by
  let W := genPrimorial n
  have h : W.sqrt^36 ≤ W^18 := by
    rw [show 36 = 2*18 from rfl,pow_mul,pow_two]
    exact Nat.pow_le_pow_left (Nat.sqrt_le W) _
  rw [mul_pow]
  refine (Nat.mul_le_mul h (wave_head_power n 4)).trans ?_
  change W^18*(9^4*2^136*W^17) ≤ 2^149*W^35
  rw [show W^18*(9^4*2^136*W^17) = 9^4*2^136*W^35 by ring]
  exact Nat.mul_le_mul_right _ (by norm_num)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
