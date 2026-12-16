import WaveStageMass
import WavePowerThreshold
import WaveTensor
import WaveTensorPrice
import WaveTensorScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n c t R : ℕ}

noncomputable def waveExcessPrice (n t R c : ℕ) (K : ℚ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ (cap2LcmImage D).erase 1,
    |lambda2Weight D m| * max (|(waveTensorRead n t R m:ℚ)| - K*m.sqrt) 0 / m

theorem wave_soft_price (n t R c : ℕ) (K : ℚ) :
    waveTensorCost n t R c ≤
      K*waveScalePrice (cap2SetSelbergSupport n c) (fun m => m.sqrt) +
        waveExcessPrice n t R c K := by
  let D := cap2SetSelbergSupport n c
  have hu : waveTensorRead n t R 1 = 0 := by
    simp [waveTensorRead,waveInteraction]
  have h : ∑ m ∈ cap2LcmImage D, |lambda2Weight D m * ((waveTensorRead n t R m:ℚ)/m)| =
      ∑ m ∈ (cap2LcmImage D).erase 1, |lambda2Weight D m * ((waveTensorRead n t R m:ℚ)/m)| := by
    by_cases hm : 1 ∈ cap2LcmImage D
    · rw [← sum_erase_add _ _ hm,hu]
      simp
    · rw [erase_eq_of_notMem hm]
  unfold waveTensorCost waveExcessPrice waveScalePrice
  dsimp only
  rw [h,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℚ) ≤ m),← mul_div_assoc,
    ← mul_div_assoc,← add_div,mul_left_comm K,← mul_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [add_comm]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

theorem wave_moderate_free (hn : 256 ≤ n) (hc : c ∈ Icc 1 (scanY n 2)) :
    ((genPrimorial n).sqrt:ℚ)*waveScalePrice (cap2SetSelbergSupport n c) (fun m => m.sqrt) ≤
      3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) := by
  have hs := (wave_stage_mass (le_trans (by norm_num) hn) (mem_Icc.mp hc).1).2
  have hi : waveScalePrice (cap2SetSelbergSupport n c) (fun m => m.sqrt) ≤
      (3:ℚ)/2 * scanY n 2 := by
    have hle := Nat.cast_le (α := ℚ) |>.mpr (mem_Icc.mp hc).2
    linarith only [hs,hle]
  refine le_trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)) ?_
  have he : 2*((n:ℚ)+2)^3*((genPrimorial n).sqrt * (scanY n 2:ℚ)) ≤ (genPrimorial n:ℚ) :=
    by exact_mod_cast wave_subcritical hn
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

theorem wave_tensor_excess_bound (hn : 256 ≤ n) (hc : c ∈ Icc 1 (scanY n 2)) :
    waveTensorCost n t R c ≤ 3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) +
        waveExcessPrice n t R c (genPrimorial n).sqrt :=
  (wave_soft_price _ _ _ _ _).trans (add_le_add (wave_moderate_free hn hc) le_rfl)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
