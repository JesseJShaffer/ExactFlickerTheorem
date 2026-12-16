import SignedPolarity
import StrandHeight
import SwitchedPrice
import PairTrigger
import WaveExcessPrice
import WaveTensorScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
open Park01Legendre942

theorem pair_price_split (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ≤ scanY n 2) :
    let D := cap2SetSelbergSupport n c
    priceStrands n t c ≤ rootFactor n * ((genPrimorial n).sqrt:ℚ) *
      waveScalePrice D (fun m => m.sqrt) + pairExcess n t c := by
  intro D
  let f := fun m : ℕ => lambda2Weight D m/m * (orientedRead n t D m : ℚ)
  have hr : priceStrands n t c = ∑ m ∈ (cap2LcmImage D).erase 1, f m := by
    change ∑ m ∈ cap2LcmImage D, f m = _
    by_cases he : 1 ∈ cap2LcmImage D
    · rw [← sum_erase_add _ _ he]
      simp [f,orientedRead,strand_one]
    · rw [erase_eq_of_notMem he]
  rw [hr,pair_excess_exact hn ht hc,waveScalePrice,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have he : f m - |lambda2Weight D m| * strandHeight n m / m ≤ strandOver n t D m :=
    le_max_left _ _
  have hw : |lambda2Weight D m| * strandHeight n m / m =
      rootFactor n * ((genPrimorial n).sqrt:ℚ) * (|lambda2Weight D m| * m.sqrt/m) := by
    rw [strandHeight,Nat.cast_mul,Nat.cast_mul]
    ring
  rw [hw] at he
  exact (sub_le_iff_le_add'.mp he)

/-- The price of all moderate modes is uniform even if every mode
    points against survival. The excess uses the signed ordered pairs. -/
theorem pair_price_cap (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) :
    priceStrands n t c ≤ 3 * rootFactor n * (genPrimorial n : ℚ) /
      (4*((n:ℚ)+2)^3) + pairExcess n t c := by
  refine (pair_price_split hn ht (mem_Icc.mp hc).2).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (wave_moderate_free hn hc) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
