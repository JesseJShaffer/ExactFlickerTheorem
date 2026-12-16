import WavePairExcess
import WaveTerminalWeights
import WaveTerminalPrice
import WaveTensorPrice
import WaveTensorScale
import WaveExcessPrice
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c m : ℕ}
open GoldbachO1GreedyDualOffDiag

noncomputable def waveInteriorPrice (n t c : ℕ) (S : Finset ℕ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  ∑ m ∈ ((cap2LcmImage D).erase 1).filter (fun m => m ∉ waveTopLabels n c S),
    |lambda2Weight D m| * max (|(waveTensorRead n t (waveExactRadius n) m:ℚ)| -
      (genPrimorial n).sqrt*(m.sqrt:ℚ)) 0 / m

theorem wave_interior_pairs (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) (S : Finset ℕ) :
    waveInteriorPrice n t c S ≤ wavePairPrice n t c := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun m => m ∉ waveTopLabels n c S) _) (fun i _ _ => by positivity))
  exact sum_le_sum fun m hm => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wave_pair_read hn ht hc (mem_filter.mp hm).1)
      (abs_nonneg _)) (Nat.cast_nonneg _)

theorem wave_interior_price (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) {S : Finset ℕ} (hs : WaveAxisBank n c S) :
    let D := cap2SetSelbergSupport n c
    waveTensorCost n t (waveExactRadius n) c ≤
      3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) +
        (waveInteriorPrice n t c S + 5*(genPrimorial n:ℚ)/(2*totalG D idQ ^2)) := by
  intro D
  apply (wave_tensor_excess_bound hn hc).trans
  apply add_le_add le_rfl
  unfold waveExcessPrice
  dsimp only
  rw [← sum_filter_add_sum_filter_not _ (fun m => m ∉ waveTopLabels n c S)]
  apply add_le_add
  · exact le_rfl
  refine le_trans ?_ (wave_terminal_price hn ht hc hs)
  let T := fun m => |(waveTensorRead n t (waveExactRadius n) m:ℚ)|
  let B := ((cap2LcmImage D).erase 1).filter (fun m => ¬(m ∉ waveTopLabels n c S))
  have hb : B ⊆ waveTopLabels n c S := fun _ hm => of_not_not (mem_filter.mp hm).2
  refine le_trans (b := ∑ m ∈ B, |lambda2Weight D m| * T m / m) ?_
    (sum_le_sum_of_subset_of_nonneg hb (fun m _ _ => by unfold T; positivity))
  refine sum_le_sum fun m _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (Nat.cast_nonneg _)
  exact max_le (sub_le_self _ (by positivity)) (abs_nonneg _)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
