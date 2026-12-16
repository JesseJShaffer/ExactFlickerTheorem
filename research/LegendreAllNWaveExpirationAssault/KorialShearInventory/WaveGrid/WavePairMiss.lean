import WaveAddressPairs
import WaveRepeatedLimit
import WavePairExcess
import WaveTensorPrice
import WaveTensorScale
import WaveGridSplit
import WaveTailFloor
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c m : ℕ}

theorem wave_pair_miss (hn : 256 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      (∀ R, ¬ WaveGridRoom n t R) ∧
      ∀ R, ∀ c ∈ Icc 1 (scanY n 2),
        (waveBase n t).card - ((waveOuter n t R).card:ℚ) - waveDC n t c -
          3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) ≤ wavePairPrice n t c := by
  have he := mt (wave_grid_tail99 ((by norm_num : 3 ≤ 256).trans hn)) hf
  push Not at he
  obtain ⟨t,ht,hm,h⟩ := he
  refine ⟨t,ht,hm,fun r => (h r).1,?_⟩
  intro r c hc
  have hh : (waveBase n t).card - ((waveOuter n t r).card:ℚ) ≤
      waveDC n t c + waveTensorCost n t (waveExactRadius n) c :=
    le_of_not_gt fun hlt => (h r).2 ⟨c,hc,hlt⟩
  linarith only [hh,wave_distinct_price hn ht hc]

theorem wave_pair_witness (hn : 256 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ R, ∀ c ∈ Icc 1 (scanY n 2),
        waveDC n t c + 3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) <
          (waveBase n t).card - ((waveOuter n t R).card:ℚ) →
        ∃ m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1,
          lambda2Weight (cap2SetSelbergSupport n c) m ≠ 0 ∧
          (wavePairRate n m:ℤ)*genPrimorial n*m + 20*(2*((genPrimorial n).sqrt*(m.sqrt:ℤ))+1) ≤
            20*waveBetween n t m := by
  obtain ⟨t,ht,hm,_,he⟩ := wave_pair_miss hn hf
  refine ⟨t,ht,hm,?_⟩
  intro R c hc h
  have hp : 0 < wavePairPrice n t c := by linarith only [he R c hc,h]
  by_contra! hh
  apply hp.ne'
  refine sum_eq_zero fun m hmem => ?_
  by_cases hz : lambda2Weight (cap2SetSelbergSupport n c) m = 0
  · simp [hz]
  · have hx := (wave_pair_activation n t m).not.mpr (hh m hmem hz).not_ge
    simp [Nat.eq_zero_of_not_pos hx]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
