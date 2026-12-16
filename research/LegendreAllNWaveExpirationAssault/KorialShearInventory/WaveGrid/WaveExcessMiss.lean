import WaveExcessPrice
import WaveTailFloor
import WaveTensorScale
import WaveTensorPrice
import WaveGridSplit
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave Park01Legendre942 LegendreTail98LargeLcmAndBlockPure
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
variable {n t c : ℕ}

theorem wave_excess_miss (hn : 256 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      (∀ R, ¬ WaveGridRoom n t R) ∧
      ∀ R, ∀ c ∈ Icc 1 (scanY n 2),
        (waveBase n t).card - ((waveOuter n t R).card:ℚ) - waveDC n t c -
          waveExcessPrice n t (waveExactRadius n) c (genPrimorial n).sqrt ≤
            3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) := by
  have he := mt (wave_grid_tail99 ((by norm_num : 3 ≤ 256).trans hn)) hf
  push Not at he
  obtain ⟨t,ht,hm,h⟩ := he
  refine ⟨t,ht,hm,fun r => (h r).1,?_⟩
  intro r c hc
  have hh : (waveBase n t).card - ((waveOuter n t r).card:ℚ) ≤
      waveDC n t c + waveTensorCost n t (waveExactRadius n) c :=
    le_of_not_gt fun hlt => (h r).2 ⟨c,hc,hlt⟩
  linarith only [hh,wave_tensor_excess_bound (t := t) (R := waveExactRadius n) hn hc]

theorem wave_excess_recovery (hn : 256 ≤ n)
    (h : ∀ t ∈ freshGaps n 2, dualTrough n t → ∃ R, WaveGridRoom n t R ∨
      ∃ c ∈ Icc 1 (scanY n 2),
        3*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) <
          (waveBase n t).card - ((waveOuter n t R).card:ℚ) - waveDC n t c -
            waveExcessPrice n t (waveExactRadius n) c (genPrimorial n).sqrt) :
    Tail99BlockPureFloor n := by
  by_contra hf
  obtain ⟨t,ht,hm,hg,he⟩ := wave_excess_miss hn hf
  obtain ⟨r,hr⟩ := h t ht hm
  obtain ⟨c,hc,hlt⟩ := hr.resolve_left (hg r)
  exact hlt.not_ge (he r c hc)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
