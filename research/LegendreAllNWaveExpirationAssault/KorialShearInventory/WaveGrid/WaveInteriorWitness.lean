import WaveInteriorPrice
import WaveTerminalWeights
import WaveAddressPairs
import WaveRepeatedLimit
import WavePairExcess
import WaveTensorScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c : ℕ}

/-- The remaining charge needs both an address-pair excess and a nonterminal
    representation. The short divisor is forced before any column estimates. -/
theorem wave_interior_witness (hn : 256 ≤ n) (ht : t ∈ freshGaps n 2)
    (hc : c ∈ Icc 1 (scanY n 2)) {B : Finset ℕ} (hp : 0 < waveInteriorPrice n t c B) :
    ∃ m ∈ (cap2LcmImage (cap2SetSelbergSupport n c)).erase 1,
      lambda2Weight (cap2SetSelbergSupport n c) m ≠ 0 ∧
      (genPrimorial n).sqrt*(m.sqrt:ℚ) < |(waveTensorRead n t (waveExactRadius n) m:ℚ)| ∧
      (wavePairRate n m:ℤ)*genPrimorial n*m + 20*(2*((genPrimorial n).sqrt*(m.sqrt:ℤ))+1) ≤
        20*waveBetween n t m ∧
      (scanY n 2 < m → ∃ d ∈ waveShortAxis n c m, d ∉ B ∨
        (¬ Nat.Prime d ∧ 2 ≤ (waveShortAxis n c m).card)) := by
  unfold waveInteriorPrice at hp
  dsimp only at hp
  obtain ⟨m,hm,hpos⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨hm,hout⟩ := mem_filter.mp hm
  have hz : lambda2Weight (cap2SetSelbergSupport n c) m ≠ 0 := by
    intro h
    simp [h] at hpos
  have he : (genPrimorial n).sqrt*(m.sqrt:ℚ) <
      |(waveTensorRead n t (waveExactRadius n) m:ℚ)| := by
    by_contra! h
    rw [max_eq_right (sub_nonpos.mpr h)] at hpos
    simp at hpos
  have hq := lt_of_lt_of_le ((sub_pos.mpr he).trans_le (le_max_left _ _))
    (wave_pair_read hn ht hc hm)
  refine ⟨m,hm,hz,he,(wave_pair_activation _ _ _).mp (by exact_mod_cast hq),?_⟩
  intro h
  by_contra! hf
  apply hout
  refine mem_filter.mpr ⟨(mem_erase.mp hm).2,h,?_,fun d hd => (hf d hd).1⟩
  by_cases hs : (waveShortAxis n c m).card ≤ 1
  · exact Or.inl hs
  refine Or.inr fun d hd => ?_
  by_contra hh
  exact hs (Nat.lt_succ_iff.mp ((hf d hd).2 hh))


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
