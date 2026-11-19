module

public import FTDM_Orthogonal_WaveModulator.ExactRSCBridge
public import FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform

@[expose] public section

/-- Exact FTDM sample at physical coordinate `n ≥ 1` bundling `(t_wave, r_slot)`, 5-tuple `IndexedRSC5Tuple`, and `ExactSpecies14`. -/
structure ExactFTDMSample (A : ℕ) where
  n : ℕ
  grid : Topologies.CoordinateGridTopology.GridCoord A
  rsc5 : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
  species : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14

theorem exactFTDMSample_prime_iff_zero_freq_pulses {A : ℕ} (_hA : 2 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ↔
      ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        PrimeWavePulseFrequencyBridge.scaledFreqPulse q n = 0 :=
  (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn).trans
    (PrimeWavePulseFrequencyBridge.zero_scaledFreqPulse_le_sqrt_iff_prime hn).symm

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
