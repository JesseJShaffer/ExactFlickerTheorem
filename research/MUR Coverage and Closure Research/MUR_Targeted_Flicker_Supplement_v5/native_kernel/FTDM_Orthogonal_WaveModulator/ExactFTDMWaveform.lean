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
  deriving DecidableEq, Repr

/-- Computable FTDM band-decoded `ExactFTDMSample A` constructor (`v1.5.5` Carrier Continuity Lock). -/
def decodeExactFTDMSample (A : ℕ) (hA : 1 ≤ A) (n : ℕ) : ExactFTDMSample A :=
  let rsc := ExactRSCBridge.bandDecodedIndexedRSC5 n
  { n := n
    grid := Topologies.CoordinateGridTopology.toGridCoord A hA n
    rsc5 := rsc
    species := ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple rsc }

theorem exactFTDMSample_prime_iff_zero_freq_pulses {A : ℕ} (_hA : 2 ≤ A) {n : ℕ} (hn : 2 ≤ n) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_A ↔
      ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
        PrimeWavePulseFrequencyBridge.scaledFreqPulse q n = 0 :=
  (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn).trans
    (PrimeWavePulseFrequencyBridge.zero_scaledFreqPulse_le_sqrt_iff_prime hn).symm

theorem decodeExactFTDMSample_sound {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
    let S := decodeExactFTDMSample A hA n
    Topologies.CoordinateGridTopology.ofGridCoord S.grid = n ∧
    (1 ≤ n →
      S.rsc5 = ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n ∧
      S.species = ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n) ∧
    (2 ≤ n →
      (S.species = .P_A ↔
        ∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec n →
          PrimeWavePulseFrequencyBridge.scaledFreqPulse q n = 0)) := by
  dsimp only [decodeExactFTDMSample]
  refine ⟨Topologies.CoordinateGridTopology.ofGridCoord_toGridCoord hA n, ?_, ?_⟩
  · intro hn1
    have hrsc := (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn1).1
    exact ⟨hrsc, by rw [hrsc]; rfl⟩
  · intro hn2
    have hrsc := (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical (by linarith : 1 ≤ n)).1
    rw [hrsc]
    exact (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hn2).trans
      (PrimeWavePulseFrequencyBridge.zero_scaledFreqPulse_le_sqrt_iff_prime hn2).symm

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform
