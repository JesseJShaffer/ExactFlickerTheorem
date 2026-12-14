module

public import FTDM_Orthogonal_WaveModulator.FTDMWaveform
public import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler

@[expose] public section

/-- Partial-channel pulse survivor state over an arbitrary finite active prime channel list `channels : List ℕ`. -/
def partialChannelSurvivor (channels : List ℕ) (n : ℕ) : Bool :=
  channels.all (fun q => PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (n - 1) 1 == 0)

/-- Partial-channel FTDM frequency-wave survivor state (`scaledFreqPulse q n == 0`). -/
def partialFreqWaveSurvivor (channels : List ℕ) (n : ℕ) : Bool :=
  channels.all (fun q => PrimeWavePulseFrequencyBridge.scaledFreqPulse q n == 0)

/-- Square-onset gated FTDM frequency-wave sampler (`!Nat.ble (q * q) n || scaledFreqPulse q n == 0`, zero decidable tactic). -/
def gatedFreqWaveSampler (channels : List ℕ) (n : ℕ) : Bool :=
  channels.all (fun q => !Nat.ble (q * q) n || (PrimeWavePulseFrequencyBridge.scaledFreqPulse q n == 0))

theorem partialChannelSurvivor_antitone_append (c₁ c₂ : List ℕ) (n : ℕ) :
    partialChannelSurvivor (c₁ ++ c₂) n = true → partialChannelSurvivor c₁ n = true := by
  unfold partialChannelSurvivor
  rw [List.all_append, Bool.and_eq_true]
  exact And.left

theorem partialChannelSurvivor_sound_for_primes {channels : List ℕ} {p : ℕ}
    (hp : Nat.Prime p) (h_ch : ∀ q ∈ channels, 2 ≤ q ∧ q < p) :
    partialChannelSurvivor channels p = true := by
  unfold partialChannelSurvivor
  rw [List.all_eq_true]
  intro q hq
  rw [beq_iff_eq]
  obtain ⟨hq2, hqp⟩ := h_ch q hq
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd
    (by linarith) (hsub.symm ▸ hp.pos), hsub]
  intro hdvd
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> linarith

theorem partialChannelSurvivor_eq_partialFreqWaveSurvivor {channels : List ℕ} {n : ℕ}
    (hn : 1 ≤ n) (h_ch : ∀ q ∈ channels, 1 ≤ q) :
    partialChannelSurvivor channels n = partialFreqWaveSurvivor channels n := by
  apply Bool.eq_iff_iff.mpr
  unfold partialChannelSurvivor partialFreqWaveSurvivor
  rw [List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun q hq => ?_
  rw [beq_iff_eq, beq_iff_eq]
  have hq1 : 1 ≤ q := h_ch q hq
  have heq := PrimeWavePulseFrequencyBridge.scaledFreqPulse_eq_q_mul_bPulse hq1 hn
  rw [Nat.add_zero] at heq
  rw [heq, mul_eq_zero]
  have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by linarith)
  exact ⟨fun hb0 => Or.inr (by exact_mod_cast hb0),
    fun h => by exact_mod_cast h.resolve_left hq_ne⟩

theorem gatedFreqWaveSampler_iff_unifiedPrime_and_PA {channels : List ℕ} {n : ℕ}
    (hn : 2 ≤ n)
    (h_comp : PrimePulseGenerator.PrimeKnowledgeRules.IsSqrtCompletePrimeList channels n) :
    gatedFreqWaveSampler channels n = true ↔
      (n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
       (FTDMWaveform.buildFTDMWindowDeconstruction {n}).primesPA = {n}) := by
  have hn1 : 1 ≤ n := by linarith
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  unfold gatedFreqWaveSampler
  rw [List.all_eq_true]
  constructor
  · intro hall
    have hprime : n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
      apply (PrimeWavePulseFrequencyBridge.zero_scaledFreqPulse_le_sqrt_iff_prime hn).mp
      intro q hq hq_le
      have hq_mem : q ∈ channels := h_comp.2 q hq hq_le
      have hsq : q * q ≤ n :=
        (Nat.mul_le_mul hq_le hq_le).trans (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).1
      have hble : Nat.ble (q * q) n = true := Nat.ble_eq.mpr hsq
      have hgate := hall q hq_mem
      rw [hble] at hgate
      simpa using hgate
    have hdec := (FTDMWaveform.ftdmWindowDeconstruction_exact_partition ({n} : Finset ℕ)
      (fun m hm => (Finset.mem_singleton.mp hm) ▸ hn1)).2.1
    refine ⟨hprime, ?_⟩
    rw [hdec, Finset.filter_eq_self.mpr]
    intro m hm
    exact (Finset.mem_singleton.mp hm) ▸ hprime
  · rintro ⟨hp, _⟩ q hq_mem
    have hq2 : 2 ≤ q := h_comp.1 q hq_mem
    cases hble : Nat.ble (q * q) n
    · rfl
    · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
      have hsq : q * q ≤ n := Nat.ble_eq.mp hble
      have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq2
      have hndvd : ¬ (q ∣ n) := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> linarith
      have heq := PrimeWavePulseFrequencyBridge.scaledFreqPulse_eq_q_mul_bPulse (by linarith) hn1
      rw [Nat.add_zero] at heq
      have hbp0 : PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (n - 1) 1 = 0 :=
        (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd
          (by linarith) (hsub.symm ▸ hn1)).mpr (hsub.symm ▸ hndvd)
      rw [heq, hbp0]; simp

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler
