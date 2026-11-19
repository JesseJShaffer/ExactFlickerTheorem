module

public import FTDM_Orthogonal_WaveModulator.FTDMWaveform
public import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler

@[expose] public section

/-- Partial-channel pulse survivor state over an arbitrary finite active prime channel list `channels : List ℕ`. -/
def partialChannelSurvivor (channels : List ℕ) (n : ℕ) : Bool :=
  channels.all (fun q => PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (n - 1) 1 == 0)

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

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler
