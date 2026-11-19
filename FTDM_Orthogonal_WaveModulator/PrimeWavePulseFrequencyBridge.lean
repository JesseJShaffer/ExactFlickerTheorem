module

public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import PrimePulseGenerator.FTDMPrimeSourceGenerator

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge

@[expose] public section

/-- Frequency-projected divisibility pulse `(wOrth q X 0 + 1)` scaled in `ℤ` without rational division. -/
def scaledFreqPulse (q X : ℕ) : ℤ :=
  OrthogonalFrequencyTDMmultiplexor.wOrth q X 0 + 1

theorem scaledFreqPulse_eq_q_mul_bPulse {q X : ℕ} (hq : 1 ≤ q) (hX : 1 ≤ X) :
    scaledFreqPulse q (X + 0) =
      (q : ℤ) * (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (X - 1) 1 : ℤ) := by
  have hsub : X - 1 + 1 = X := Nat.sub_add_cancel hX
  rw [Nat.add_zero]
  unfold scaledFreqPulse OrthogonalFrequencyTDMmultiplexor.wOrth
  rw [Nat.zero_mod]
  by_cases hdvd : q ∣ X
  · have hmod : X % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hbp : PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (X - 1) 1 = 1 :=
      (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_one_iff_dvd hq
        (hsub.symm ▸ hX)).mpr (hsub.symm ▸ hdvd)
    rw [hmod, hbp]; simp
  · have hmod : X % q ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hbp : PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (X - 1) 1 = 0 :=
      (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd hq
        (hsub.symm ▸ hX)).mpr (hsub.symm ▸ hdvd)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hmod), hbp]; simp

theorem zero_scaledFreqPulse_le_sqrt_iff_prime {X : ℕ} (hX : 2 ≤ X) :
    (∀ q : ℕ, Nat.Prime q → q ≤ Topologies.Domains.NaturalNumbers.isqrtExec X → scaledFreqPulse q X = 0) ↔
      X ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  rw [← PrimePulseGenerator.FTDMPrimeSourceGenerator.prefixWaveSurvivorPrimeSet_eq_unified]
  change _ ↔ (2 ≤ X ∧ ∀ q : ℕ, Nat.Prime q → q * q ≤ X → ¬ (q ∣ X))
  have hzero_iff : ∀ {q : ℕ}, Nat.Prime q → (scaledFreqPulse q X = 0 ↔ ¬ (q ∣ X)) := by
    intro q hq
    have heq := scaledFreqPulse_eq_q_mul_bPulse hq.pos (by linarith : 1 ≤ X)
    rw [Nat.add_zero] at heq
    rw [heq, mul_eq_zero]
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hsub : X - 1 + 1 = X := Nat.sub_add_cancel (by linarith)
    constructor
    · intro h
      have hb0 : PrimePulseGenerator.PrimePulseGeneratorSource.bPulse q (X - 1) 1 = 0 := by
        exact_mod_cast h.resolve_left hq_ne
      exact hsub ▸ (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd
        hq.pos (hsub.symm ▸ (by linarith : 1 ≤ X))).mp hb0
    · intro hnd
      right
      exact_mod_cast (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse_eq_zero_iff_not_dvd
        hq.pos (hsub.symm ▸ (by linarith : 1 ≤ X))).mpr (hsub.symm ▸ hnd)
  constructor
  · intro hall
    refine ⟨hX, fun q hq hq_sq => (hzero_iff hq).mp (hall q hq ?_)⟩
    by_contra hgt
    have hle : Topologies.Domains.NaturalNumbers.isqrtExec X + 1 ≤ q :=
      Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hsq_gt := (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).2
    exact Nat.not_lt_of_ge ((Nat.mul_le_mul hle hle).trans hq_sq) hsq_gt
  · rintro ⟨_, hno⟩ q hq hq_le
    apply (hzero_iff hq).mpr
    exact hno q hq ((Nat.mul_le_mul hq_le hq_le).trans
      (Topologies.Domains.NaturalNumbers.isqrtExec_spec X).1)

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge
