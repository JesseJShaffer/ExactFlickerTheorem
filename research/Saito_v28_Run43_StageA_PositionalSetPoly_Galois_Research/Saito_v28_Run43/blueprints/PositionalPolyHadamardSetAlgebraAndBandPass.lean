module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.ExactSpeciesBridge
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Run43.FAPAPositional
@[expose] public section

open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open FlickerWaveform.ExactFlicker

abbrev Species := ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
abbrev Address := ℕ × ℕ

def bandPass (z on off : ℕ) : ℕ := active z on * active off z

theorem bandPass_binary (z on off : ℕ) : bandPass z on off = 0 ∨ bandPass z on off = 1 := by
  rcases active_is_binary z on with h | h <;>
    rcases active_is_binary off z with k | k <;> simp [bandPass, h, k]

theorem bandPass_inside {z on off : ℕ} (h : on ≤ z) (k : z ≤ off) :
    bandPass z on off = 1 := by simp [bandPass, active_after h, active_after k]

theorem bandPass_before {z on off : ℕ} (h : z < on) : bandPass z on off = 0 := by
  simp [bandPass, active_before h]

theorem bandPass_after {z on off : ℕ} (h : off < z) : bandPass z on off = 0 := by
  simp [bandPass, active_before h]

theorem bandPass_switch (X : ℤ) (z on off : ℕ) :
    X ^ bandPass z on off = 1 + (bandPass z on off : ℤ) * (X - 1) :=
  multiplicative_switch X _ (bandPass_binary z on off)

/-- The pointwise source guard is exactly zero-fiber membership with cofactor onset. -/
theorem properFlicker_witness_iff (w : WaveShearQuotientWitness) (hp : w.d.Prime) :
    ProperFlicker w.d w.cardinal ↔ w.isZeroFiberHit ∧ w.d ≤ w.u_cof := by
  constructor
  · intro h
    have hit := (zeroFiberHit_iff_dvd w).2 h.2.1
    refine ⟨hit, ?_⟩
    have sq := h.2.2
    rw [hit.2] at sq
    rcases Nat.lt_or_ge w.u_cof w.d with hlt | hge
    · exact False.elim (Nat.not_lt_of_ge sq (Nat.mul_lt_mul_of_pos_left hlt hp.pos))
    · exact hge
  · rintro ⟨hit, onset⟩
    refine ⟨hp, (zeroFiberHit_iff_dvd w).1 hit, ?_⟩
    rw [hit.2]
    exact Nat.mul_le_mul_left w.d onset

/-- Boolean masks are separate from signed Catalan amplitudes. -/
def maskCoeff (S : Finset Address) (k : Address) : ℤ := if k ∈ S then 1 else 0

theorem mask_inter (S T : Finset Address) (k : Address) :
    maskCoeff (S ∩ T) k = maskCoeff S k * maskCoeff T k := by
  by_cases h : k ∈ S <;> by_cases j : k ∈ T <;> simp [maskCoeff, h, j]

theorem mask_union (S T : Finset Address) (k : Address) :
    maskCoeff (S ∪ T) k = maskCoeff S k + maskCoeff T k - maskCoeff S k * maskCoeff T k := by
  by_cases h : k ∈ S <;> by_cases j : k ∈ T <;> norm_num [maskCoeff, h, j]

theorem mask_difference (S T : Finset Address) (k : Address) :
    maskCoeff (S \ T) k = maskCoeff S k - maskCoeff S k * maskCoeff T k := by
  by_cases h : k ∈ S <;> by_cases j : k ∈ T <;> norm_num [maskCoeff, h, j]

theorem mask_readout (S : Finset Address) : ∑ k ∈ S, maskCoeff S k = (S.card : ℤ) := by
  calc
    ∑ k ∈ S, maskCoeff S k = ∑ _k ∈ S, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [maskCoeff, hk]
    _ = (S.card : ℤ) := by simp

/-- Clip the actual native polynomial by its physical carrier and pointwise onset. -/
def properWeight (R : Finset ℕ) (p : ℕ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n ∈ R ∧ p.Prime ∧ p ∣ n ∧ p * p ≤ n then w n else 0

theorem clipped_native_grid_eq_quotient (sp : Species) (hsp : sp ≠ .UNIT)
    (R : Finset ℕ) (p : ℕ) (w : ℕ → ℚ) {A W U : ℕ}
    (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) :
    pulseGridFlickerPoly sp (properWeight R p w) A W U =
    quotientZoneFlickerPoly sp (properWeight R p w) A W U :=
  pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp hsp (properWeight R p w) hA hW hdvd

end
end ExactFlickerTheorem.Run43.FAPAPositional
