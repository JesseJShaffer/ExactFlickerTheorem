module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- The first phase-aligned wave after the lower square starts within one
anchor width of that square. A pair of waves fits if `3A ≤ 2N+1`. -/
theorem adjacent_wave_pair_placement {N A δ : ℕ} (hA : 0 < A)
    (hδ : δ < A) (hAN : A ≤ N) (hwidth : 3 * A ≤ 2 * N + 1) :
    ∃ j : ℕ, 1 ≤ j ∧ N * N < j * A + δ ∧
      j * A + δ ≤ N * N + A ∧
      (j + 2) * A + δ ≤ (N + 1) * (N + 1) := by
  let m := N * N + 1 - δ
  let j := (m + A - 1) / A
  have hδle : δ ≤ N * N := by nlinarith
  have hm_eq : m + δ = N * N + 1 := Nat.sub_add_cancel (by nlinarith : δ ≤ N * N + 1)
  have hm_pos : 1 ≤ m := by nlinarith
  have hma : 1 ≤ m + A := by nlinarith
  have hma_eq : m + A - 1 + 1 = m + A := Nat.sub_add_cancel hma
  have hmod : (m + A - 1) % A < A := Nat.mod_lt _ hA
  have hdiv : j * A + (m + A - 1) % A = m + A - 1 := by
    dsimp only [j]
    rw [mul_comm]
    exact Nat.div_add_mod (m + A - 1) A
  have hjpos : 1 ≤ j := (Nat.le_div_iff_mul_le hA).mpr (by nlinarith)
  have hstart_lo : N * N < j * A + δ := by nlinarith
  have hstart_hi : j * A + δ ≤ N * N + A := by
    nlinarith [Nat.zero_le ((m + A - 1) % A)]
  refine ⟨j, hjpos, hstart_lo, hstart_hi, ?_⟩
  nlinarith [hstart_hi]

/-- A paired full-wave certificate gives a prime only when both waves are
physically contained in the same open square shell. -/
theorem adjacent_wave_shell_receiver {N A δ j : ℕ} (hA : 0 < A)
    (hlo : N * N < j * A + δ)
    (hhi : (j + 2) * A + δ ≤ (N + 1) * (N + 1))
    (hpair : ¬ (waveIsDead A δ j ∧ waveIsDead A δ (j + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  by_cases hdead : waveIsDead A δ j
  · have hlive : ¬ waveIsDead A δ (j + 1) := fun h => hpair ⟨hdead, h⟩
    exact live_frame_to_legendre (by nlinarith : N * N < (j + 1) * A + δ)
      (by simpa [show j + 1 + 1 = j + 2 by ring] using hhi) hlive
  · exact live_frame_to_legendre hlo (by nlinarith : (j + 1) * A + δ ≤ (N + 1) * (N + 1)) hdead

/-- A finite adjacent-wave prefix yields a prime in a square shell when the
selected pair starts before the first possible double obstruction. -/
theorem adjacent_wave_prefix_shell_receiver {N A δ J : ℕ} (hA : 0 < A)
    (hδ : δ < A) (hAN : A ≤ N) (hwidth : 3 * A ≤ 2 * N + 1)
    (hhorizon : N * N + A < J * A + δ)
    (hprefix : ∀ j : ℕ, 1 ≤ j → j < J →
      ¬ (waveIsDead A δ j ∧ waveIsDead A δ (j + 1))) :
    ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  obtain ⟨j, hjpos, hlo, hstart, hhi⟩ := adjacent_wave_pair_placement hA hδ hAN hwidth
  have hjJ : j < J := by
    by_contra hnot
    have hle : J ≤ j := Nat.le_of_not_gt hnot
    nlinarith [Nat.mul_le_mul_right A hle]
  exact adjacent_wave_shell_receiver hA hlo hhi (hprefix j hjpos hjJ)

/-- A stage handoff from width `A` to any later takeover index `H`.
The physical threshold is the square at `H-1`, plus one width of phase slack. -/
theorem adjacent_wave_stage_handoff {A δ J H : ℕ} (hA : 0 < A)
    (hδ : δ < A)
    (hthreshold : (H - 1) * (H - 1) + A < J * A + δ)
    (hprefix : ∀ j : ℕ, 1 ≤ j → j < J →
      ¬ (waveIsDead A δ j ∧ waveIsDead A δ (j + 1))) :
    ∀ N : ℕ, A ≤ N → N < H → 3 * A ≤ 2 * N + 1 →
      ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  intro N hAN hNH hwidth
  have hNle : N ≤ H - 1 := Nat.le_sub_one_of_lt hNH
  have hsq : N * N ≤ (H - 1) * (H - 1) := Nat.mul_le_mul hNle hNle
  exact adjacent_wave_prefix_shell_receiver hA hδ hAN hwidth
    (by nlinarith [hsq, hthreshold]) hprefix

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
