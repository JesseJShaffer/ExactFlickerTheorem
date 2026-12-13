module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- A full period with all its ordinary coprime positions can be prime-free
once the physical address has passed the square-frontier certificate. -/
theorem thirty_wave_at_10801_is_dead : waveIsDead 30 1 360 := by
  intro x hx
  simp only [waveInterval, Finset.mem_Ico] at hx
  have h : 10801 ≤ x ∧ x < 10831 := by norm_num at hx ⊢; exact hx
  rcases h with ⟨hlo, hhi⟩
  interval_cases x <;> norm_num

/-- Coprime occupancy persists in the same dead physical wave. -/
theorem thirty_dead_wave_has_coprime_address :
    ∃ x ∈ waveInterval 30 1 360, Nat.Coprime x 30 ∧ ¬ Nat.Prime x := by
  refine ⟨10801, ?_, by norm_num, ?_⟩
  · simp only [waveInterval, Finset.mem_Ico]
    norm_num
  · exact thirty_wave_at_10801_is_dead 10801 (by
      simp only [waveInterval, Finset.mem_Ico]
      norm_num)

private theorem thirty_dead_pair_component (j : ℕ)
    (hj : j = 4484 ∨ j = 4485) : waveIsDead 30 1 j := by
  rcases hj with rfl | rfl
  · intro x hx
    simp only [waveInterval, Finset.mem_Ico] at hx
    have h : 134521 ≤ x ∧ x < 134551 := by norm_num at hx ⊢; exact hx
    rcases h with ⟨lo, hi⟩
    interval_cases x <;> norm_num
  · intro x hx
    simp only [waveInterval, Finset.mem_Ico] at hx
    have h : 134551 ≤ x ∧ x < 134581 := by norm_num at hx ⊢; exact hx
    rcases h with ⟨lo, hi⟩
    interval_cases x <;> norm_num

/-- Two old waves die inside a live seven-subwave promoted wave. -/
theorem dead_thirty_pair_inside_live_210_wave :
    waveIsDead 30 1 4484 ∧ waveIsDead 30 1 4485 ∧ ¬ waveIsDead 210 1 640 := by
  refine ⟨thirty_dead_pair_component 4484 (Or.inl rfl),
    thirty_dead_pair_component 4485 (Or.inr rfl), ?_⟩
  intro dead
  exact (dead 134401 (by simp only [waveInterval, Finset.mem_Ico]; norm_num)) (by norm_num)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
