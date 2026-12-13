module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (waveInterval waveIsDead live_frame_to_legendre)

/-- At the diagonal width `A=N` and phase `1`, the two consecutive complete
waves cover precisely the open square shell. This gives the exact logical
strength of a two-wave survival claim at the shell's own width. -/
theorem diagonal_two_wave_survival_iff_legendre (N : ℕ) :
    ¬ (waveIsDead N 1 N ∧ waveIsDead N 1 (N + 1)) ↔
      ∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) := by
  constructor
  · intro pairLive
    by_cases firstDead : waveIsDead N 1 N
    · have secondLive : ¬ waveIsDead N 1 (N + 1) :=
        fun h => pairLive ⟨firstDead, h⟩
      exact live_frame_to_legendre
        (by nlinarith : N * N < (N + 1) * N + 1)
        (by nlinarith : (N + 1 + 1) * N + 1 ≤ (N + 1) * (N + 1)) secondLive
    · exact live_frame_to_legendre
        (by nlinarith : N * N < N * N + 1)
        (by nlinarith : (N + 1) * N + 1 ≤ (N + 1) * (N + 1)) firstDead
  · rintro ⟨p, pp, lo, hi⟩ ⟨firstDead, secondDead⟩
    by_cases hmiddle : p < (N + 1) * N + 1
    · have hp : p ∈ waveInterval N 1 N :=
        Finset.mem_Ico.mpr ⟨by nlinarith, hmiddle⟩
      exact (firstDead p hp) pp
    · have hp : p ∈ waveInterval N 1 (N + 1) :=
        Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hmiddle, by nlinarith⟩
      exact (secondDead p hp) pp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
