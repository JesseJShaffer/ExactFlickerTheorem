import ShiftFourth
import DyadicLoss
import ReversePrices
import CrestTerminal
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem initial_mean {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) (k : ℕ) :
    ((N:ℤ)-19)*shiftLength N k < (2:ℤ)^k * clipMass N (firstWidth N) := by
  have hh := (shift_sizes (show 10 ≤ N by linarith)).1
  have h : ∑ _i ∈ range (firstWidth N), ((N:ℤ)-19) < clipMass N (firstWidth N) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    intro i hi
    exact clip_forced hn hd (Nat.le_of_lt_succ ((mem_range.mp hi).trans_le hh))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  rw [shiftLength,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℤ)^k))

theorem fourth_required {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    (((N:ℤ)-19)*shiftLength N (shiftLevels N))^4 <
      (shiftLevels N : ℤ)^3 * scaleCost N (shiftLevels N) := by
  obtain ⟨_,hl,_⟩ := shift_sizes (show 10 ≤ N by linarith)
  apply lt_of_lt_of_le _ (signed_fourth N (shiftLevels N))
  apply pow_lt_pow_left₀ _ _ (by norm_num)
  · linarith only [initial_mean hn hd (shiftLevels N),mass_terminal hl.le]
  · exact mul_nonneg (by linarith) (by positivity)

theorem fourth_discount {N : ℕ} (hn : 2^25 ≤ N)
    (hp : ∀ x : ℕ, N*N ≤ x → 2^(36*x/25) ≤ primorialUpTo x) (hd : ¬ShellPrime N) :
    ((5*(N:ℤ)-19)*shiftLength N (shiftLevels N))^4 <
      (shiftLevels N : ℤ)^3 * scaleCost N (shiftLevels N) := by
  obtain ⟨_,hl,hu⟩ := shift_sizes (show 10 ≤ N by linarith)
  apply lt_of_lt_of_le _ (signed_fourth N (shiftLevels N))
  apply pow_lt_pow_left₀ _ _ (by norm_num)
  · linarith only [initial_mean hn hd (shiftLevels N),terminal_discount hn hp hl.le hu]
  · exact mul_nonneg (by linarith) (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
