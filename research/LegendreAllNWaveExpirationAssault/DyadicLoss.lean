import ReversePrices
import CrestTerminal
import PowerChange
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def shiftLevels (N : ℕ) := Nat.log 2 N + 6
def firstWidth (N : ℕ) := shellTop N / 2^shiftLevels N + 1
def shiftLength (N k : ℕ) := firstWidth N * 2^k

theorem shift_sizes {N : ℕ} (hn : 10 ≤ N) :
    firstWidth N ≤ N/25+1 ∧ shellTop N < shiftLength N (shiftLevels N) ∧
    shiftLength N (shiftLevels N) ≤ shellTop N + 64*N := by
  have hp : 0 < 2^shiftLevels N := by positivity
  have hl : 32*N < 2^shiftLevels N := by
    have hh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    rw [pow_succ] at hh
    rw [shiftLevels,pow_add]
    linarith only [hh]
  have hu : 2^shiftLevels N ≤ 64*N := by
    rw [shiftLevels,pow_add]
    linarith only [Nat.pow_log_le_self 2 (by linarith : N ≠ 0)]
  have hs : 25 * (shellTop N / 2^shiftLevels N) ≤ N := by
    have ha : 25*shellTop N ≤ N * 2^shiftLevels N := by
      rw [shell_top_eval]
      nlinarith only [Nat.mul_le_mul_left N hl.le,Nat.mul_le_mul_left N hn]
    exact Nat.le_of_mul_le_mul_right (by rw [mul_assoc]
                                         exact (Nat.mul_le_mul_left 25 (Nat.div_mul_le_self _ _)).trans ha) hp
  refine ⟨Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by norm_num : 0<25)).mpr
    (by rwa [mul_comm])),?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  · rw [shiftLength,firstWidth,add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hu

/-- A signed comparison of adjacent groups with the same number of shifts. -/
def tilt (N m : ℕ) := 2*clipMass N m - clipMass N (2*m)

theorem tilt_balance (N m : ℕ) :
    tilt N m = ∑ i ∈ range m, (clipScore N i - clipScore N (m+i)) := by
  rw [tilt,two_mul m,clipMass,clipMass,sum_range_add,sum_sub_distrib]
  ring

/-- Only downward changes in the mean are charged. A step doubles the
previous bill so that all denominators match the new length. -/
def shiftLoss (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*shiftLoss N k + (tilt N (shiftLength N k)).toNat

theorem loss_cover (N k : ℕ) :
    (2:ℤ)^k * clipMass N (firstWidth N) ≤
      clipMass N (shiftLength N k) + shiftLoss N k := by
  induction k with
  | zero => simp [shiftLoss,shiftLength]
  | succ k ih =>
    have he : shiftLength N (k+1) = 2*shiftLength N k := by
      rw [shiftLength,shiftLength,pow_succ]; ring
    rw [he,shiftLoss,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    have hl := Int.self_le_toNat (tilt N (shiftLength N k))
    rw [tilt] at hl ⊢
    linarith only [ih,hl]

theorem lost_beginning {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) (k : ℕ) :
    ((N:ℤ)-19)*shiftLength N k < clipMass N (shiftLength N k) + shiftLoss N k := by
  have hh := (shift_sizes (show 10 ≤ N by linarith)).1
  have h : ∑ _i ∈ range (firstWidth N), ((N:ℤ)-19) < clipMass N (firstWidth N) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    intro i hi
    exact clip_forced hn hd (Nat.le_of_lt_succ ((mem_range.mp hi).trans_le hh))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  apply lt_of_lt_of_le _ (loss_cover N k)
  rw [shiftLength,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℤ)^k))

theorem missed_drop {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    ((N:ℤ)-19)*shiftLength N (shiftLevels N) < shiftLoss N (shiftLevels N) := by
  obtain ⟨_,hl,_⟩ := shift_sizes (show 10 ≤ N by linarith)
  linarith only [lost_beginning hn hd (shiftLevels N),mass_terminal hl.le]

theorem missed_discount_drop {N : ℕ} (hn : 2^25 ≤ N)
    (hp : ∀ x : ℕ, N*N ≤ x → 2^(36*x/25) ≤ primorialUpTo x) (hd : ¬ShellPrime N) :
    (5*(N:ℤ)-19)*shiftLength N (shiftLevels N) < shiftLoss N (shiftLevels N) := by
  obtain ⟨_,hl,hu⟩ := shift_sizes (show 10 ≤ N by linarith)
  linarith only [lost_beginning hn hd (shiftLevels N),terminal_discount hn hp hl.le hu]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
