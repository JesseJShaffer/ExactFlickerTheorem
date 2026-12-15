import RootBudget
import EarlierMass
import ReversePrices
import DyadicLoss
import PowerChange
import SourceExchange
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem retained_mean {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) (k : ℕ) :
    (8*(N:ℤ)-19)*shiftLength N k < 2^k*clipMass N (firstWidth N) := by
  have hh := (shift_sizes (show 10 ≤ N by linarith)).1
  have h : ∑ _i ∈ range (firstWidth N), (8*(N:ℤ)-19) < clipMass N (firstWidth N) := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    intro i hi
    exact clip_octaves hn hd (Nat.le_of_lt_succ ((mem_range.mp hi).trans_le hh))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  rw [shiftLength,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left h (by positivity : 0 < (2:ℤ)^k))

theorem effective_loss {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    (8*(N:ℤ)-19)*shiftLength N (shiftLevels N) < shiftLoss N (shiftLevels N) := by
  have ht := (shift_sizes (show 10 ≤ N by linarith)).2.1
  linarith only [retained_mean hn hd (shiftLevels N),loss_cover N (shiftLevels N),mass_terminal ht.le]

theorem retained_sizes {N b : ℕ} (hn : 2^25 ≤ N) (hb : 4 ≤ b) (hr : 2^(2^b) ≤ N) :
    let m := shiftLength N (shiftLevels N-b)
    shellTop N ≤ 2^b*m ∧ 8*m ≤ shellTop N ∧ 2^b*m ≤ 2*shellTop N := by
  intro m
  obtain ⟨_,hl,hu⟩ := shift_sizes (show 10 ≤ N by linarith)
  have he : b ≤ shiftLevels N := by
    exact (Nat.lt_two_pow_self).le.trans
      ((Nat.le_log_of_pow_le (by norm_num : 1 < 2) hr).trans (Nat.le_add_right _ 6))
  have hi : 2^b*m = shiftLength N (shiftLevels N) := by
    unfold m shiftLength
    rw [mul_left_comm,←pow_add,Nat.add_sub_of_le he]
  have hh : shiftLength N (shiftLevels N) ≤ 2*shellTop N := by
    rw [shell_top_eval] at hu ⊢
    linarith only [hu,Nat.mul_le_mul_right N hn,Nat.zero_le N]
  have hj : 16*m ≤ 2^b*m := Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hb)
  exact ⟨hl.le.trans_eq hi.symm, by linarith only [hi,hh,hj],hi.le.trans hh⟩

theorem retained_landing {N b : ℕ} (hn : 2^25 ≤ N) (hb : 4 ≤ b) (hr : 2^(2^b) ≤ N)
    (hp : ∀ x y m : ℕ, N ≤ x → x+m=y → y ≤ 2^b*m → 2^(36*m/25) ≤ newSources x y)
    (hd : ¬ShellPrime N) :
    let k := shiftLevels N-b
    (99*(N:ℤ)-190)*shiftLength N k < 10*(shiftLoss N k:ℤ) := by
  intro k
  obtain ⟨hl,hu,_⟩ := retained_sizes hn hb hr
  have h := wide_landing hn hr hl hu (fun x y => hp x y (shiftLength N k))
  linarith only [h,retained_mean hn hd k,loss_cover N k]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
