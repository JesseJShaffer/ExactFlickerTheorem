import ColumnSupport
import ChargedColumns
import PrefixColumns
import AddressTent
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def labelSignal (K x H p : ℕ) :=
  (crest30 (max 5 (min K ((x+H)/p))) - 1) - (crest30 (max 5 (min K (x/p))) - 1)

def labelRead (N K p : ℕ) :=
  (exteriorWeight N p - 29) * ∑ s ∈ range (N/3), labelSignal K (N*N+s) (2*N-N/3) p

theorem transpose_visit {N K x H : ℕ} (hk : K ≤ N)
    (hl : N*N ≤ x) (hh : x+H ≤ N*N+2*N) :
    (∑ i ∈ range K, levelMark i * ∑ p ∈ markedColumn x H (i+1), (exteriorWeight N p - 29)) =
      ∑ p ∈ columnLabels N, (exteriorWeight N p - 29) * labelSignal K x H p := by
  symm
  trans ∑ p ∈ columnLabels N, ∑ i ∈ range K, if p ∈ markedColumn x H (i+1)
    then levelMark i * (exteriorWeight N p - 29) else 0
  · refine sum_congr rfl fun p hp => ?_
    have h : 0 < p := (Nat.zero_le N).trans_lt (label_lower hp)
    rw [labelSignal,marked_cut h,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [mul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hs := label_capture (Nat.succ_pos i) (le_trans (mem_range.mp hi) hk) hl hh
  rw [←sum_filter,mul_sum]
  congr 1
  ext p
  rw [mem_filter]
  exact and_iff_right_of_imp (fun hp => hs hp)

theorem transpose_cut {N K : ℕ} (hk : K ≤ N) :
    cutExcess N K = ∑ p ∈ columnLabels N, labelRead N K p := by
  have h := Nat.mul_div_le N 3
  have h' := Nat.sub_add_cancel (show N/3 ≤ 2*N by linarith)
  simp only [cutExcess,labelRead,mul_sum]
  rw [sum_comm,sum_comm (s := columnLabels N)]
  refine sum_congr rfl fun s hs => ?_
  have ht := mem_range.mp hs
  simpa only [mul_sum] using transpose_visit hk (Nat.le_add_right (N*N) s)
    (show N*N+s+(2*N-N/3) ≤ N*N+2*N by linarith)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
