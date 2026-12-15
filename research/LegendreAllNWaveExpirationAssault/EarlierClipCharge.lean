import OwnerPairs
import PowerTailPayment
import EarlierProjection
import RulerTransfer
import EarlierLabelCells
import AddressTent
import ChargedColumns
import ColumnTranspose
import ColumnSupport
import CofactorPrefix
import PrefixColumns
import EarlierRankSigns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def clipMark (J j : ℕ) := if j ≤ J then earlierMark j else 0

theorem held_charge_cut {N J p : ℕ} (hp : 0 < p) :
    labelRead N J p =
    ∑ i ∈ range J, (heldTime N p i:ℤ)*((exteriorWeight N p-29)*levelMark i) := by
  simp only [labelRead,labelSignal,marked_cut hp]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,heldTime]
  ring

theorem clipped_earlier {N J : ℕ} (hl : J ≤ N) :
    cutExcess N J = earlierBill N (clipMark J) := by
  rw [transpose_cut hl,earlierBill]
  refine sum_congr rfl fun p hp => ?_
  rw [held_charge_cut ((Nat.zero_le N).trans_lt (label_lower hp)),earlierRead,earlierCells,
    sum_filter,mul_sum]
  have he : (range N).filter (fun i => i+1 ≤ J) = range J := by
    ext i
    simp only [mem_filter,mem_range,Nat.succ_le_iff]
    exact and_iff_right_of_imp fun h => h.trans_le hl
  rw [←he,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [clipMark,earlierMark,Nat.add_sub_cancel]
  by_cases ht : heldTime N p i = 0
  · simp [ht]
  have h := active_cell ht
  by_cases hi : 5 ≤ i
  · rw [ite_eq_left (show 0 < i ∧ p ∈ markedColumn (N*N) (2*N) (i+1) from ⟨by linarith,h⟩),
      same_toll hp h hi]
    split <;> ring
  simp [levelMark,hi]

def pricedFront (N J z r : ℕ) :=
  (∑ v ∈ ownerPairs N \ latePowers N z r, paidPair N (clipMark J) v) -
    pairGrid N (clipMark J)

theorem clipped_reserve {N J z r : ℕ} (hn : 2 ≤ N) (hl : J ≤ N) (hz : 0 < z) :
    ((r*z^r:ℕ):ℤ)*|cutExcess N J-pricedFront N J z r| ≤
      120*((Nat.log 2 N:ℤ)+1)*N*↑(N/3) := by
  have hw (j : ℕ) (hj : 2 ≤ j) : |clipMark J j| ≤ ((1:ℕ):ℤ) := by
    rw [clipMark,earlier_mark_form hj]
    split_ifs <;> norm_num
  have hh := power_tail_abs (r := r) hn hw hz
  rw [Nat.cast_one,mul_one] at hh
  have hs : latePowers N z r ⊆ ownerPairs N := filter_subset _ _
  rw [clipped_earlier hl,owner_split,pricedFront,sub_sub_sub_cancel_right,paidOwners,
    ←sum_sdiff hs,add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Int.natCast_nonneg _)).trans hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
