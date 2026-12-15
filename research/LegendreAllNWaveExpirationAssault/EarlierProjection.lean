import EarlierLabelCells
import ColumnTranspose
import ColumnSupport
import ChargedColumns
import AddressTent
import OrderedPayments
import PowerChange
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource

def earlierMark (j : ℕ) := levelMark (j-1)

theorem held_charge {N p : ℕ} (hp : 0 < p) :
    labelRead N N p =
    ∑ i ∈ range N, (heldTime N p i:ℤ)*((exteriorWeight N p-29)*levelMark i) := by
  simp only [labelRead,labelSignal,marked_cut hp]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,heldTime]
  ring

theorem active_cell {N p i : ℕ} (hh : heldTime N p i ≠ 0) :
    p ∈ markedColumn (N*N) (2*N) (i+1) := by
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
  obtain ⟨ht,hp⟩ := mem_filter.mp hs
  have hh := mem_range.mp ht
  have hm := Nat.sub_add_cancel (show N/3 ≤ 2*N by linarith [Nat.mul_div_le N 3])
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  exact mem_Ioc.mpr ⟨(Nat.div_le_div_right (Nat.le_add_right _ _)).trans_lt hl,
    hu.trans (Nat.div_le_div_right (by linarith))⟩

theorem same_toll {N p i : ℕ} (hp : p ∈ columnLabels N)
    (hi : p ∈ markedColumn (N*N) (2*N) (i+1)) (hg : 5 ≤ i) :
    earlierToll N p = exteriorWeight N p-29 := by
  have hb := (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mp (mem_Ioc.mp hi).2
  have ht : p ≤ (N*N+2*N)/6 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mpr
    ((Nat.mul_le_mul_left p (by linarith : 6 ≤ i+1)).trans hb)
  have hu : p ≤ (N*N+2*N)/2 := ht.trans (Nat.div_le_div_left (by norm_num) (by norm_num))
  simp only [earlierToll,exteriorWeight,oldExterior,mem_filter,
    mem_derivedGeneratorFinset_iff_prime,shell_top_eval,hu,ht,label_lower hp,true_and,and_true]

theorem earlier_projection {N p : ℕ} (hp : p ∈ columnLabels N) :
    labelRead N N p = earlierRead N earlierMark p := by
  rw [held_charge ((Nat.zero_le N).trans_lt (label_lower hp)),earlierRead,earlierCells,
    sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [earlierMark,Nat.add_sub_cancel]
  by_cases ht : heldTime N p i = 0
  · simp [ht]
  have h := active_cell ht
  by_cases hi : 5 ≤ i
  · rw [ite_eq_left ⟨by linarith,h⟩,same_toll hp h hi]
    ring
  simp [levelMark,hi]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
