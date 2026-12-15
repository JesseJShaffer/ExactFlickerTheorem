import StablePrimeRanks
import HeldOwnerTranspose
import AnalyticOwnerFunctional
import AnalyticCenteredRead
import LayeredBank
import RulerPulsePromotion
import OwnerPairs
import EarlierLabelCells
import ChargedColumns
import ShiftedCrestBudget
import ExactCarryArea
import AnalyticReferenceHead
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open FirstWave

noncomputable def logHold (N : ℕ) (v : ℕ × ℕ) :=
  (heldTime N v.1 v.2:ℝ)*Real.log v.1

theorem missed_owner_read {N : ℕ} (hm : ¬ShellPrime N) (z : ℕ) :
    ownerFunctional N (2*N-N/3) (N/3) (waveGate z 1) =
      ∑ v ∈ openOwners N z, logHold N v := by
  simp only [ownerFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  conv_rhs => rw [openOwners,owners_from_high_bank,filter_filter,sum_filter,sum_product]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hh,hp⟩ := mem_filter.mp hp
  rw [held_sum_transpose (mem_Ioc.mp hh).1,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [logHold,waveGate,prefix_pulse_eq (Nat.succ_pos i) (le_refl 1),
    one_dvd,and_true]
  by_cases he : heldTime N p i = 0
  · simp [he]
  simp only [held_proper_of_miss hm hp he,true_and]
  split_ifs <;> simp

noncomputable def earlierGrid (N z : ℕ) :=
  ∑ i ∈ (range N).erase 0, ((waveGate z 1 (i+1)*rimArea N (i+1):ℤ):ℝ)

theorem unit_area (N : ℕ) : rimArea N 1 = (heldVolume N:ℤ) := by
  rw [rimArea,←marked_area (Nat.succ_pos 0)]
  simp [heldVolume,markedColumn]

theorem grid_with_unit {N : ℕ} (hn : 1 ≤ N) (z : ℕ) :
    gridFunctional N (waveGate z 1) = earlierGrid N z + heldVolume N := by
  simp only [gridFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum]
  rw [←sum_erase_add _ _ (mem_range.mpr hn),earlierGrid]
  have h : waveGate z 1 1 = 1 := by rw [waveGate,prefix_pulse_eq (le_refl 1) (le_refl 1)];simp
  simp only [zero_add,h,one_mul,unit_area,Int.cast_natCast]

theorem missed_stack_exact {N : ℕ} (hn : 1 ≤ N) (hm : ¬ShellPrime N) (z : ℕ) :
    centeredRead N (waveGate z 1) =
      (∑ v ∈ openOwners N z, logHold N v) - (earlierGrid N z + heldVolume N) := by
  rw [centeredRead,AddMonoidHom.sub_apply,missed_owner_read hm,grid_with_unit hn]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
