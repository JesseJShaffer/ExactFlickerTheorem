import OwnerDividendColumns
import LayeredBank
import RulerPulsePromotion
import AnalyticSurvivingOwners
import ShiftedCrestBudget
import ExactCarryArea
import StablePrimeRanks
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


noncomputable def columnDividend (N z d : ℕ) :=
  (rimArea N d:ℝ) / (columnOwners N z d).card

noncomputable def rowDividend (N z : ℕ) (v : ℕ × ℕ) :=
  ∑ d ∈ properFaces N z v, columnDividend N z d

noncomputable def unassignedGrid (N z : ℕ) :=
  ∑ d ∈ properColumns N z, if (columnOwners N z d).card = 0 then (rimArea N d:ℝ) else 0

theorem dividend_nonneg (N z d : ℕ) : 0 ≤ columnDividend N z d := by
  unfold columnDividend rimArea
  exact div_nonneg (by rw [Int.cast_natCast];exact Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem grid_proper_columns (N z : ℕ) :
    earlierGrid N z = ∑ d ∈ properColumns N z, (rimArea N d:ℝ) := by
  rw [earlierGrid,properColumns,sum_filter]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have he := mem_erase.mp hi
    exact mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.pos_of_ne_zero he.1),mem_range.mp he.2⟩
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro d hd
    obtain ⟨ht,hu⟩ := mem_Icc.mp hd
    have hh : d-1+1=d := Nat.sub_add_cancel (by linarith)
    exact ⟨d-1,mem_erase.mpr ⟨by linarith,mem_range.mpr (by linarith)⟩,hh⟩
  intro i _
  rw [waveGate,prefix_pulse_eq (Nat.succ_pos _) (le_refl 1)]
  simp [ite_mul]

/-- The entire reference is split once. A zero-occupancy column keeps
its own full credit. -/
theorem common_grid_payment (N z : ℕ) :
    (∑ v ∈ pureOwners N z, rowDividend N z v) + unassignedGrid N z = earlierGrid N z := by
  simp only [rowDividend,properFaces,sum_filter]
  rw [sum_comm,unassignedGrid,←sum_add_distrib,grid_proper_columns]
  apply sum_congr rfl
  intro d _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change (columnOwners N z d).card*columnDividend N z d + _ = _
  unfold columnDividend
  split_ifs with h
  · rw [h,Nat.cast_zero,zero_mul,zero_add]
  rw [add_zero,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
