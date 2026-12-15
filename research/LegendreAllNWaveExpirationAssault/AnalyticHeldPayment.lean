import AnalyticRemoteGrid
import RemoteColumns
import HeldColumnRows
import ShiftedCrestBudget
import ExactCarryArea
import EarlierLabelCells
import OwnerDividendColumns
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def shiftRate (N z D d : ℕ) :=
  (rimArea N d:ℝ) / heldDemand N z D d

noncomputable def shiftReturn (N z D : ℕ) (v : ℕ × ℕ) :=
  ∑ d ∈ properFaces N z v, shiftRate N z D d

noncomputable def dormantGrid (N z D : ℕ) :=
  ∑ d ∈ remoteColumns N z (rimCut N D),
    if heldDemand N z D d = 0 then (rimArea N d:ℝ) else 0

theorem shift_rate_nonneg (N z D d : ℕ) : 0 ≤ shiftRate N z D d := by
  unfold shiftRate rimArea
  rw [Int.cast_natCast]
  positivity

theorem dormant_grid_nonneg (N z D : ℕ) : 0 ≤ dormantGrid N z D := by
  refine sum_nonneg fun d _ => ?_
  split_ifs
  · unfold rimArea
    rw [Int.cast_natCast]
    positivity
  exact le_rfl

/-- A column splits in proportion to the actual hold of each physical
owner. A zero hold receives zero, including on the final shell address. -/
theorem held_payment_exact {N z D : ℕ} (hd : 1 ≤ D) :
    (∑ v ∈ remoteOwners N z D, (heldTime N v.1 v.2:ℝ)*shiftReturn N z D v) +
      dormantGrid N z D = remoteGrid N z (rimCut N D) := by
  have h (v) (hv : v ∈ remoteOwners N z D) :
      (heldTime N v.1 v.2:ℝ)*shiftReturn N z D v =
      ∑ d ∈ remoteColumns N z (rimCut N D),
        if d ∣ v.2+1 then (heldTime N v.1 v.2:ℝ)*shiftRate N z D d else 0 := by
    rw [shiftReturn,remote_faces_identical hd hv,mul_sum,sum_filter]
  rw [sum_congr rfl h,sum_comm,dormantGrid,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [←sum_filter,←sum_mul,←Nat.cast_sum]
  change (heldDemand N z D d:ℝ)*shiftRate N z D d+_ = _
  rw [shiftRate]
  split_ifs with hh
  · rw [hh,Nat.cast_zero,zero_mul,zero_add]
  rw [add_zero,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hh)]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
