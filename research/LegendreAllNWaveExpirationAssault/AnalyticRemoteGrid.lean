import RemoteColumns
import OwnerDividendColumns
import AnalyticOwnerDividend
import AnalyticTailGrid
import AnalyticSurvivingOwners
import ShiftedCrestBudget
import ExactCarryArea
import RulerPulsePromotion
import LayeredBank
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def remoteGrid (N z J : ℕ) :=
  ∑ d ∈ remoteColumns N z J, (rimArea N d:ℝ)

theorem remote_grid_exact {N z J : ℕ} (hj : 1 ≤ J) :
    remoteGrid N z J + tailGrid N J (waveGate z 1) = earlierGrid N z := by
  rw [grid_proper_columns,←sum_filter_add_sum_filter_not (properColumns N z)
    (fun d => d ≤ J) (fun d => (rimArea N d:ℝ))]
  apply congrArg (_+·)
  simp only [not_le,remote_columns_partition hj]
  rw [sum_filter]
  simp only [tailGrid,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · exact fun i hi => mem_Ioc.mpr ⟨Nat.succ_le_succ (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩
  · exact fun _ _ _ _ he => Nat.add_right_cancel he
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    have h3 := Nat.sub_add_cancel (show 1 ≤ d by linarith)
    exact ⟨d-1,mem_Ico.mpr ⟨by linarith,by linarith⟩,h3⟩
  intro i _
  simp [waveGate,prefix_pulse_eq (Nat.succ_pos i) (le_refl 1),ite_mul]

theorem remote_grid_dividend {N D z : ℕ} (hd : 1 ≤ D) :
    (∑ v ∈ remoteOwners N z D, rowDividend N z v) ≤ remoteGrid N z (rimCut N D) := by
  have h (v) (hv : v ∈ remoteOwners N z D) : rowDividend N z v =
      ∑ d ∈ remoteColumns N z (rimCut N D),
        if d ∣ v.2+1 then columnDividend N z d else 0 := by
    rw [rowDividend,remote_faces_identical hd hv,sum_filter]
  rw [sum_congr rfl h,sum_comm]
  apply sum_le_sum
  intro d _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((remoteOwners N z D).filter (fun v => d ∣ v.2+1)).card ≤
      (columnOwners N z d).card := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
  apply le_trans (mul_le_mul_of_nonneg_right (show
    (((remoteOwners N z D).filter (fun v => d ∣ v.2+1)).card:ℝ) ≤
    (columnOwners N z d).card by exact_mod_cast hc) (dividend_nonneg N z d))
  rw [columnDividend]
  by_cases h0 : (columnOwners N z d).card = 0
  · rw [h0,Nat.cast_zero,zero_mul,rimArea,Int.cast_natCast]
    exact Nat.cast_nonneg _
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)).le
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
