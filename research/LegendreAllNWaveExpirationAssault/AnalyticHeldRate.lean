import AnalyticHeldCap
import AnalyticHeldPayment
import AnalyticPurePressure
import AnalyticReferenceHead
import HeldColumnRows
import RemoteColumns
import OwnerDividendColumns
import RankRulerSchedule
import ShiftedCrestBudget
import ExactCarryArea
import EarlierLabelCells
import PureOwnerFold
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem held_area_baseline {N d : ℕ} (hn : 30 ≤ N)
    (hd : 1 ≤ d) (hs : d ≤ N.sqrt) :
    5*(heldVolume N:ℝ) ≤ 6*d*(rimArea N d:ℝ) := by
  have he : 4*|(d:ℝ)*(rimArea N d:ℝ) - heldVolume N| ≤ (d:ℝ)*d := by
    unfold heldVolume rimArea
    rw [Nat.cast_mul,Int.cast_natCast]
    exact_mod_cast phase_area_residual hd (2*N-N/3) (N*N) (N/3)
  have hx : (d:ℝ)*d ≤ N := by exact_mod_cast Nat.le_sqrt.mp hs
  have hu : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  have ht : (3:ℝ)*N ≤ (N:ℝ)*N := by
    exact_mod_cast Nat.mul_le_mul_right N (show 3 ≤ N by linarith only [hn])
  linarith only [he,hx,hu,ht,neg_le_abs ((d:ℝ)*(rimArea N d:ℝ) - heldVolume N)]

theorem short_shift_rate {N D d : ℕ} {v : ℕ × ℕ}
    (hl : 568000 ≤ Nat.log 2 N) (hv : v ∈ remoteOwners N (rankRuler N) D)
    (hh : 0 < heldTime N v.1 v.2) (h : d ∈ properFaces N (rankRuler N) v)
    (hs : d ≤ N.sqrt) :
    2*(bankExponent N:ℝ) ≤ 5*shiftRate N (rankRuler N) D d := by
  obtain ⟨h1,hj⟩ := mem_filter.mp h
  obtain ⟨hi,hc⟩ := mem_filter.mp h1
  have hd := le_trans (by norm_num : 1 ≤ 2) (mem_Icc.mp hi).1
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hp : (0:ℝ)<heldDemand N (rankRuler N) D d := by
    exact_mod_cast hh.trans_le (held_demand_active hv hj)
  have ht : 20*(bankExponent N:ℝ)*d*heldDemand N (rankRuler N) D d ≤ 41*heldVolume N :=
    by exact_mod_cast stacked_demand_bound hl hd hs hc D
  rw [shiftRate,←mul_div_assoc,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by exact_mod_cast hd)
  linarith only [ht,held_area_baseline hn hd hs,Nat.cast_nonneg (α:=ℝ) (heldVolume N)]

theorem whole_shift_rate {N D : ℕ} {v : ℕ × ℕ}
    (hl : 568000 ≤ Nat.log 2 N) (hv : v ∈ remoteOwners N (rankRuler N) D)
    (hh : 0 < heldTime N v.1 v.2) :
    ((shortFaces v).erase 1).card*(2*(bankExponent N:ℝ)) ≤
      5*shiftReturn N (rankRuler N) D v := by
  have hx := (mem_filter.mp hv).1
  rw [shiftReturn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (short_faces_proper hx)
      (fun d _ _ => shift_rate_nonneg _ _ _ d)) (by norm_num : (0:ℝ) ≤ 5))
  rw [←nsmul_eq_mul,←sum_const,mul_sum]
  exact sum_le_sum fun d hd => short_shift_rate hl hv hh (short_faces_proper hx hd)
    (short_face_limit hx (mem_erase.mp hd).2)
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
