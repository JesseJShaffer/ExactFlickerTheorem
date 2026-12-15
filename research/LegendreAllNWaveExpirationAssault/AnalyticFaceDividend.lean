import AnalyticColumnLift
import AnalyticOwnerDividend
import AnalyticPurePressure
import AnalyticReferenceHead
import RankRulerSchedule
import ShiftedCrestBudget
import ExactCarryArea
import OwnerDividendColumns
import StablePrimeRanks
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem conservative_rim_area {N d : ℕ} (hn : 30 ≤ N)
    (hd : 1 ≤ d) (hs : d ≤ N.sqrt) : 5*(N:ℝ)^2 ≤ 12*d*(rimArea N d:ℝ) := by
  have he : 4*|(d:ℝ)*(rimArea N d:ℝ) - (heldVolume N:ℝ)| ≤ (d:ℝ)*d := by
    unfold heldVolume rimArea
    rw [Nat.cast_mul,Int.cast_natCast]
    exact_mod_cast phase_area_residual hd (2*N-N/3) (N*N) (N/3)
  have hx : (d:ℝ)*d ≤ N := by exact_mod_cast Nat.le_sqrt.mp hs
  have hu : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  have ht : (3:ℝ)*N ≤ (N:ℝ)*N := by
    exact_mod_cast Nat.mul_le_mul_right N (show 3 ≤ N by linarith only [hn])
  linarith only [he,hx,hu,ht,neg_le_abs ((d:ℝ)*rimArea N d - heldVolume N)]

theorem short_dividend {N d : ℕ} {v : ℕ × ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hv : v ∈ pureOwners N (rankRuler N)) (hp : d ∈ properFaces N (rankRuler N) v)
    (hs : d ≤ N.sqrt) :
    (bankExponent N:ℝ)*N ≤ 12*columnDividend N (rankRuler N) d := by
  obtain ⟨ht,hj⟩ := mem_filter.mp hp
  obtain ⟨hd,hc⟩ := mem_filter.mp ht
  have h1 := le_trans (by norm_num : 1 ≤ 2) (mem_Icc.mp hd).1
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  let m := (columnOwners N (rankRuler N) d).card
  have hm : 0 < m := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hj⟩⟩
  have h2 : (bankExponent N:ℝ)*d*m ≤ 5*N := by
    exact_mod_cast (Nat.mul_le_mul_left _ (proper_column_limit (rank_ruler_under hl).2 d)).trans
      (short_stack_cap hl h1 hs hc)
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) N)
  have h4 := conservative_rim_area hn h1 hs
  have h5 : (0:ℝ) < d := by exact_mod_cast h1
  have h6 : (0:ℝ) < m := by exact_mod_cast hm
  rw [columnDividend,←mul_div_assoc,le_div_iff₀ h6]
  apply le_of_mul_le_mul_left _ h5
  linarith only [h3,h4]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
