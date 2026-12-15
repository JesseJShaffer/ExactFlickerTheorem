import AnalyticTowerTangent
import AnalyticGridAxis
import AnalyticGridReserve
import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticGridTurn
import BilateralGrid
import BilateralDigits
import GridTurnCells
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}


theorem grid_tower_depth (hb : 32 ≤ b) (hl : 30 ≤ Real.log b)
    (hz : b^100 ≤ gridRoot N) : 32 ≤ gridRoot N ∧ 2000 ≤ Real.log (gridRoot N) := by
  have h0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by linarith)
  have hpow (e : ℕ) (hw : b^e ≤ gridRoot N) :
      (e:ℝ)*Real.log b ≤ Real.log (gridRoot N) := by
    rw [←Real.log_pow]
    exact Real.log_le_log (pow_pos h0 _) (by exact_mod_cast hw)
  have hh := hpow 100 hz
  norm_num at hh
  have hr := hb.trans ((Nat.le_self_pow (by norm_num : 100 ≠ (0:ℕ)) b).trans hz)
  exact ⟨hr,by linarith⟩

theorem half_recip_cut (hn : 30 ≤ N) (hc : gridRoot N ≤ c) (hh : 2*c ≤ N) :
    2 * (∑ d ∈ Ioc (gridRoot N) c, 1/(d:ℝ)) + 7/9 ≤ Real.log ((gridRoot N:ℝ)+1) := by
  have hcn : c ≤ N := by linarith
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by linarith)
  have h : (1:ℝ)/2 ≤ ∑ d ∈ Ioc c N, 1/(d:ℝ) := calc
    _ ≤ ∑ _d ∈ Ioc c N, 1/(N:ℝ) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hcn,←mul_div_assoc,
          le_div_iff₀ hp]
      linarith only [show 2*(c:ℝ) ≤ N by exact_mod_cast hh]
    _ ≤ _ := sum_le_sum fun d hd => one_div_le_one_div_of_le
      (by exact_mod_cast Nat.zero_lt_of_lt (mem_Ioc.mp hd).1)
      (by exact_mod_cast (mem_Ioc.mp hd).2)
  have he := grid_recip_cut hn
  rw [←sum_Ioc_consecutive _ hc hcn] at he
  linarith

theorem axis_recip_cut (hn : 30 ≤ N) (hc : gridRoot N ≤ c) (hh : 2*c ≤ N)
    (hb : 32 ≤ b) (hl : 30 ≤ Real.log b) (hz : b^100 ≤ gridRoot N) :
    2 * (headGain b * ∑ d ∈ Ioc (gridRoot N) c with isZRough b d, 1/(d:ℝ)) ≤
      63/100 * headGain (gridRoot N) := by
  have ha := axis_read_bound hb hl hz hc
  have ht := (axis_balance_range hb hl (hz.trans hc)).2
  have h := div_nonpos_of_nonpos_of_nonneg ht (by positivity : 0 ≤ (c:ℝ)+1)
  unfold gridAxisRead at ha
  obtain ⟨hr,hL⟩ := grid_tower_depth hb hl hz
  have h2 : 2 ≤ gridRoot N := le_trans (by norm_num) hr
  have he := tower_gain_floor h2 hL
  have h0 : 0 < (gridRoot N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h2)
  have hv := Real.log_le_sub_one_of_pos
    (show 0 < ((gridRoot N:ℝ)+1)/gridRoot N by positivity)
  rw [Real.log_div (by positivity) h0.ne',add_div,div_self h0.ne'] at hv
  have hq := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ gridRoot N by exact_mod_cast h2)
  linarith only [ha,h,half_recip_cut hn hc hh,he,hL,hv,hq]

theorem cell_width_limit (hb : 32 ≤ b) (hl : 30 ≤ Real.log b)
    (hd : 0 < d) (hw : b^100*d ≤ N) :
    headGain b * cleanClip b (N*N/d) ((N*N+2*N)/d) ≤
      (1001/1000)*(N:ℝ)*(2*(1/d)) := by
  have he := inherited_width hd (L := N*N) (U := N*N+2*N) (w := 2*(N:ℝ))
    (by push_cast; ring_nf; norm_num)
  have ht : (b:ℝ)^100 ≤ 2*(N:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hw.trans (show N ≤ 2*N by linarith)
  have ha := length_on_axis hb hl (Nat.div_le_div_right (Nat.le_add_right (N*N) (2*N))) he ht
  have h := (abs_le.mp ha).2
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem grid_inner_ceiling (hn : 30 ≤ N) (hc : gridRoot N ≤ c) (hh : 2*c ≤ N)
    (hb : 32 ≤ b) (hl : 30 ≤ Real.log b) (hz : b^100 ≤ gridRoot N) (hw : b^100*c ≤ N) :
    headGain b * (headGain b * bilateralGrid N b c) ≤
      1001/1000 * N * (63/100 * headGain (gridRoot N)) := by
  let S := (Ioc (gridRoot N) c).filter (isZRough b)
  have hu : headGain b * bilateralGrid N b c ≤ 1001/1000 * (N:ℝ) *
      (2 * ∑ d ∈ S, 1/(d:ℝ)) := by
    rw [bilateralGrid,Nat.cast_sum,mul_sum,mul_sum,mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd',hd''⟩ := mem_Ioc.mp (mem_filter.mp hd).1
    exact cell_width_limit hb hl (Nat.zero_lt_of_lt hd')
      ((Nat.mul_le_mul_left _ hd'').trans hw)
  refine (mul_le_mul_of_nonneg_left hu (gain_pos b).le).trans ?_
  rw [mul_left_comm (headGain b),mul_left_comm (headGain b)]
  exact mul_le_mul_of_nonneg_left (axis_recip_cut hn hc hh hb hl hz) (by positivity)

theorem grid_inner_floor (hn : 30 ≤ N) (hc : gridRoot N ≤ c) (hh : 2*c ≤ N)
    (hb : 32 ≤ b) (hl : 30 ≤ Real.log b) (hz : b^100 ≤ gridRoot N) (hw : b^100*c ≤ N) :
    1367 * (N:ℝ) * headGain (gridRoot N) < 1000 * gridMargin N c b := by
  have hu := grid_inner_ceiling hn hc hh hb hl hz hw
  have hr := length_on_axis hb hl (Nat.le_add_right (N*N) (2*N)) (w:=2*(N:ℝ))
    (by push_cast; ring_nf; norm_num)
    (by exact_mod_cast hz.trans ((grid_root_le N).trans (by linarith : N ≤ 2*N)))
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 (gain_pos (gridRoot N)).le
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by linarith)
  rw [gridMargin,headRows,shellSet]
  unfold cleanClip at hm
  linarith only [hu,hm,mul_pos hp (gain_pos (gridRoot N))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
