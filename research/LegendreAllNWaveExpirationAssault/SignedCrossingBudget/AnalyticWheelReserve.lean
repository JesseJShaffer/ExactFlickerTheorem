import AnalyticSixWheel
import AnalyticSignedHead
import AnalyticGridTurn
import AnalyticGridReserve
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {z N d : ℕ}

theorem six_gain_log (hz : 7 ≤ z) :
    Real.log ((z:ℝ)+1) + 13/9 ≤ headGain z := by
  by_cases h : 11 ≤ z
  · let k := (z-5)/6
    have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mpr
      (by rw [Nat.le_sub_iff_add_le (by linarith)]; linarith)
    have he : z-5+5 = z := Nat.sub_add_cancel (by linarith)
    have hl : 6*k+5 ≤ z := by unfold k; linarith [Nat.mul_div_le (z-5) 6]
    have hu : z+1 ≤ 6*k+11 := by
      unfold k
      linarith [Nat.mod_add_div (z-5) 6,Nat.mod_lt (z-5) (by norm_num : 0 < 6)]
    have hi : sixPrefix (6*k+5) ⊆ sixPrefix z :=
      filter_subset_filter _ (Icc_subset_Icc le_rfl hl)
    have hm := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1/(d:ℝ)) hi
      (fun _ _ _ => by positivity)
    have hd := Real.log_le_log (by positivity : 0 < (z:ℝ)+1)
      (show (z:ℝ)+1 ≤ 6*k+11 by exact_mod_cast hu)
    linarith only [hd,hm,six_prefix_log hk,six_wheel_gain (show 3 ≤ z by linarith)]
  have hd := Real.log_le_log (by positivity : 0 < (z:ℝ)+1)
    (show (z:ℝ)+1 ≤ 17 by exact_mod_cast (show z+1 ≤ 17 by linarith))
  linarith only [hd,grid_gain_floor hz,log_seventeen_limit]

theorem shell_column_length (hd : 0 < d) (N : ℕ) :
    ((#(Ioc (N*N/d) ((N*N+2*N)/d)):ℕ):ℝ) ≤ 2*N*(1/(d:ℝ))+1 := by
  rw [Nat.card_Ioc,Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _))]
  have ha := Nat.div_mul_le_self (N*N+2*N) d
  have hb := Nat.lt_mul_div_succ (N*N) hd
  have h : (↑((N*N+2*N)/d:ℕ):ℝ)*d ≤ ↑(N*N/d:ℕ)*(d:ℝ)+2*N+d := by
    exact_mod_cast (show (N*N+2*N)/d*d ≤ N*N/d*d+2*N+d by nlinarith)
  rw [← mul_div_assoc,mul_one,div_add_one (by positivity : (d:ℝ) ≠ 0)]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem wheel_grid_ceiling (hn : 30 ≤ N) :
    (bilateralGrid N 0 N:ℝ) + gridRoot N ≤ N * (headGain (gridRoot N) - 2/9) := by
  have hz : 7 ≤ gridRoot N := le_icbrtNat_of_cube_le (by nlinarith)
  have h : (bilateralGrid N 0 N:ℝ) ≤
      ∑ d ∈ Ioc (gridRoot N) N, (2*(N:ℝ)*(1/d)+1) := by
    rw [bilateralGrid,Nat.cast_sum]
    apply le_trans (b:=∑ d ∈ Ioc (gridRoot N) N,
        ((#(Ioc (N*N/d) ((N*N+2*N)/d)):ℕ):ℝ))
    · apply le_trans (b:=∑ d ∈ Ioc (gridRoot N) N with isZRough 0 d,
          ((#(Ioc (N*N/d) ((N*N+2*N)/d)):ℕ):ℝ))
      · exact sum_le_sum fun _ _ => by exact_mod_cast card_filter_le ..
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    exact sum_le_sum fun d hd => shell_column_length (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1) N
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,
    Nat.cast_sub (grid_root_le N)] at h
  have hh : 2*(∑ d ∈ Ioc (gridRoot N) N, 1/(d:ℝ))+1 ≤ headGain (gridRoot N)-2/9 := by
    linarith only [grid_recip_cut hn,six_gain_log hz]
  linarith only [h,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]

theorem wheel_opening_floor (hn : 30 ≤ N) :
    (N:ℝ)*(headGain (gridRoot N)+2/9) + gridRoot N ≤ gridMargin N N 0 := by
  rw [gridMargin,grid_gain_zero,head_rows_zero,one_mul,one_mul,shellSet,Nat.card_Ioc,
    Nat.add_sub_cancel_left]
  push_cast
  linarith only [wheel_grid_ceiling hn]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
