import GridTurnCells
import BilateralDigits
import BilateralGrid
import AnalyticGridTurn
import AnalyticHeadGain
import AnalyticSignedHead
import AnalyticShortClip
import AnalyticTerminalBill
import ReciprocalTensorClip
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}


theorem grid_gain_zero : headGain 0 = 1 := by
  have h : pulseBank 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have ha := mem_Icc.mp (mem_filter.mp hp).1
    exact (by norm_num : ¬(2:ℕ) ≤ 0) (ha.1.trans ha.2)
  simp [headGain,h]

theorem grid_gain_floor (hb : 7 ≤ b) : 35 / 8 ≤ headGain b := by
  induction b,hb using Nat.le_induction with
  | base =>
    rw [gain_tick 6,gain_tick 5,gain_tick 4,gain_tick 3,gain_tick 2,gain_tick 1,
      gain_tick 0,grid_gain_zero]
    norm_num
  | succ b h ih =>
    apply ih.trans
    rw [gain_tick]
    apply le_mul_of_one_le_left (gain_pos _).le
    split
    · rw [one_le_div (by exact_mod_cast (show 0 < b by linarith))]
      exact_mod_cast Nat.le_succ b
    exact le_rfl

theorem grid_recip_interval (hb : 0 < b) (hn : b ≤ N) :
    ∑ d ∈ Ioc b N, 1/(d:ℝ) ≤ Real.log N - Real.log b := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Ioc_succ_top h]
    have hp : (0:ℝ) < N := by exact_mod_cast hb.trans_le h
    have hr := Real.log_le_sub_one_of_pos
      (show 0 < (N:ℝ)/(N+1) by positivity)
    rw [Real.log_div hp.ne' (by positivity),show (N:ℝ)/(N+1) = 1 - 1/(N+1)
      by field_simp; ring] at hr
    push_cast
    linarith

theorem grid_recip_cut (hn : 30 ≤ N) :
    2 * ∑ d ∈ Ioc (gridRoot N) N, 1/(d:ℝ) ≤ Real.log ((gridRoot N:ℝ)+1) + 2/9 := by
  let z := gridRoot N
  have hz : 9 ≤ z := by
    by_contra! h
    have hh := (icbrtNat_spec (N*N+2*N)).2.trans_le (Nat.pow_le_pow_left h 3)
    nlinarith
  have h9 : (9:ℝ) ≤ z := by exact_mod_cast hz
  have hp : 0 < (z:ℝ) := by linarith
  have hl := Real.log_lt_log (show 0 < (N:ℝ)^2 by positivity)
    (show (N:ℝ)^2 < ((z:ℝ)+1)^3 by
      exact_mod_cast (show N^2 < (z+1)^3 from
        (show N^2 ≤ N*N+2*N by nlinarith).trans_lt (icbrtNat_spec _).2))
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  have hr := Real.log_le_sub_one_of_pos (show 0 < ((z:ℝ)+1)/z by positivity)
  rw [Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at hr
  have hw := grid_recip_interval (by linarith : 0 < z) (grid_root_le N)
  change 2 * ∑ d ∈ Ioc z N, 1/(d:ℝ) ≤ Real.log ((z:ℝ)+1) + 2/9
  linarith [one_div_le_one_div_of_le (by norm_num) h9]

theorem grid_opening_ceiling (hn : 30 ≤ N) :
    (bilateralGrid N 0 N:ℝ) ≤ N*(headGain (gridRoot N) + 11/9) := by
  have he (s : Finset ℕ) : s.filter (isZRough 0) = s :=
    filter_true_of_mem (fun _ _ => above_bank_iff.mpr fun _ hp _ => hp.pos)
  simp only [bilateralGrid, he,Nat.cast_sum,Nat.card_Ioc]
  calc
    _ ≤ ∑ d ∈ Ioc (gridRoot N) N, (2*(N:ℝ)*(1/d)+1) := by
      refine sum_le_sum fun d hd => ?_
      have hp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
      have hq := (abs_le.mp (two_end_shear_error (N*N) (N*N+2*N) hp)).2
      have ht : (((N*N+2*N)/d:ℕ):ℝ) - ((N*N/d:ℕ):ℝ) -
          (((N*N+2*N:ℕ):ℝ)-((N*N:ℕ):ℝ))/d ≤ 1 - 1/(d:ℝ) := by
        simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
          (Rat.cast_le (K := ℝ)).mpr hq
      rw [Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _))]
      push_cast at ht
      simp only [div_eq_mul_inv] at ht ⊢
      linarith only [ht, inv_nonneg.mpr (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      have hh : ((N-gridRoot N:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
      have he := (log_rung_below (gridRoot N)).trans (gain_covers_harmonic _)
      linarith only [hh,mul_le_mul_of_nonneg_left (grid_recip_cut hn) (Nat.cast_nonneg N),
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)]

theorem grid_opening_reserve (hn : 30 ≤ N) :
    7 * (N:ℝ) * headGain (gridRoot N) < 10 * gridMargin N N 0 := by
  have hh : 7 ≤ gridRoot N := by
    by_contra! h
    have ht := (icbrtNat_spec (N*N+2*N)).2.trans_le (Nat.pow_le_pow_left h 3)
    nlinarith
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by linarith)
  rw [gridMargin,grid_gain_zero,head_rows_zero,one_mul,one_mul,shellSet,Nat.card_Ioc,
    Nat.add_sub_cancel_left]
  push_cast
  linarith only [grid_opening_ceiling hn,
    mul_le_mul_of_nonneg_left (grid_gain_floor hh) hp.le,hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
