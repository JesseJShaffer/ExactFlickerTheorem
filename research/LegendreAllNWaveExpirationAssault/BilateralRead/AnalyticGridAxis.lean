import AnalyticFirstStrike
import AnalyticFirstStrikeBound
import AnalyticSignedHead
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

noncomputable section
variable {z t : ℕ}

theorem length_on_axis (hb : 32 ≤ b) (hl : 30 ≤ Real.log b)
    {L U : ℕ} {w : ℝ} (hi : L ≤ U) (he : |(U:ℝ)-L-w| ≤ 1)
    (hw : (b:ℝ)^100 ≤ w) :
    |headGain b * (cleanClip b L U:ℝ) - w| ≤ w/1000 := by
  have h0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by linarith)
  generalize hu : (100:ℕ) = e at hw
  have hp := lt_of_lt_of_le (pow_pos h0 e) hw
  apply first_strike_uniform hb hl hi he hp
  have hn := Real.log_le_log (pow_pos h0 e) hw
  rw [Real.log_pow,←hu] at hn
  norm_num at hn
  exact hn

def gridAxisBalance (b t : ℕ) :=
  headGain b * (cleanClip b 0 t:ℝ) - 1001/1000 * t

theorem axis_balance_range (hb : 32 ≤ b) (hl : 30 ≤ Real.log b)
    (ht : b^100 ≤ t) :
    -(t:ℝ)/500 ≤ gridAxisBalance b t ∧ gridAxisBalance b t ≤ 0 := by
  have he := length_on_axis hb hl (L:=0) (U:=t) (w:=(t:ℝ))
    (Nat.zero_le t) (by simp) (by exact_mod_cast ht)
  rw [abs_le] at he
  unfold gridAxisBalance
  constructor <;> linarith

def gridAxisRead (b z t : ℕ) := headGain b *
    (∑ d ∈ Ioc z t with isZRough b d, 1/(d:ℝ)) -
    1001/1000 * ∑ d ∈ Ioc z t, 1/(d:ℝ)

theorem grid_axis_step (b : ℕ) (hz : z ≤ t) :
    gridAxisRead b z (t+1) = gridAxisRead b z t +
      (gridAxisBalance b (t+1) - gridAxisBalance b t)/(t+1:ℝ) := by
  simp only [gridAxisRead,gridAxisBalance,cleanClip,sum_filter,card_filter,sum_Ioc_succ_top hz,
    sum_Ioc_succ_top (Nat.zero_le t),Nat.cast_add, Nat.cast_one]
  split <;> simp only [Nat.cast_one,Nat.cast_zero] <;> ring

theorem axis_read_bound (hb : 32 ≤ b) (hl : 30 ≤ Real.log b)
    (hz : b^100 ≤ z) (ht : z ≤ t) :
    gridAxisRead b z t ≤ 1/500 + gridAxisBalance b t/(t+1:ℝ) := by
  induction t,ht using Nat.le_induction with
  | base =>
    have he := (axis_balance_range hb hl hz).1
    simp only [gridAxisRead,Ioc_self,filter_empty,sum_empty,mul_zero,sub_zero]
    rw [← neg_le_iff_add_nonneg',le_div_iff₀ (by positivity)]
    linarith
  | succ t ht ih =>
    have he := (axis_balance_range hb hl (hz.trans (Nat.le_succ_of_le ht))).2
    rw [grid_axis_step _ ht]
    push_cast
    refine le_trans (add_le_add_left ih _) ?_
    rw [sub_div,show 1/500 + gridAxisBalance b t/(t+1:ℝ) +
        (gridAxisBalance b (t+1)/(t+1:ℝ) - gridAxisBalance b t/(t+1:ℝ)) =
        1/500 + gridAxisBalance b (t+1)/(t+1:ℝ) by ring]
    apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he]

end

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
