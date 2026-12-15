import AnalyticShortTone
import AnalyticClippedAxis
import AnalyticRulerPhase
import ExponentialOwnerRank
import DescendingLabelSources
import LabelRankBalance
import ExactSpecies.SignedRSC_CarrierBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open ExactSpecies.SignedRSC_CarrierBridge

noncomputable def shortTone (D L U : ℕ) (Z : ℝ) : ℂ :=
  ∑ p ∈ Ioc L U, ((∑ a ∈ shortLabels p D, labelSpin a):ℂ) * wavePhase (-Z/p)

theorem short_tone_reindex (D L U : ℕ) (Z : ℝ) :
    shortTone D L U Z =
    ∑ d ∈ Icc 1 D, if Squarefree d then (labelSpin d:ℂ) *
      ∑ p ∈ powerStrikeInterval L U d, wavePhase (-Z/p) else 0 := by
  simp only [shortTone,shortLabels,powerStrikeInterval,sum_filter,sum_mul,
    mul_sum,ite_mul,mul_ite,mul_zero,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Squarefree d <;> simp [h]

theorem short_tone_saving {A U D R V L : ℕ} {Z : ℝ}
    (h : axisRoom A U D R V) (he : D=R^4) (ha : A ≤ L) (hu : L ≤ U)
    (hz : (A:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*A^2) :
    (R:ℝ)*‖shortTone D L U Z‖ ≤ ((Nat.log 2 A:ℝ)+1)*A := by
  have hh : R ≤ D := he.symm ▸ Nat.le_self_pow (by norm_num : 4 ≠ 0) R
  have hd : D ≤ A := (Nat.le_self_pow (by norm_num : 4 ≠ 0) D).trans h.2.2.2.2.1
  have ht := divisor_octaves (hd.trans_lt (Nat.lt_pow_succ_log_self (by norm_num : 1<2) A))
  have ht' : ∑ d ∈ Icc 1 D, 1/(d:ℝ) ≤ (Nat.log 2 A:ℝ)+1 := by
    have hq := Rat.cast_le (K:=ℝ) |>.mpr ht
    push_cast at hq
    exact hq
  rw [short_tone_reindex]
  refine le_trans (mul_le_mul (by exact_mod_cast hh : (R:ℝ) ≤ D) (norm_sum_le ..)
    (norm_nonneg _) (Nat.cast_nonneg _)) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun d h' => ?_
  split_ifs
  · rw [norm_mul,show ‖(labelSpin d:ℂ)‖ = 1 by simp [labelSpin,norm_pow],one_mul,
      mul_comm (1/(d:ℝ)),mul_one_div]
    exact short_strike_saving h he ha hu h' hz hz'
  rw [norm_zero,mul_zero]
  positivity

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
