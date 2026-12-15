import AnalyticShortSpectrum
import AnalyticClippedAxis
import AnalyticRulerPhase
import DescendingLabelSources
import OwnerCrossingLabel
import LabelRankBalance
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem prime_tone_bound {A U D R V L : ℕ} {Z : ℝ}
    (h : axisRoom A U D R V) (he : D=R^4) (ha : A ≤ L) (hu : L ≤ U)
    (hz : (A:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*A^2) :
    (R:ℝ)*‖∑ p ∈ (Ioc L U).filter Nat.Prime, wavePhase (-Z/p)‖ ≤
      9*V*((Nat.log 2 A:ℝ)+2)*A := by
  have hf := clipped_axis_phase h ha (le_refl U) hz hz'
  have hi : (Ioc A U).filter (fun p => p ∈ Ioc L U) = Ioc L U :=
    filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (Ioc_subset_Ioc ha le_rfl))
  simp only [axisRead,mul_ite,mul_zero] at hf
  rw [←sum_filter,hi] at hf
  have hd : 1 ≤ D := he.symm ▸ Nat.one_le_pow 4 R h.1
  have hd' := (Nat.pow_le_pow_right hd (by norm_num : 2 ≤ 4)).trans h.2.2.2.2.1
  have ho : (∑ p ∈ (Ioc L U).filter Nat.Prime, wavePhase (-Z/p)) =
      shortTone D L U Z + ∑ p ∈ Ioc L U, (↑(∑ a ∈ crossingLabels p D, labelSpin a):ℂ)
        * wavePhase (-Z/p) := by
    rw [shortTone,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hq := short_crossing_balance hd (hd'.trans_lt (ha.trans_lt (mem_Ioc.mp hp).1))
    rw [←add_mul,←Int.cast_sum,←Int.cast_add,hq]
    split <;> simp
  rw [ho]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (Nat.cast_nonneg _))
  rw [mul_add]
  refine (add_le_add (short_tone_saving h he ha hu hz hz') hf).trans ?_
  have hv : (1:ℝ) ≤ V := by exact_mod_cast h.2.1
  have hh := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (show (0:ℝ) ≤ Nat.log 2 A + 2 by positivity) hv)
    (Nat.cast_nonneg (α:=ℝ) A)
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) A]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
