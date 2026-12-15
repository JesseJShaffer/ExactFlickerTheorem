import AnalyticSurvivingOwners
import AnalyticBankBaseline
import OwnerPairs
import EarlierLabelCells
import PowerTailPayment
import RankRulerSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem log_hold_nonneg (N : ℕ) (v : ℕ × ℕ) : 0 ≤ logHold N v :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem log_hold_bound {N : ℕ} (hn : 2 ≤ N) {v : ℕ × ℕ} (hv : v ∈ ownerPairs N) :
    logHold N v ≤ 2*(N:ℝ)*(Nat.log 2 N+2) := by
  obtain ⟨_,hp,_,_,_,ht⟩ := paid_pair_spec hv
  have h1 : v.1 ≤ (N*N+2*N) := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos v.2)) ht
  have h2 : (v.1:ℝ) ≤ (2*(N:ℝ))^2 := by
    exact_mod_cast (show v.1 ≤ (2*N)^2 by nlinarith only [h1,hn])
  have h3 := Real.log_le_log (Nat.cast_pos.mpr hp.pos) h2
  have hn0 : (0:ℝ)<N := by exact_mod_cast (by linarith only [hn] : 0<N)
  rw [Real.log_pow,Real.log_mul (by norm_num) hn0.ne',Nat.cast_ofNat] at h3
  have he : Real.log v.1 ≤ 2*(Nat.log 2 N+2) := by
    linarith only [h3,log_price_octave (by linarith only [hn] : 1 ≤ N),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h4 : (heldTime N v.1 v.2:ℝ) ≤ N := by
    exact_mod_cast (show heldTime N v.1 v.2 ≤ N from
      (card_filter_le _ _).trans ((card_range _).le.trans (Nat.div_le_self ..)))
  rw [logHold]
  linarith only [mul_le_mul h4 he (Real.log_natCast_nonneg v.1) (Nat.cast_nonneg _)]

theorem log_hold_tail {N z : ℕ} (hn : 2 ≤ N) (hz : 0 < z) :
    (z:ℝ) * ∑ v ∈ latePowers N z 1, logHold N v ≤ 6*(N:ℝ)^2*(Nat.log 2 N+2) := by
  have h1 : (z:ℝ)*(latePowers N z 1).card ≤ 3*N := by
    have hh := latePowers_count (N:=N) (r:=1) hz
    rw [one_mul,pow_one] at hh
    exact_mod_cast hh
  have h2 := sum_le_sum (s:=latePowers N z 1)
    fun _ hv => log_hold_bound hn (mem_filter.mp hv).1
  rw [sum_const,nsmul_eq_mul] at h2
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) z),
    mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ 2*N*(Nat.log 2 N+2) by positivity)]

theorem rank_ruler_dilution {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N) :
    98304*(Nat.log 2 N+2) ≤ rankRuler N := by
  have h := (bank_scale (by linarith only [hl] : 568000 ≤ Nat.log 2 N)).2
  have he : 64 ≤ bankExponent N := by linarith only [hl,h]
  have hh (t : ℕ) (ht : 64 ≤ t) : 98304*(1136000*t+1) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ];linarith only [ih,hk]
  exact le_trans (Nat.mul_le_mul_left 98304 (Nat.succ_le_succ h)) (hh _ he)

theorem log_hold_omission {N : ℕ} (hl : 9306112000 ≤ Nat.log 2 N) :
    16384*(∑ v ∈ latePowers N (rankRuler N) 1, logHold N v) ≤ (N:ℝ)^2 := by
  obtain ⟨hz,hn⟩ := rank_ruler_under (by linarith only [hl] : 568000 ≤ Nat.log 2 N)
  have h1 := log_hold_tail (hz.trans hn) (by linarith only [hz] : 0 < rankRuler N)
  have h2 : 98304*(Nat.log 2 N+2:ℝ) ≤ rankRuler N := by exact_mod_cast rank_ruler_dilution hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<rankRuler N by
    exact_mod_cast (by linarith only [hz] : 0 < rankRuler N))
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg (N:ℝ))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
