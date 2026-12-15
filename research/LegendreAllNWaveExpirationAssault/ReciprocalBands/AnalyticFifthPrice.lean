import AnalyticBankBudget
import AnalyticShortMarks
import ReciprocalFifthStage
import RankRulerSchedule
import AnalyticSignedHead
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

variable {N : ℕ}

theorem fifth_price (hl : 4000000000 ≤ Nat.log 2 N) :
    recipPrimeSum (rankRuler N) (fifthCut N) ≤ 25/2 := by
  let r := rankRuler N
  let D := fifthCut N
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hr,hf,_⟩ := fifth_stage hu
  obtain ⟨h0,h1,_⟩ := rank_bank_cost hl
  have h2 : 0 < Real.log r := by unfold r; linarith
  have h3 := Real.log_le_log (by positivity : 0 < (r:ℝ))
    (show (r:ℝ) ≤ D by exact_mod_cast hr)
  have h4 : 0 < Real.log D := h2.trans_le h3
  have h5 := le_trans hf (rank_ruler_horizon hu).le
  have h6 : 0 < D := (Nat.zero_lt_of_lt h0).trans_le hr
  have hf1 := (Nat.cast_le (α:=ℝ)).mpr h5
  simp only [Nat.cast_pow] at hf1
  have h7 := Real.log_le_log (by positivity : 0 < (D:ℝ)^5) hf1
  rw [Real.log_pow,Real.log_pow] at h7
  norm_num only [Nat.cast_ofNat] at h7
  have ht : Real.log D / Real.log r ≤ (2:ℝ)^18 := by
    rw [div_le_iff₀ h2]; linarith only [h2,h7]
  have hb := Real.log_le_log (div_pos h4 h2) ht
  rw [Real.log_pow,Nat.cast_ofNat] at hb
  have hx := (reciprocal_prime_sum_elementary_bounds (le_trans (by norm_num) h0) hr).2
  have he : 3 / Real.log r ≤ 1/500 := by rw [div_le_iff₀ h2]; unfold r; linarith
  dsimp only [D,r] at hb he
  linarith only [hx,hb,he,log_two_atanh_threeTerm_sandwich.2]

theorem fifth_volume (hl : 4000000000 ≤ Nat.log 2 N) :
    ((fewShortRows N (rankRuler N)).card:ℝ) * Real.log N ≤ 4600*N := by
  let r := rankRuler N
  let D := fifthCut N
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨hr,hf,ht⟩ := fifth_stage hu
  obtain ⟨h0,h1,_⟩ := rank_bank_cost hl
  have h2 : 1 ≤ D := (Nat.zero_lt_of_lt h0).trans_le hr
  have h3 : 30 ≤ Real.log D := le_trans (le_trans (by norm_num) h1)
    (Real.log_le_log (by positivity) (by exact_mod_cast hr))
  have ha : 0 ≤ recipPrimeSum r D := sum_nonneg fun _ _ => by positivity
  have hb (j : ℕ) (hj : j ≤ 3) : _ := (short_mark_total h2
      ((Nat.pow_le_pow_right h2 (show j+2 ≤ 5 by linarith)).trans hf) h3 ht r).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (fifth_price hl) j) (by positivity))
  have ha0 := hb 0 (by norm_num)
  have ha1 := hb 1 (by norm_num)
  have ha2 := hb 2 (by norm_num)
  have ha3 := hb 3 (by norm_num)
  rw [few_short_split]
  norm_num [sum_range_succ,Nat.factorial,r,D] at ha0 ha1 ha2 ha3 ⊢
  linarith only [ha0,ha1,ha2,ha3,Nat.cast_nonneg (α:=ℝ) N]

theorem log_bank_ratio (hl : 4000000000 ≤ Nat.log 2 N) :
    390000 * (bankExponent N:ℝ) ≤ Real.log N := by
  have hu : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hp : 0 < N := Nat.zero_lt_of_lt ((rank_ruler_under hu).1.trans
    (rank_ruler_under hu).2)
  have ht := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 N))
    (show (2:ℝ)^(Nat.log 2 N) ≤ N by exact_mod_cast Nat.pow_log_le_self 2 hp.ne')
  rw [Real.log_pow] at ht
  have hm : 568000*(bankExponent N:ℝ) ≤ Nat.log 2 N := by exact_mod_cast (bank_scale hu).1
  linarith only [ht,hm,Nat.cast_nonneg (α:=ℝ) (bankExponent N),
    mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1
      (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))]

theorem few_short_cost (hl : 4000000000 ≤ Nat.log 2 N) :
    headGain (rankRuler N) * (fewShortRows N (rankRuler N)).card ≤
      2*(N:ℝ)*(300/10000) := by
  have hb := (rank_bank_cost hl).2.2
  have hp := Nat.cast_nonneg (α := ℝ) (fewShortRows N (rankRuler N)).card
  linarith only [mul_le_mul_of_nonneg_right hb hp,
    mul_le_mul_of_nonneg_right (log_bank_ratio hl) hp,fifth_volume hl,
    Nat.cast_nonneg (α:=ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
