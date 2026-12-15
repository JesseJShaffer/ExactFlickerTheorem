import AnalyticInternalChannels
import AnalyticBankBudget
import AnalyticLongColumn
import AnalyticEarlyReserve
import AnalyticBandReserve
import AnalyticSignedHead
import RankRulerSchedule
import ReciprocalBankScale
import CrossingRulerThreshold
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N y z : ℕ}

theorem short_start_fits (hl : 568000 ≤ Nat.log 2 N) :
    rankRuler N^100 * shortStart N ≤ N := by
  exact (Nat.mul_le_mul_right _ ((rank_power_fits hl).trans
    (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) _))).trans (Nat.mul_div_le ..)

theorem fixed_screen_cost (hl : 4000000000 ≤ Nat.log 2 N) (hy : rankRuler N ≤ y) :
    let r := rankRuler N
    headGain r * (∑ p ∈ priceBand y N, (screenedChannel N r p:ℝ)) ≤
      2*N*recipPrimeSum y N*(1001/1000) + 2*(N:ℝ)*(11/1000) := by
  let r := rankRuler N
  let k := shortStart N
  let extra (p : ℕ) := (screenedChannel N r p:ℝ)
  have hl' : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hn := (Nat.zero_lt_of_lt (rank_ruler_under hl').1).trans_le (rank_ruler_under hl').2
  obtain ⟨hr,ht,_⟩ := rank_bank_cost hl
  have hv : ∀ p ∈ priceBand y N, headGain r * (screenedChannel N r p:ℝ) ≤
      2*(N:ℝ)*(1/p)*(1001/1000) + headGain r * (if k < p then extra p else 0) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    by_cases hc : k < p
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right hc,mul_zero,add_zero]
    exact long_channel hp (hy.trans_lt (mem_Ioc.mp hi).1) hr (by linarith only [ht]) hn
      ((Nat.mul_le_mul_left _ (le_of_not_gt hc)).trans (short_start_fits hl'))
  have hs : ((priceBand y N).filter (k < ·)) ⊆ priceBand k N := by
    intro p hp
    obtain ⟨hf,hg⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hg,(mem_Ioc.mp hi).2⟩,hp⟩
  dsimp only
  rw [mul_sum]
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,←sum_mul,←mul_sum,←mul_sum,←sum_filter]
  have hc := sum_le_sum_of_subset_of_nonneg hs (f := extra)
    (fun _ _ _ => by unfold extra; positivity)
  exact add_le_add_right ((mul_le_mul_of_nonneg_left hc (gain_pos r).le).trans
    (short_channel_total hl)) _

/-- Retain a fixed-power first bank together with all mixed credit. -/
theorem fixed_screen_reserve (hl : 4000000000 ≤ Nat.log 2 N) (hy : rankRuler N ≤ y)
    (hz : y ≤ z) (hn : y ≤ N) (hN : N ≤ (y+1)^2) :
    let r := rankRuler N
    2*(N:ℝ)*(2873/10000) + headGain r * screenSum N r (mixCredit y z) ≤
      headGain r * screenSum N r (bandValue y z) := by
  obtain ⟨hr,ht,_⟩ := rank_bank_cost hl
  have hl' : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hp : 0 < rankRuler N := Nat.zero_lt_of_lt hr
  have h1 : 0 < N := hp.trans_le (hy.trans hn)
  have h2 : 100*Real.log (rankRuler N) ≤ Real.log N := by
    have h := (rank_power_fits hl').trans
      ((Nat.le_self_pow (by norm_num : (9:ℕ) ≠ 0) _).trans (short_scale_room hl').2.1)
    have hx := Real.log_le_log (by positivity : 0 < (rankRuler N:ℝ)^100)
      (show (rankRuler N:ℝ)^100 ≤ N by exact_mod_cast h)
    rwa [Real.log_pow,Nat.cast_ofNat] at hx
  have hh := ht.trans (Real.log_le_log (by positivity)
    (show (rankRuler N:ℝ) ≤ y by exact_mod_cast hy))
  have hc := fixed_screen_cost hl hy
  have hw := mul_le_mul_of_nonneg_left (square_reciprocal_price
    (show 2 ≤ y by linarith) hh hn hN) (show 0 ≤ 2*(N:ℝ) by positivity)
  have h3 := congrArg (headGain (rankRuler N) * ·) (screened_supply N (rankRuler N) hz)
  dsimp only at hc ⊢
  linarith only [hc,hw,h3,screened_width hr (by linarith only [ht]) h1 h2]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
