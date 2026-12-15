import ReciprocalBankScale
import CrossingRulerThreshold
import RankRulerSchedule
import AnalyticLayerDensity
import AnalyticSignedHead
import AnalyticHeadGain
import AnalyticNearPrice
import AnalyticShortWindow
import AnalyticBandReserve
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PrimePulseGenerator.FactorialPrimorialGeneratorSource
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

variable {N : ℕ}

theorem gain_unit_product (r : ℕ) : headGain r * unitShare r = 1 := by
  have hb : pulseBank r = derivedGeneratorFinset r := by
    ext p
    rw [pulseBank,mem_filter,mem_Icc,mem_derivedGeneratorFinset_iff_prime]
    exact ⟨fun hh => ⟨hh.1.2,hh.2⟩,fun hh => ⟨⟨hh.2.two_le,hh.1⟩,hh.2⟩⟩
  rw [headGain,unitShare,←hb,←prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have hh : 1 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  have h1 : 0 < (p:ℝ) := by linarith
  have h2 : 0 < (p:ℝ)-1 := by linarith
  field_simp

theorem rank_bank_cost (hl : 4000000000 ≤ Nat.log 2 N) :
    32 ≤ rankRuler N ∧ 2000 ≤ Real.log (rankRuler N) ∧
    headGain (rankRuler N) ≤ 5*(bankExponent N:ℝ) := by
  have he : 3400 ≤ bankExponent N := by
    linarith only [hl,(bank_scale (le_trans (by norm_num) hl)).2]
  have hh : 32 ≤ rankRuler N :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 5 ≤ bankExponent N by linarith)
  have hc : (3400:ℝ) ≤ bankExponent N := by exact_mod_cast he
  have hx : Real.log (rankRuler N) = bankExponent N * Real.log 2 := by
    rw [rankRuler,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hh' := Nat.cast_nonneg (α := ℝ) (bankExponent N)
  refine ⟨hh,?_,(gain_log_limit hh).trans ?_⟩
  · linarith only [hc,hx,mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1 hh']
  linarith only [hx,hh',mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.2 hh']

theorem short_log_room (hl : 568000 ≤ Nat.log 2 N) :
    2840*Real.log (phaseFactor N) ≤ Real.log N ∧ 2 ≤ Real.log (phaseFactor N) := by
  obtain ⟨hf,_,e,he,hh⟩ := phase_factor_room (le_trans (by norm_num) hl)
  have hp := (short_scale_room hl).1
  have h1 : 0 < phaseFactor N := by linarith
  have h2 := Real.log_le_log (by positivity : 0 < (phaseFactor N:ℝ)^e)
    (show (phaseFactor N:ℝ)^e ≤ N by exact_mod_cast hh)
  rw [Real.log_pow] at h2
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he : (2840:ℝ) ≤ e)
    (Real.log_natCast_nonneg _)) h2,?_⟩
  have h3 := Real.log_le_log (by norm_num : 0 < (2:ℝ)^4)
    (show (2:ℝ)^4 ≤ phaseFactor N by exact_mod_cast hp)
  rw [Real.log_pow,Nat.cast_ofNat] at h3
  linarith only [h3,log_two_atanh_threeTerm_sandwich.1]

theorem internal_price_bound (hl : 568000 ≤ Nat.log 2 N) :
    0 ≤ internalPrice N (shortStart N) ∧
    internalPrice N (shortStart N) ≤ Real.log N / 500 := by
  let F := phaseFactor N
  let A := shortStart N
  obtain ⟨hf,_,ha,hh,_⟩ := short_scale_room hl
  have h1 : 0 < F := Nat.zero_lt_of_lt hf
  have h2 : 1 ≤ A := le_trans (by positivity : 0 < F^6) ha
  have h3 : 0 < 2*F^3 := by positivity
  have hs : priceBand A N ⊆ priceBand A (A*(2*F^3)) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Ioc_subset_Ioc le_rfl hh hi,hp⟩
  constructor
  · exact sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have ht : internalPrice N A ≤ nearPrice A (2*F^3) :=
    sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (by positivity))
  refine (ht.trans (near_price_control h2 h3).2).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Nat.cast_ofNat]
  obtain ⟨hu,hw⟩ := short_log_room hl
  dsimp only [F]
  linarith only [hu,hw,log_two_atanh_threeTerm_sandwich.2]

theorem short_lower_log (hl : 568000 ≤ Nat.log 2 N) :
    ∀ p ∈ priceBand (shortStart N) N, Real.log N ≤ 2*Real.log p := by
  intro p hp
  obtain ⟨hf,_,ha,_,_⟩ := short_scale_room hl
  have ht := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have h1 : 0 < phaseFactor N := Nat.zero_lt_of_lt hf
  have h2 : N < (shortStart N+1)*phaseFactor N^3 := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by positivity)
  have h3 : N ≤ p^2 := h2.le.trans (by
    rw [sq]
    exact Nat.mul_le_mul ht ((Nat.pow_le_pow_right h1 (by norm_num : 3 ≤ 6)).trans
      (ha.trans ht.le)))
  have hn : 0 < N := (Nat.zero_lt_of_lt (rank_ruler_under hl).1).trans_le (rank_ruler_under hl).2
  have hh := Real.log_le_log (by positivity : 0 < (N:ℝ))
    (show (N:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast h3)
  rwa [Real.log_pow,Nat.cast_ofNat] at hh

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
