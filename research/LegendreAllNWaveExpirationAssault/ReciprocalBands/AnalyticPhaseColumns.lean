import AnalyticPhaseRays
import CrossingRulerThreshold
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import AnalyticBankBudget
import AnalyticShortWindow
import AnalyticBandReserve
import AnalyticLongColumn
import AnalyticSignedHead
import ReciprocalBankScale
import ReciprocalCoreEdges
import RankRulerSchedule
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank

noncomputable section

variable {N : ℕ}

/-- At most two distinct sources per address on the two outer pieces,
    and the joint shifted charge on the common middle. -/
theorem phase_short_channels (hl : 4000000000 ≤ Nat.log 2 N) :
    let r := phaseFactor N ^ 3
    headGain r * (∑ p ∈ priceBand (shortStart N) N, (screenedChannel N r p:ℝ)) ≤
      2*(N:ℝ)*(3/50) := by
  let L := innerShiftLength N
  let A := shortStart N
  let r := phaseFactor N ^ 3
  let Y := ∑ p ∈ priceBand A N,
    (channelHitCount ((commonCore N L).filter (isZRough r)) p:ℝ)
  have hl' : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  obtain ⟨h1,h2,h3,_⟩ := shifted_strip_room hl'
  have hu : 0 < (L:ℝ) := by exact_mod_cast h1
  have hn : 1 < N := lt_of_lt_of_le (by norm_num : 1<2)
    ((rank_ruler_under hl').1.trans (rank_ruler_under hl').2)
  have hp := Real.log_pos (by exact_mod_cast hn : (1:ℝ)<N)
  have hm := mul_le_mul_of_nonneg_left (core_demand N A L r (short_lower_log hl'))
    (gain_pos r).le
  have ht : headGain r * Y ≤ 11*N / (100:ℝ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hu)
    dsimp only [Y,r,L,A] at hm ⊢
    linarith only [hm,phase_ray_gate hl]
  have hb : headGain r * (4*L:ℝ) ≤ N / (100:ℝ) := by
    have hb : 2840 * ((Nat.log 2 N / 2840 : ℕ):ℝ) ≤ Nat.log 2 N := by
      exact_mod_cast Nat.mul_div_le (Nat.log 2 N) 2840
    have hc : (L:ℝ)*((Nat.log 2 N:ℝ)+2) ≤ N := by exact_mod_cast h3
    have hd : headGain r ≤ 51/8*((Nat.log 2 N / 2840 : ℕ):ℝ) := by
      refine (phase_cube_gain hl).trans ?_
      rw [phaseFactor,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      have h : Real.log 2 ≤ 1 := by linarith only [log_two_atanh_threeTerm_sandwich.2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Nat.cast_nonneg _) h) (by norm_num)
    linarith only [hu,hc,Nat.cast_nonneg (α := ℝ) N,mul_le_mul_of_nonneg_right hb hu.le,
      mul_le_mul_of_nonneg_right hd hu.le]
  have he := full_channel_edges h2 (short_scale_room hl').2.2.2.2 r
  have hh : (∑ p ∈ priceBand A N, (screenedChannel N r p:ℝ)) ≤ Y + 4*L := by
    unfold Y screenedChannel priceBand L A
    exact_mod_cast he
  refine (mul_le_mul_of_nonneg_left hh (gain_pos r).le).trans ?_
  rw [mul_add]
  linarith only [ht,hb]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
