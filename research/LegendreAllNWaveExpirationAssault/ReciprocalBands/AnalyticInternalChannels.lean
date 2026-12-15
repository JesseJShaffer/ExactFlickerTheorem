import AnalyticInternalBudget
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

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank

noncomputable section

variable {N : ℕ}

/-- At most two distinct sources per address on the two outer pieces,
    and the joint shifted charge on the common middle. -/
theorem short_channel_total (hl : 4000000000 ≤ Nat.log 2 N) :
    let r := rankRuler N
    headGain r * (∑ p ∈ priceBand (shortStart N) N, (screenedChannel N r p:ℝ)) ≤
      2*(N:ℝ)*(11/1000) := by
  let L := innerShiftLength N
  let A := shortStart N
  let r := rankRuler N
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
  have ht : headGain r * Y ≤ N / (50:ℝ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hu)
    dsimp only [Y,r,L,A] at hm ⊢
    linarith only [hm,shifted_bank_price hl]
  have hb : headGain r * (4*L:ℝ) ≤ N / (500:ℝ) := by
    have hb : 568000 * (bankExponent N:ℝ) ≤ Nat.log 2 N := by
      exact_mod_cast (bank_scale hl').1
    have hc : (L:ℝ)*((Nat.log 2 N:ℝ)+2) ≤ N := by exact_mod_cast h3
    have hd : headGain r ≤ 5*(bankExponent N:ℝ) := (rank_bank_cost hl).2.2
    linarith only [hu,hc,mul_le_mul_of_nonneg_right hb hu.le,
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
