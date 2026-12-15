import AnalyticLagScale
import AnalyticLagRays
import LagScale
import AnalyticBankBudget
import AnalyticBandReserve
import AnalyticShortWindow
import ReciprocalBankScale
import ReciprocalCoreEdges
import CrossingRulerThreshold
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

variable {N D r : ℕ}

theorem lag_core_hits (hl : 568000 ≤ Nat.log 2 N) (hd : 1 ≤ D)
    (hf : D ≤ phaseFactor N^3) (hr : (phaseFactor N).sqrt ≤ r) :
    (lagScale N)^2 * (∑ p ∈ (Ioc (N/D) N).filter Nat.Prime,
      channelHitCount ((commonCore N (lagShift N)).filter (isZRough r)) p) ≤
      N * (80000*(Nat.log 2 D+7)) := by
  let H : ℝ := harmonicQ (phaseFactor N).sqrt
  let L := lagShift N
  let Y := ∑ p ∈ priceBand (N/D) N,
    (channelHitCount ((commonCore N L).filter (isZRough r)) p:ℝ)
  obtain ⟨h0,h1,h2,_⟩ := lag_harmonic_range hl
  have hh : 0 ≤ H := le_trans (by norm_num) h0
  have h3 := (lag_price hl hd hf).1
  have h4 : ∀ p ∈ priceBand (N/D) N, Real.log N ≤ 2*Real.log p := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact short_lower_log hl p (mem_filter.mpr ⟨Ioc_subset_Ioc h3 le_rfl hi,hp'⟩)
  have hb : H * Real.log N * Y ≤ 4*N*((Nat.log 2 D:ℝ)+7) := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by exact_mod_cast (lag_shift_room hl).1)
    have ht := mul_le_mul_of_nonneg_left (core_demand N (N/D) L r h4) hh
    have hw := lag_screen_read hl hd hf hr
    change H * _ ≤ 2*(L:ℝ)*N*_ at hw
    dsimp only [Y] at *
    linarith only [ht,hw]
  have hs : (lagScale N:ℝ)^2 * Y ≤ (N:ℝ) * (80000*((Nat.log 2 D:ℝ)+7)) := by
    have hc : (lagScale N:ℝ)^2 ≤ 20000*(H * Real.log N) := by
      rw [sq]
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
      change (10000*H)*(2*Real.log N) = _
      ring
    linarith only [hb,mul_le_mul_of_nonneg_right hc (show 0 ≤ Y by unfold Y; positivity)]
  unfold Y L priceBand at hs
  exact_mod_cast hs

/-- A joint outer band on the actual shell, including both edges. -/
theorem lag_suffix_hits (hl : 568000 ≤ Nat.log 2 N) (hd : 1 ≤ D)
    (hf : D ≤ phaseFactor N^3) (hr : (phaseFactor N).sqrt ≤ r) :
    (lagScale N)^2 * (∑ p ∈ (Ioc (N/D) N).filter Nat.Prime,
      channelHitCount ((shellSet N).filter (isZRough r)) p) ≤
      N * (80000*(Nat.log 2 D+7) + 4) := by
  obtain ⟨_,h2,h3,_⟩ := lag_shift_room hl
  have h := (short_scale_room hl).2.2.2.2
  have hs := (lag_price hl hd hf).1
  have hc := h.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) 3)
  refine (Nat.mul_le_mul_left _ (full_channel_edges h2 hc r)).trans ?_
  rw [mul_add, mul_add N]
  refine Nat.add_le_add (lag_core_hits hl hd hf hr) ?_
  linarith only [h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
