import AnalyticContactStrip
import AnalyticContactLog
import ContactScale
import ContactStackScale
import ContactStack
import AnalyticSignedHead
import AnalyticLongColumn
import AnalyticShortClip
import AnalyticTerminalBill
import AnalyticPhaseReserve
import CrossingRulerThreshold
import ReciprocalPhaseDepth
import LagScale
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LegendreClosure.KorialFTDMFilterBank
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KorialFTDMFilterBank
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

variable {N k : ℕ}

theorem contact_gain_floor (hl : 4000000000 ≤ Nat.log 2 N) :
    (lagScale N:ℝ) ≤ 1400 * headGain (phaseHead N) := by
  have h := Nat.zero_lt_of_lt (phase_head_size hl).1
  have hc := (Real.log_le_log (show 0 < (phaseHead N:ℝ) by positivity)
    (le_add_of_nonneg_right zero_le_one)).trans
      ((log_rung_below (phaseHead N)).trans (gain_covers_harmonic _))
  have ht : Real.log (phaseHead N) = 3 * Real.log (phaseFactor N) := by
    rw [phaseHead,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  linarith only [hc,ht,(contact_log_scale hl).2]

theorem stack_high_gain (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    let K := stackCut N k
    let Y := contactTop N
    headGain (phaseHead N) * ((stackHigh (contactWindow N) K Y).card : ℝ) ≤
      2*N * recipPrimeSum K Y * (1001/1000) := by
  intro K Y
  let b := phaseHead N
  obtain ⟨hb,hlog,_⟩ := phase_head_size hl
  obtain ⟨hs,hd,_⟩ := contact_order hl
  have hn := (Nat.zero_lt_of_lt hb).trans_le (hs.trans (contact_top_le hl))
  have hc : b^100 ≤ contactDepth N := by
    unfold b phaseHead contactDepth
    rw [←pow_mul]
    generalize ht : (1580:ℕ) = j
    generalize hs' : (3:ℕ)*100 = i
    have hp : 0 < phaseFactor N := Nat.two_pow_pos _
    exact Nat.pow_le_pow_right hp (by linarith only [ht,hs'])
  have he : contactWindow N ⊆ (shellSet N).filter (isZRough b) := by
    intro x hx
    obtain ⟨hx,hr,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hr⟩
  have hi : (stackHigh (contactWindow N) K Y).card ≤
      ∑ p ∈ gapPrimes K Y, screenedChannel N b p :=
    (stack_high_price ..).trans (sum_le_sum fun _ _ =>
      card_le_card (filter_subset_filter _ he))
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (gain_pos b).le).trans ?_
  rw [Nat.cast_sum,recipPrimeSum,mul_sum,mul_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hp1,hp2⟩ := mem_Ioc.mp hi
  have hs' := (stack_cut_exact h).2.1.trans_lt hp1
  have hw := (Nat.mul_le_mul hc hp2).trans ((Nat.mul_comm _ _).le.trans hd)
  exact long_channel hp hs' hb (by linarith only [hlog]) hn hw

theorem stack_high_cost (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    12*k*lagScale N * (stackHigh (contactWindow N) (stackCut N k) (contactTop N)).card ≤ N := by
  let T := (stackHigh (contactWindow N) (stackCut N k) (contactTop N)).card
  have ht := mul_le_mul_of_nonneg_right (stack_strip_mass hl h) (Nat.cast_nonneg (α:=ℝ) N)
  have hu := mul_le_mul_of_nonneg_left (stack_high_gain hl h) (Nat.cast_nonneg (α:=ℝ) k)
  have hv := mul_le_mul_of_nonneg_right (contact_gain_floor hl)
    (show 0 ≤ (k:ℝ)*T by positivity)
  dsimp only [T] at hv hu
  suffices (12:ℝ)*k*lagScale N*T ≤ N by exact_mod_cast this
  unfold T
  linarith only [ht,hu,hv,Nat.cast_nonneg (α:=ℝ) N]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
