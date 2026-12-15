import AnalyticAdaptiveHead
import AnalyticPhaseReserve
import AnalyticBandReserve
import AnalyticSignedHead
import AnalyticMiddleReserve
import ReciprocalShortCredit
import ReciprocalBandBalance
import ReciprocalPhaseDepth
import ReciprocalAdaptiveCut
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

noncomputable section

def creditedBand (N y z x : ℕ) : ℝ := bandValue y z x + shortCredit N y z x

theorem credited_read (N b y z : ℕ) :
    screenSum N b (creditedBand N y z) = screenSum N b (bandValue y z) +
      screenSum N b (fun x => (shortCredit N y z x:ℝ)) := by
  simp only [screenSum,creditedBand,sum_add_distrib]

/-- Both credits are now collected on the initial carrier.
    All signed changes include the same short-pair correction. -/
theorem phase_short_rebate {N : ℕ} (hl : 4000000000 ≤ Nat.log 2 N) :
    let s := phaseHead N
    let y := phaseTarget N
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(16/1000) + headGain s * (screenSum N s (mixCredit y z) +
      screenSum N s (fun x => (shortCredit N y z x:ℝ))) ≤
      headGain y * (((shellSet N).filter Nat.Prime).card:ℝ) +
        ∑ p ∈ priceBand s y, signedChange N p (creditedBand N y z) := by
  intro s y z
  obtain ⟨hs,_,_⟩ := phase_head_size hl
  obtain ⟨hy,hh,h4⟩ := phase_target_fit hl
  have hy2 : 32 ≤ y := hs.trans hy
  have hn : 2*(y+1) ≤ N := by
    have h2 : y*y ≤ N := Nat.le_sqrt.mp hh
    nlinarith only [hy2,h2,Nat.mul_le_mul_left y hy2]
  have hu := (icbrtNat_spec (N*N+2*N)).2
  have hp : screenSum N y (fun x => (shortCredit N y z x:ℝ)) ≤
      screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) := by
    refine sum_le_sum fun x hx => Nat.cast_le.mpr ?_
    exact short_credit_paid (mem_filter.mp hx).1 (mem_filter.mp hx).2 hn h4 hu
  have hr := between_head_change hy N (creditedBand N y z)
  rw [credited_read,credited_read] at hr
  have h0 := between_head_change hy N (bandValue y z)
  have hm := phase_adaptive_reserve hl
  dsimp only [s,y,z] at hr h0 hm hp ⊢
  linarith only [hr,h0,hm,mul_le_mul_of_nonneg_left hp (gain_pos (phaseTarget N)).le]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
