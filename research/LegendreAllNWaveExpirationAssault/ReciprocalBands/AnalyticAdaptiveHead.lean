import ReciprocalAdaptiveCut
import ReciprocalPhaseDepth
import ReciprocalBandBalance
import AnalyticPhaseReserve
import AnalyticPhaseBill
import AnalyticSignedHead
import AnalyticLongColumn
import AnalyticBandReserve
import AnalyticMiddleReserve
import AnalyticBandPressure
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
noncomputable section

variable {N y z : ℕ}

theorem phase_terminal_read (hy : y ≤ N) (he : N < (y+1)*(z+1))
    (hu : N*N+2*N < (z+1)^3) :
    screenSum N y (bandValue y z) +
      screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) =
      (((shellSet N).filter Nat.Prime).card:ℝ) := by
  have hf : ((shellSet N).filter (isZRough y)).filter Nat.Prime =
      (shellSet N).filter Nat.Prime := by
    ext x
    simp only [mem_filter]
    refine ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,above_bank_iff.mpr ?_⟩,b⟩⟩
    intro p hp hd
    rw [(Nat.prime_dvd_prime_iff_eq hp b).mp hd]
    exact (hy.trans (show N ≤ N*N by nlinarith)).trans_lt (mem_Ioc.mp a).1
  rw [←hf,card_filter,Nat.cast_sum,screenSum,screenSum,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  push_cast
  exact paid_band_score (mem_filter.mp hx).1 (mem_filter.mp hx).2 he hu

theorem phase_variable_reserve (hl : 4000000000 ≤ Nat.log 2 N)
    (hy : phaseHead N ≤ y) (hz : y ≤ z) (hn : y ≤ N)
    (he : N < (y+1)*(z+1)) (hu : N*N+2*N < (z+1)^3) :
    let s := phaseHead N
    2*(N:ℝ)*(846/1000 - 101/100*recipPrimeSum y N) +
      headGain s * screenSum N s (mixCredit y z) +
      headGain y * screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) ≤
      headGain y * (((shellSet N).filter Nat.Prime).card:ℝ) +
      ∑ p ∈ priceBand s y, signedChange N p (bandValue y z) := by
  obtain ⟨hs,ht,h2⟩ := phase_head_size hl
  have hn' := (Nat.zero_lt_of_lt hs).trans_le (hy.trans hn)
  have h0 := screened_width hs (by linarith only [ht]) hn' h2
  have hc := phase_all_columns hl hy
  have h1 := congrArg (headGain (phaseHead N) * ·) (screened_supply N (phaseHead N) hz)
  have h3 := congrArg (headGain y * ·) (phase_terminal_read hn he hu)
  have h4 := between_head_change hy N (bandValue y z)
  dsimp only [phaseHead] at h0 h1 hc h4 ⊢
  linarith only [h0,h1,hc,h3,h4]

theorem phase_adaptive_reserve (hl : 4000000000 ≤ Nat.log 2 N) :
    let s := phaseHead N
    let y := phaseTarget N
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(16/1000) + headGain s * screenSum N s (mixCredit y z) +
      headGain y * screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) ≤
      headGain y * (((shellSet N).filter Nat.Prime).card:ℝ) +
      ∑ p ∈ priceBand s y, signedChange N p (bandValue y z) := by
  intro s y z
  obtain ⟨hs,ht,_⟩ := phase_head_size hl
  obtain ⟨hy,hh,h4⟩ := phase_target_fit hl
  have h2 : 2 ≤ y := (le_trans (by norm_num : 2 ≤ 32) hs).trans hy
  have ht' := ht.trans (Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hs)
    (show (phaseHead N:ℝ) ≤ y by exact_mod_cast hy))
  have hn := hh.trans (Nat.sqrt_le_self N)
  have hz : y ≤ z := by
    refine hh.trans (le_icbrtNat_of_cube_le ?_)
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have hp := (Nat.zero_lt_of_lt h2).trans_le hn
  have hu := (icbrtNat_spec (N*N+2*N)).2
  have hv := phase_variable_reserve hl hy hz hn (phase_target_cross hp h4 hu) hu
  have hb : recipPrimeSum y N ≤ 821/1000 := by
    have h := band_ratio_room (by norm_num : 0 < 4) (by norm_num : 0 < 9) h2 hn h4.le
    norm_num at h
    have hm : 5/Real.log y ≤ 1/400 := by
      rw [div_le_iff₀ (by linarith only [ht'] : 0 < Real.log y)]
      linarith only [ht']
    have hx : 0 ≤ 1/Real.log y := by have := Real.log_natCast_nonneg y; positivity
    simp only [div_eq_mul_inv] at h hm hx
    have hg := (reciprocal_prime_sum_elementary_bounds h2 hn).2
    simp only [div_eq_mul_inv] at hg
    linarith only [hg,h,hx,hm,log_two_atanh_threeTerm_sandwich.2]
  refine le_trans (add_le_add_left (add_le_add_left ?_ _) _) hv
  exact mul_le_mul_of_nonneg_left (by linarith only [hb]) (by positivity)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
