import ContactOwnerSplit
import ContactPriorPrice
import ContactScale
import ContactStackScale
import AnalyticContactLog
import AnalyticContactStrip
import AnalyticRootCost
import AnalyticPhaseCollar
import AnalyticPhaseRays
import AnalyticTerminalBill
import ReciprocalColumnLimit
import CrossingRulerThreshold
import LagScale
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

variable {N k p : ℕ} {X : Finset ℕ}

/-- A least label above the cut forces its own full harmonic signal.
    The same support works simultaneously for all such labels. -/
theorem prior_column_cost (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (hx : X ⊆ shellSet N) (hp : p ∈ gapPrimes (stackCut N k) (contactTop N)) :
    (lagScale N:ℝ) * (priorOwner X p).card ≤ 11*(N:ℝ)*(1/p) := by
  let D := phaseFactor N ^ 790
  let V := (N:ℝ)*(1/p)
  have hp0 := (mem_filter.mp hp).2.pos
  obtain ⟨hd,hu⟩ := prior_support_room hl h hp
  have hd1 : 0 < D := by
    unfold D
    generalize (790:ℕ) = e
    exact Nat.pow_pos (show 0 < phaseFactor N from Nat.two_pow_pos _)
  have hh : 790 * Real.log (phaseFactor N) ≤ (harmonicQ D:ℝ) := by
    have hv := Real.log_le_log (Nat.cast_pos.mpr (show 0 < D from hd1) : 0 < (D:ℝ))
      (le_add_of_nonneg_right zero_le_one)
    have ht := hv.trans (log_rung_below D)
    unfold D at ht
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at ht
    exact ht
  have hr : (D:ℝ)^2 ≤ V := by
    unfold V
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast hp0 : 0 < (p:ℝ))]
    exact_mod_cast hu
  have hc := column_gram_limit (Nat.le_add_right (N*N) (2*N)) hp0 hd1 (le_refl D)
  have he : ((priorOwner X p).card:ℝ) ≤
      (clipBill (N*N/p) ((N*N+2*N)/p) D:ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card (prior_owner_screen hx hd))).trans ?_
    simpa only [shellSet,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hc
  have hB : 0 < (lagScale N:ℝ) := by unfold lagScale; positivity
  have hg : 0 < (39:ℝ)/100*lagScale N := by positivity
  have hv := phase_column_cost hg (H := (harmonicQ D:ℝ))
    (by linarith only [hh,(contact_log_scale hl).2,(phase_bank_size hl).2])
    (by linarith only [hh,(phase_bank_size hl).2])
    ((root_harmonic_upper D).trans (by exact_mod_cast
      (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) D))) hr
    (B := (clipBill (N*N/p) ((N*N+2*N)/p) D:ℝ))
    (by unfold V; rw [←mul_assoc (2:ℝ) (N:ℝ)]; exact terminal_column_bound N D hp0)
  unfold V at hv
  linarith only [hv,mul_le_mul_of_nonneg_left he hg.le,
    show (0:ℝ) ≤ N*(1/(p:ℝ)) by positivity]

theorem prior_high_cost (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (hx : X ⊆ shellSet N) :
    35000*k*lagScale N * (∑ p ∈ gapPrimes (stackCut N k) (contactTop N),
      (priorOwner X p).card) ≤ 11*N := by
  have hc := sum_le_sum (fun p hp => prior_column_cost hl h hx hp)
  rw [←mul_sum,←mul_sum] at hc
  have ht := mul_le_mul_of_nonneg_left (stack_strip_mass hl h)
    (show (0:ℝ) ≤ 11*N by positivity)
  rw [recipPrimeSum] at ht
  unfold gapPrimes at hc ⊢
  have hv := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 35000*k by positivity)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  linarith only [hv,ht]

/-- This price is valid even on the full shell before any screening. -/
theorem prior_precision (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k)
    (hx : X ⊆ shellSet N) (b : ℕ) {m : ℕ} (hm : m ≤ stackFrames N k) :
    3000*k*lagScale N * priorPrice X b (contactTop N) (stackWidth N k) (m*stackDepth N k) < N := by
  have hn : 0 < N := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hl
  have hc := prior_split_cost X b (stackCut N k) (contactTop N) (m*stackDepth N k)
    (show 0 < stackWidth N k from Nat.two_pow_pos _)
  linarith only [Nat.mul_le_mul_left (k*lagScale N) hc,prior_low_cost hl h hm,
    prior_high_cost hl h hx,hn]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
