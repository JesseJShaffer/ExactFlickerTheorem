module

public import Goldbach.Research.FLogCurves.StageRulers
public import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
public import TwinPrimes.TwinWaveFunctions
public import TwinPrimes.TwinLowerRailSquareImmunityWeld
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import Operations.OMC.NegativePseudoPrimeParityBridge
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import ExactSpecies.PrimeEX.PrimeExDefinitions
public import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns

@[expose] public section

open TwinPrimes.TwinWaveFunctions TwinPrimes.TwinLowerRailSquareImmunityWeld
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open Operations.OMC.NegativePseudoPrimeParityBridge
open FLogPLogGLogCurves PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.PrimeEX.PrimeExDefinitions
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open FlickerWaveform.EuclideanAnchorBridge

variable {k p n U r A B : ℕ}

theorem twin_gap (hk : 1 ≤ k) : TwinPlus k = TwinMinus k + 2 := by
  unfold TwinPlus TwinMinus
  linarith [Nat.sub_add_cancel (by linarith : 1 ≤ 6*k)]

theorem twin_arms_coprime (k : ℕ) : Nat.Coprime (TwinMinus k) (TwinPlus k) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst k
    exact Nat.coprime_one_right _
  rw [twin_gap h, Nat.coprime_self_add_right]
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  rw [Nat.dvd_iff_mod_eq_zero, (wheel_6k_pm1_coprime_2_3 h).1]
  norm_num

/-- Both arms spend the same distinct-source allowance after the prefix. -/
theorem twin_shared_source_budget (hk : 1 ≤ k) (hu : TwinPlus k ≤ U)
    (hl : Nat.Coprime (TwinMinus k) (genPrimorial n))
    (hr : Nat.Coprime (TwinPlus k) (genPrimorial n)) :
    Nat.Coprime (TwinMinus k) (TwinPlus k) ∧
    smallOmega (TwinMinus k) + smallOmega (TwinPlus k) ≤ plog (genPrimorial n * U^2) - (n+1) := by
  refine ⟨twin_arms_coprime _, ?_⟩
  rw [twin_gap hk] at hu hr ⊢
  exact twin_source_ceiling (by unfold TwinMinus; exact Nat.sub_pos_of_lt (by linarith)) hu hl hr

theorem lower_rail_lock (hk : 1 ≤ k) :
    (∀ T : ℕ, TwinMinus k ≠ T*T) ∧
    (¬Nat.Prime (TwinMinus k) → (TwinMinus k).minFac < TwinMinus k / (TwinMinus k).minFac) := by
  rw [show TwinMinus k = 6*(k-1)+5 by
    unfold TwinMinus
    rw [Nat.mul_sub]
    linarith [Nat.sub_add_cancel (by linarith : 1 ≤ 6*k),
      Nat.sub_add_cancel (by linarith : 6*1 ≤ 6*k)]]
  exact ⟨pos_six_k_add_five_not_sq _, fun h =>
    (lower_twin_rail_composite_strictly_distinct_factor_pven _ h).2.2.1⟩

/-- B is a step in the index coordinate. A is the physical address increment. -/
theorem twin_translate (h : 6*B = A) (hr : 1 ≤ r) (t : ℕ) :
    TwinMinus (t*B+r) = t*A+TwinMinus r ∧ TwinPlus (t*B+r) = t*A+TwinPlus r := by
  subst A
  unfold TwinMinus TwinPlus
  rw [Nat.mul_add, Nat.add_sub_assoc (by linarith : 1 ≤ 6*r)]
  constructor <;> ring

theorem twin_clipped_depth (h : 6*B = A) (ha : 1 ≤ A) (hr : 1 ≤ r) (hp : Nat.Prime p) (t : ℕ) :
    visibleDepthExec (TwinMinus (t*B+r)) p A = visibleDepthExec (TwinMinus r) p A ∧
    visibleDepthExec (TwinPlus (t*B+r)) p A = visibleDepthExec (TwinPlus r) p A ∧
    (eDepthExec (TwinPlus r) p < eDepthExec A p →
      eDepthExec (TwinPlus (t*B+r)) p = eDepthExec (TwinPlus r) p) := by
  rw [(twin_translate h hr t).1, (twin_translate h hr t).2]
  have hl : 0 < TwinMinus r := Nat.sub_pos_of_lt (by linarith : 1 < 6*r)
  have hu : 0 < TwinPlus r := Nat.succ_pos _
  exact ⟨visibleDepth_wave_invariant hp ha hl t, visibleDepth_wave_invariant hp ha hu t,
    fun he => padicVal_wave_freeze_of_lt hp hu he t⟩

theorem twin_static_square_lock (h : 6*B = A) (hr : 1 ≤ r)
    (ha : p^2 ∣ A) (hs : p^2 ∣ TwinPlus r) (t : ℕ) :
    (∀ T : ℕ, TwinMinus (t*B+r) ≠ T*T) ∧ p^2 ∣ TwinPlus (t*B+r) := by
  rw [(twin_translate h hr t).2]
  exact ⟨(lower_rail_lock (hr.trans (Nat.le_add_left _ _))).1, static_squareful_mu_zero_bitmap hs ha t⟩

theorem twin_squareorial_bitmap (h : 6 ∣ squareorialAnchor.prod n) (hr : 1 ≤ r)
    (hp : p ∣ primorialAnchor.prod n) (t : ℕ) :
    p^2 ∣ TwinPlus (t*(squareorialAnchor.prod n / 6)+r) ↔ p^2 ∣ TwinPlus r := by
  rw [(twin_translate (Nat.mul_div_cancel' h) hr t).2]
  exact (higher_anchor_power_locks hp t).1

theorem twin_factorial_bitmap (h : 6 ∣ n.factorial) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hp : Nat.Prime p) (hk : 2 ≤ legendreFactorialDepth n p) (t : ℕ) :
    p^2 ∣ TwinPlus (t*(n.factorial / 6)+r) ↔ p^2 ∣ TwinPlus r := by
  rw [(twin_translate (Nat.mul_div_cancel' h) hr t).2]
  exact factorial_power_lock hn hp hk t _

theorem bitmap_frame_read (hk : 1 ≤ k) (adj : ∀ m, p < m → m < n → ¬ Nat.Prime m)
    (hl : p < TwinMinus k) (hu : TwinPlus k < n*n) (hc : ¬ ObstructedByActiveWave p k) :
    Nat.Coprime (TwinMinus k) (TwinPlus k) ∧
    Nat.Prime (TwinMinus k) ∧ Nat.Prime (TwinPlus k) :=
  ⟨twin_arms_coprime k, twin_rail_progressive_frame_zero_external_obstruction hk adj hl hu hc⟩

end

end ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns
