import Goldbach.Research.FLogCurves.ReciprocalRungs
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import FlickerWaveform.EuclideanAnchorBridge
import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FLogPLogGLogCurves PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open PrimePulseGenerator.FactorialPrimorialGeneratorSource FlickerWaveform.EuclideanAnchorBridge
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

theorem first_owner_rung (s : ℕ) :
    primorialUpTo s = pexp (derivedGeneratorFinset s).card := by
  let m := (derivedGeneratorFinset s).card
  have inj : StrictMono nativePrimeAt := @nativePrimeAt_strictMono
  have card (k : ℕ) : ((range k).image nativePrimeAt).card = k := by
    rw [card_image_of_injective _ inj.injective,card_range]
  have bound : s < nativePrimeAt m := by
    by_contra! h
    have hsub : (range (m+1)).image nativePrimeAt ⊆ derivedGeneratorFinset s := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_derivedGeneratorFinset_iff_prime.mpr
        ⟨(inj.monotone (Nat.le_of_lt_succ (mem_range.mp hi))).trans h,nativePrimeAt_prime i⟩
    exact (Nat.not_succ_le_self m) ((card _).symm.trans_le (card_le_card hsub))
  have he : derivedGeneratorFinset s = (range m).image nativePrimeAt := by
    apply eq_of_subset_of_card_le _ (card m).le
    intro p hp
    obtain ⟨hs,hpr⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp
    obtain ⟨j,hj,rfl⟩ := (prime_mem_nativePrimeAt_range_or_ge m hpr).resolve_right
      (not_le.mpr (hs.trans_lt bound))
    exact mem_image_of_mem _ (mem_range.mpr hj)
  have hprod (k : ℕ) : (∏ i ∈ range k, nativePrimeAt i) = pexp k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [prod_range_succ,ih,pexp_step]
  change (∏ p ∈ derivedGeneratorFinset s, p) = pexp m
  rw [he,prod_image inj.injective.injOn,hprod]

theorem first_owner_plog (s : ℕ) :
    plog (primorialUpTo s) = (pulseBank s).card := by
  have hb : pulseBank s = derivedGeneratorFinset s := by
    ext p
    rw [pulseBank,mem_filter,mem_Icc,mem_derivedGeneratorFinset_iff_prime]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
  rw [hb,first_owner_rung]
  exact cut_mark primorialRuler (Nat.zero_le _)

theorem first_owner_flog {s : ℕ} (hs : 1 ≤ s) : flog s.factorial = s := by
  rw [←flexp_eq_factorial]
  exact cut_mark factorialRuler hs

def gammaScale (s x : ℕ) : ℚ := x*(1+gLogQ s)

theorem gamma_scale_unit (s x : ℕ) :
    ((gammaScale s x).num = (x:ℤ) ∧ (gammaScale s x).den = s.factorial) ↔
    x.Coprime (primorialUpTo s) := by
  have e : factorialExec s = s.factorial := by
    induction s with
    | zero => rfl
    | succ n ih => rw [factorialExec,Nat.factorial_succ,ih]
  rw [←factorial_unitCoset_eq_primorial_unitCoset,e]
  constructor
  · rintro ⟨hn,hd⟩
    simpa only [hn,hd,Int.natAbs_natCast] using (gammaScale s x).reduced
  · intro h
    have hs : (0:ℤ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    have hc : (x:ℤ).natAbs.Coprime (s.factorial:ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using h
    rw [gammaScale,reciprocal_mark,flexp_eq_factorial,←mul_div_assoc,mul_one]
    constructor
    · simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hs hc
    · apply Int.ofNat_inj.mp
      simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hs hc

theorem first_owner_clear (s x : ℕ) : x.Coprime (primorialUpTo s) ↔ isZRough s x := by
  rw [above_bank_iff]
  constructor
  · intro h p hp hd
    exact lt_of_not_ge fun he => hp.coprime_iff_not_dvd.mp (h.of_dvd_left hd)
      ((prime_dvd_primorialUpTo_iff hp).mpr he)
  · intro h
    by_contra hn
    obtain ⟨p,hp,hd,hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (h p hp hd).not_ge ((prime_dvd_primorialUpTo_iff hp).mp hc)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
