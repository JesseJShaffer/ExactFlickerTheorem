module

public import Goldbach.Research.PairedContinuation.GroupedCreditAdmission
public import Goldbach.Research.PairedContinuation.PureDiscreteFrameRatchetAndRatEnergy
public import Goldbach.Research.PairedContinuation.GrowingFullWaveKorialObstruction
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit

open ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator (UnifiedPrimeCarrier)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (waveGridFinset)

local instance : DecidablePred (fun p => p ∈ UnifiedPrimeCarrier) := fun p => by
  change Decidable (Nat.Prime p)
  infer_instance

theorem unified_prime_membership (p : ℕ) : p ∈ UnifiedPrimeCarrier ↔ p.Prime := Iff.rfl

theorem prime_window_unified (L U : ℕ) :
    purePrimeWindow L U = (Finset.Ioc L U).filter (fun p => p ∈ UnifiedPrimeCarrier) := by
  ext p
  rw [mem_purePrimeWindow, Finset.mem_filter, Finset.mem_Ioc, unified_prime_membership]
  exact ⟨fun ⟨hL, hU, hp⟩ => ⟨⟨hL, hU⟩, hp⟩,
    fun ⟨⟨hL, hU⟩, hp⟩ => ⟨hL, hU, hp⟩⟩

theorem upper_bank_unified (A M : ℕ) (hM : 3 ≤ M) :
    murUpperPrimeBank A M hM =
      (Finset.Ioc M (2 * M - 3)).filter (fun p => p ∈ UnifiedPrimeCarrier) :=
  prime_window_unified M (2 * M - 3)

theorem lower_carrier_unified (E : ℕ) :
    pureLowerPrimeCarrier E =
      (Finset.Icc 3 (E / 2)).filter (fun p => p ∈ UnifiedPrimeCarrier) := rfl

theorem paired_winners_unified (E : ℕ) :
    purePAWinners E = ((Finset.Icc 3 (E / 2)).filter
      (fun p => p ∈ UnifiedPrimeCarrier)).filter (fun p => E - p ∈ UnifiedPrimeCarrier) := rfl

theorem full_wave_native (W q : ℕ) : discreteWave W q = waveGridFinset W q := rfl

theorem earlier_sources_native (r : ℕ) (hr : 0 < r) :
    earlierPrimeSources r = derivedGeneratorFinset (r - 1) := by
  ext t
  rw [mem_derivedGeneratorFinset_iff_prime]
  simp only [earlierPrimeSources, Finset.mem_filter, Finset.mem_range]
  have hpred := Nat.sub_add_cancel hr
  constructor
  · rintro ⟨ht, hp⟩
    exact ⟨by linarith, hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨by linarith, hp⟩

theorem sources_through_native (q : ℕ) :
    groupedPrimeSourcesThrough q = derivedGeneratorFinset q := by
  ext t
  rw [mem_derivedGeneratorFinset_iff_prime]
  simp only [groupedPrimeSourcesThrough, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem actual_stage_earlier_sources (s : PnPlusOneEvolutionStep) :
    earlierPrimeSources s.p_after = derivedGeneratorFinset s.p_next := by
  rw [grouped_sources_consecutive s.h_lt s.h_adj, sources_through_native]

theorem actual_stage_grouped_cap (s : PnPlusOneEvolutionStep)
    (J : Finset ℕ) (E p b : ℕ) (B : Finset ℕ) :
    admittedCreditCap J (physicalProperCredit J E p) b
        (insert s.p_after (derivedGeneratorFinset s.p_next)) +
      (groupedAdmissionFloor (physicalProperCredit J E p s.p_after)
        (derivedGeneratorFinset s.p_next) B (fun t k => t ∣ E - p * k) -
        ((admittedCreditResidual J (physicalProperCredit J E p)
          (derivedGeneratorFinset s.p_next)).card - b)) ≤
      admittedCreditCap J (physicalProperCredit J E p) b
        (derivedGeneratorFinset s.p_next) := by
  have h := physical_grouped_cap_step J E p b s.p_next s.p_after B s.h_lt s.h_adj
  simpa only [actual_stage_earlier_sources s, sources_through_native] using h

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit

#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.unified_prime_membership
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.prime_window_unified
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.upper_bank_unified
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.lower_carrier_unified
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.paired_winners_unified
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.full_wave_native
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.earlier_sources_native
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.sources_through_native
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.actual_stage_earlier_sources
#print axioms ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeIntegrationAudit.actual_stage_grouped_cap
