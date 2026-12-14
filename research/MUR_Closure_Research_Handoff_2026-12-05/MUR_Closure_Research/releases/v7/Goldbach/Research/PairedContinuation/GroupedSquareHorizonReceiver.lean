module

public import Goldbach.Research.PairedContinuation.ConcreteGroupedCofactorLedger
public import Goldbach.Research.PairedContinuation.CanonicalSquareHorizonCapacity

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open PrimePulseGenerator.FTDMPrimeSourceGenerator
  (FTDMPrimeSource UnifiedPrimeCarrier tdmEndpointPulse tdmEndpointPulse_eq_primeIndicator)
open Topologies.CoordinateGridTopology (toGridCoord ofGridCoord_toGridCoord)

noncomputable section

theorem concrete_sources_through_native (q : ℕ) :
    groupedPrimeSourcesThrough q = derivedGeneratorFinset q := by
  ext r
  simp only [groupedPrimeSourcesThrough, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, mem_derivedGeneratorFinset_iff_prime]

theorem concrete_native_earlier_sources (s : PnPlusOneEvolutionStep) :
    earlierPrimeSources s.p_after = derivedGeneratorFinset s.p_next := by
  rw [← concrete_sources_through_native]
  exact grouped_sources_consecutive s.h_lt s.h_adj

theorem concrete_native_sources_step (s : PnPlusOneEvolutionStep) :
    derivedGeneratorFinset s.p_after = insert s.p_after (derivedGeneratorFinset s.p_next) := by
  ext r
  simp only [Finset.mem_insert, mem_derivedGeneratorFinset_iff_prime]
  constructor
  · rintro ⟨hle, hprime⟩
    by_cases heq : r = s.p_after
    · exact Or.inl heq
    · right
      refine ⟨?_, hprime⟩
      by_contra h
      exact s.h_adj r (lt_of_not_ge h) (lt_of_le_of_ne hle heq) hprime
  · rintro (rfl | ⟨hle, hprime⟩)
    · exact ⟨le_rfl, s.hp_after⟩
    · exact ⟨hle.trans s.h_lt.le, hprime⟩

/-- The checked admission theorem specializes to the actual native next-prime step. -/
theorem concrete_native_grouped_cap_step (s : PnPlusOneEvolutionStep)
    (M p : ℕ) (B : Finset ℕ) :
    concreteGroupedRowCap M p (derivedGeneratorFinset s.p_after) +
      (groupedAdmissionFloor (concreteProperCredit M p s.p_after)
        (earlierPrimeSources s.p_after) B (fun t k => t ∣ 2 * M - p * k) -
        ((admittedCreditResidual (concreteJointCofactors M p) (concreteProperCredit M p)
          (derivedGeneratorFinset s.p_next)).card - concreteInheritedRowCap M p)) ≤
      concreteGroupedRowCap M p (derivedGeneratorFinset s.p_next) := by
  rw [concrete_native_sources_step s]
  have hcredit : concreteProperCredit M p =
      physicalProperCredit (concreteJointCofactors M p) (2 * M) p := rfl
  simpa only [concreteGroupedRowCap, hcredit,
    concrete_sources_through_native] using
    physical_grouped_cap_step (concreteJointCofactors M p) (2 * M) p
      (concreteInheritedRowCap M p) s.p_next s.p_after B s.h_lt s.h_adj

/-- Terminal grouped capacity plus the final source capacity is a physical receiver. -/
theorem concrete_grouped_square_horizon_prime_pair
    (M : ℕ) (hM : 26 ≤ M) (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime)
    (hmargin : concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) Q +
      guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  let q := canonicalSquareHorizonPrime M
  let D := concretePromotionDonors M q
  have hD : D ⊆ purePrimeWindow M (2 * M - 3) := Finset.sdiff_subset
  have hfloor := concrete_promotion_supply_floor (q := q) (by linarith : 6 ≤ M) Q hQ
  have hcapacity : guardedLastSourcePrimeCapacity M q < D.card := by
    dsimp only [q, D] at *
    linarith
  obtain ⟨g, hgD, hprime⟩ := canonicalSquareHorizon_exists_prime_complement_of_capacity M D hM hD
    (fun g hg => concrete_promotion_proper_clear (by linarith : 3 ≤ M) hg) hcapacity
  have hg := hD hgD
  obtain ⟨hgprime, hgE, hlo, hhi⟩ := concrete_upper_reflection_bounds (by linarith : 3 ≤ M) hg
  have hM1 := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  exact ⟨2 * M - g, g, hprime, hgprime, Nat.sub_add_cancel hgE, hlo,
    by linarith, (mem_purePrimeWindow.mp hg).1⟩

/-- Finite grouped gains reduce the inherited budget before the final source comparison. -/
theorem concrete_grouped_path_square_horizon_prime_pair
    (M : ℕ) (hM : 26 ≤ M) (Q : Finset ℕ) (path : List (ℕ × Finset ℕ))
    (hQ : ∀ r ∈ Q, r.Prime) (hpath : ∀ z ∈ path, z.1.Prime)
    (hgain : concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) Q +
      guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
        (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
          concreteGroupedPathGain M (canonicalSquareHorizonPrime M) Q path) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_grouped_square_horizon_prime_pair M hM (groupedPathBank Q path)
    (concrete_grouped_path_bank_primes Q path hQ hpath)
  have ht := concrete_grouped_path_telescope M (canonicalSquareHorizonPrime M) Q path
  linarith

/-- The same witness is on the frozen pure PA--PA carrier. -/
theorem concrete_grouped_path_pure_winner
    (M : ℕ) (hM : 26 ≤ M) (Q : Finset ℕ) (path : List (ℕ × Finset ℕ))
    (hQ : ∀ r ∈ Q, r.Prime) (hpath : ∀ z ∈ path, z.1.Prime)
    (hgain : concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) Q +
      guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
        (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
          concreteGroupedPathGain M (canonicalSquareHorizonPrime M) Q path) :
    ∃ a ∈ purePAWinners (2 * M), a < M := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, _⟩ :=
    concrete_grouped_path_square_horizon_prime_pair M hM Q path hQ hpath hgain
  refine ⟨a, Finset.mem_filter.mpr ⟨?_, ?_⟩, haM⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨ha3, ?_⟩, hap⟩
    rw [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)]
    exact haM.le
  · have haE : a ≤ 2 * M := by linarith
    have hbal := Nat.sub_add_cancel haE
    have href : 2 * M - a = g := by linarith
    simpa only [href] using hgp

/-- Physical prime endpoints are encoded on the native coordinate grid with both pulses on. -/
theorem concrete_grouped_path_native_ftdm_pair
    (A M : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M) (Q : Finset ℕ)
    (path : List (ℕ × Finset ℕ)) (hQ : ∀ r ∈ Q, r.Prime)
    (hpath : ∀ z ∈ path, z.1.Prime)
    (hgain : concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) Q +
      guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
        (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
          concreteGroupedPathGain M (canonicalSquareHorizonPrime M) Q path) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧
          tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, hMg⟩ :=
    concrete_grouped_path_square_horizon_prime_pair M hM Q path hQ hpath hgain
  let L : FTDMPrimeSource A :=
    ⟨a, toGridCoord A hA a, ofGridCoord_toGridCoord hA a, hap⟩
  let R : FTDMPrimeSource A :=
    ⟨g, toGridCoord A hA g, ofGridCoord_toGridCoord hA g, hgp⟩
  refine ⟨L, R, hsum, ha3, haM, hMg, ?_, ?_⟩
  · have haE : a ≤ 2 * M := by linarith
    have hsq := haE.trans_lt (Nat.lt_succ_sqrt (2 * M))
    change tdmEndpointPulse (2 * M).sqrt a = 1
    rw [tdmEndpointPulse_eq_primeIndicator hap.two_le hsq]
    exact ite_eq_left (show a ∈ UnifiedPrimeCarrier from hap)
  · have hgE : g ≤ 2 * M := by linarith
    have hsq := hgE.trans_lt (Nat.lt_succ_sqrt (2 * M))
    change tdmEndpointPulse (2 * M).sqrt g = 1
    rw [tdmEndpointPulse_eq_primeIndicator hgp.two_le hsq]
    exact ite_eq_left (show g ∈ UnifiedPrimeCarrier from hgp)

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
