module

public import Goldbach.Research.PairedContinuation.PhaseRestrictedFinalCapacity
public import Goldbach.Research.PairedContinuation.JointScreenedObstruction
public import Goldbach.Research.PairedContinuation.ShortWindowGroupedSurvival

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open PrimePulseGenerator.FTDMPrimeSourceGenerator
  (FTDMPrimeSource UnifiedPrimeCarrier tdmEndpointPulse tdmEndpointPulse_eq_primeIndicator)
open Topologies.CoordinateGridTopology (toGridCoord ofGridCoord_toGridCoord)

noncomputable section

/-- A strict terminal screened comparison supplies an actual physical prime pair. -/
theorem concrete_phase_screened_square_horizon_prime_pair
    (M : ℕ) (hM : 26 ≤ M) (Q T : Finset ℕ)
    (hQ : ∀ r ∈ Q, r.Prime) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M)
    (hmargin : concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) Q +
      phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  let q := canonicalSquareHorizonPrime M
  let D := concretePromotionDonors M q
  have hD : D ⊆ purePrimeWindow M (2 * M - 3) := Finset.sdiff_subset
  have hfloor := concrete_promotion_supply_floor (q := q) (by linarith : 6 ≤ M) Q hQ
  have hcapacity : phaseRestrictedFinalCapacity M q T < D.card := by
    dsimp only [q, D] at *
    linarith
  have hfail := canonicalSquareHorizon_failure_card_le_phase M D hM hD
    (fun g hg => concrete_promotion_proper_clear (by linarith : 3 ≤ M) hg) T hT
  have hbalance := Finset.card_filter_add_card_filter_not
    (s := D) (fun g => (2 * M - g).Prime)
  have hsuccess : 0 < (D.filter (fun g => (2 * M - g).Prime)).card := by
    change (D.filter (fun g => ¬ (2 * M - g).Prime)).card ≤ _ at hfail
    linarith
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hsuccess
  obtain ⟨hgD, hprime⟩ := Finset.mem_filter.mp hg
  have hgU := hD hgD
  obtain ⟨hgprime, hgE, hlo, hhi⟩ :=
    concrete_upper_reflection_bounds (by linarith : 3 ≤ M) hgU
  have hM1 := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  exact ⟨2 * M - g, g, hprime, hgprime, Nat.sub_add_cancel hgE, hlo,
    by linarith, (mem_purePrimeWindow.mp hgU).1⟩

/-- Finite lower-wheel corrections reduce the earlier budget before final screening. -/
theorem concrete_short_window_screened_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (L₀ I : ℕ → ℕ → Finset ℕ)
    (D : ℕ → ℕ → ℕ → Finset ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hL₀ : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      L₀ i p ⊆ earlierPrimeSources p)
    (hD : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      ∀ j ∈ I i p, D i p j ⊆ earlierPrimeSources p)
    (hcover : ∀ i < n, ∀ p ∈ concreteEarlierOwners M (canonicalSquareHorizonPrime M),
      ∀ t ∈ earlierPrimeSources p \ L₀ i p, ∃ j ∈ I i p, t ∈ D i p j)
    (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingShortWindowGain M (canonicalSquareHorizonPrime M) seed n B L₀ I D) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_phase_screened_square_horizon_prime_pair M hM
    (growingReflectedBank seed n) T (growingReflectedBank_prime seed n) hT
  have ht := concrete_growing_short_window_telescope M (canonicalSquareHorizonPrime M)
    seed n hseed hseed3 B L₀ I D hB hL₀ hD hcover
  linarith

/-- The retained cutoff is free: singleton omission coverage is already checked. -/
theorem concrete_singleton_short_window_screened_prime_pair
    (M seed n : ℕ) (hM : 26 ≤ M) (hseed : seed.Prime) (hseed3 : 3 ≤ seed)
    (B : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (T : Finset ℕ)
    (hB : ∀ i < n, B i ⊆ growingReflectedBank seed i)
    (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingShortWindowGain M (canonicalSquareHorizonPrime M) seed n B
              (fun i p => retainedLowerWheel p (z i p))
              (fun i p => omittedLowerWheel p (z i p)) (fun _ _ j => {j})) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_phase_screened_square_horizon_prime_pair M hM
    (growingReflectedBank seed n) T (growingReflectedBank_prime seed n) hT
  have ht := concrete_growing_singleton_short_telescope M (canonicalSquareHorizonPrime M)
    seed n hseed hseed3 B z hB
  linarith

/-- Every earlier guarded/refined strict comparison remains sufficient for this comparison. -/
theorem screened_short_window_margin_of_v8_refined
    (M seed n : ℕ) (hM : 26 ≤ M) (B : ℕ → Finset ℕ)
    (L₀ I : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → Finset ℕ) (T : Finset ℕ)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
        guardedLastSourcePrimeCapacity M (canonicalSquareHorizonPrime M) <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            concreteGrowingRefinedGain M (canonicalSquareHorizonPrime M) seed n B) :
    concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (growingReflectedBank seed 0) +
      phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
        (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
          concreteGrowingShortWindowGain M (canonicalSquareHorizonPrime M) seed n B L₀ I D := by
  have hq := (canonicalSquareHorizonPrime_spec M hM).1.pos
  have hk := phaseRestrictedFinalCapacity_le_guarded M (canonicalSquareHorizonPrime M) hq T
  have hg := concreteGrowingRefinedGain_le_shortWindow M (canonicalSquareHorizonPrime M)
    seed n B L₀ I D
  linarith

/-- Raising a common screen supplies exactly the removed joint remainder as gain. -/
theorem concrete_joint_removed_screen_prime_pair
    (M u v : ℕ) (hM : 26 ≤ M) (hqu : canonicalSquareHorizonPrime M ≤ u)
    (huv : u ≤ v) (hvM : v ≤ M)
    (hmargin :
      concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u) +
        phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) (derivedGeneratorFinset u) <
          (Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) +
            ((jointScreenedObstruction M (canonicalSquareHorizonPrime M) u).card -
              (jointScreenedObstruction M (canonicalSquareHorizonPrime M) v).card)) :
    ∃ a g : ℕ, a.Prime ∧ g.Prime ∧ a + g = 2 * M ∧ 3 ≤ a ∧ a < M ∧ M < g := by
  apply concrete_phase_screened_square_horizon_prime_pair M hM
    (derivedGeneratorFinset v) (derivedGeneratorFinset v)
    (fun r hr => (mem_derivedGeneratorFinset_iff_prime.mp hr).2) (bounded_native_screen M v hvM)
  have hdrop := canonical_joint_exact_budget_drop M u v hM hqu huv hvM
  dsimp only at hdrop
  linarith

/-- The supplied physical endpoints belong to the native pure PA--PA winner carrier. -/
theorem physical_prime_pair_pure_winner {M a g : ℕ}
    (hap : a.Prime) (hgp : g.Prime) (hsum : a + g = 2 * M)
    (ha3 : 3 ≤ a) (haM : a < M) : a ∈ purePAWinners (2 * M) := by
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨ha3, ?_⟩, hap⟩
    rw [Nat.mul_div_cancel_left M (by norm_num : 0 < 2)]
    exact haM.le
  · have haE : a ≤ 2 * M := by linarith
    have hbal := Nat.sub_add_cancel haE
    have href : 2 * M - a = g := by linarith
    simpa only [href] using hgp

/-- Any physical pair produced above has checked native grid coordinates and both pulses on. -/
theorem physical_prime_pair_native_ftdm {M a g : ℕ}
    (A : ℕ) (hA : 1 ≤ A) (hap : a.Prime) (hgp : g.Prime)
    (hsum : a + g = 2 * M) (ha3 : 3 ≤ a) (haM : a < M) (hMg : M < g) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧
          tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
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

/-- The screened terminal receiver reaches native FTDM endpoints under its explicit margin. -/
theorem concrete_phase_screened_native_ftdm_pair
    (A M : ℕ) (hA : 1 ≤ A) (hM : 26 ≤ M) (Q T : Finset ℕ)
    (hQ : ∀ r ∈ Q, r.Prime) (hT : ∀ t ∈ T, t.Prime ∧ t ≤ M)
    (hmargin : concreteEarlierGroupedCap M (canonicalSquareHorizonPrime M) Q +
      phaseRestrictedFinalCapacity M (canonicalSquareHorizonPrime M) T <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ L R : FTDMPrimeSource A,
      L.p + R.p = 2 * M ∧ 3 ≤ L.p ∧ L.p < M ∧ M < R.p ∧
        tdmEndpointPulse (2 * M).sqrt L.p = 1 ∧
          tdmEndpointPulse (2 * M).sqrt R.p = 1 := by
  obtain ⟨a, g, hap, hgp, hsum, ha3, haM, hMg⟩ :=
    concrete_phase_screened_square_horizon_prime_pair M hM Q T hQ hT hmargin
  exact physical_prime_pair_native_ftdm A hA hap hgp hsum ha3 haM hMg

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
