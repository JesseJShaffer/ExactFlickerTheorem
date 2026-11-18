---
title: "5UP Track F ESR5 — Lean Theorem Catalog"
date: "2026-10-13"
version: "0.5.0"
status: "Staged source and host audit targets"
documentation_language: "Neutral, affirmative, exact hypotheses"
---

# ESR5 — Refined Capacity Integration

## 1. Native receiving context

Accepted ESR4: 48 new parameterized Lean theorem reports, cumulative accepted inventory 1,245. ESR5 contains 28 new proof targets with cumulative target **1,273**. Its staged source imports accepted ESR4, the installed Track F bounded capacity integration, and ES12C6 native demand construction. Source and proof declarations remain scoped to their exact carrier and hypothesis domains.

## 2. Exact ESR5 accounting model

Let `A_r` be accepted `ESBoundedOwnerMultipliers M N D r S`. Let `P_r` be the filtered subset having an upper-endpoint match in `pairStageCovered M CL CU J`. Let `C` be that ESR4 distinct-radius set, `I` its ray-prime incidence set and `X` its exact excess. ESR5 defines

`refinedStageCost = min(ESBoundedStageCost, min(card P_r, card C))`

`card C = card I - X`

`refinedCapacity = sum_(r in freshTailWindowGPFStages) refinedStageCost`.

The source-placement interface `SourceStageCertificate` supplies an admitted multiplier for each actual ordered prime source. The separate `RadiusStageCertificate` supplies its physical lower-endpoint radius. `AllStageCertificates` supplies both at every active prime stage. These certificates give the link between the distinct physical accounting and the accepted native prime-source population.

The refined cost retains the accepted resonance cap and assigns incremental effective credit by the exact difference between the accepted ES capped cost and the refined capped cost.

## 3. Range labels and methods

Every ESR5 theorem below is a universally quantified Lean proof **target**, over the displayed natural-number and finite-set parameters and hypotheses. Its acceptance status becomes a universal kernel theorem when the receiving host compiles the source with the designated foundation audit. The independently accepted ESR4 incidence identity already holds universally.

## Stage-incidence and multiplier realization

### `covered_card_eq_raw_sub_excess`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem covered_card_eq_raw_sub_excess (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card =
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Proof method:** Apply ESR4 pairStage_balance; natural-number subtraction yields the exact covered count.

### `mem_placedOwnerMultipliers_iff`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem mem_placedOwnerMultipliers_iff {M N D r q : ℕ}
    {S CL CU J : Finset ℕ} :
    q ∈ placedOwnerMultipliers M N D r S CL CU J ↔
      q ∈ ESBoundedOwnerMultipliers M N D r S ∧
        ∃ R ∈ pairStageCovered M CL CU J,
          upperEndpoint M R = q * r
```

**Proof method:** Expand the finite filter defining placed multiplier membership.

### `placedOwner_subset_accepted`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem placedOwner_subset_accepted (M N D r : ℕ) (S CL CU J : Finset ℕ) :
    placedOwnerMultipliers M N D r S CL CU J ⊆
      ESBoundedOwnerMultipliers M N D r S
```

**Proof method:** Finite filter inclusion in the accepted ESBoundedOwnerMultipliers.

### `placedOwner_card_le_accepted`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem placedOwner_card_le_accepted (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    (placedOwnerMultipliers M N D r S CL CU J).card ≤
      (ESBoundedOwnerMultipliers M N D r S).card
```

**Proof method:** Finset.card_le_card over the exact subset.

### `placedOwner_mono`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem placedOwner_mono {M N D r : ℕ}
    {S CL CU DL DU J K : Finset ℕ}
    (hCL : CL ⊆ DL) (hCU : CU ⊆ DU) (hJK : J ⊆ K) :
    placedOwnerMultipliers M N D r S CL CU J ⊆
      placedOwnerMultipliers M N D r S DL DU K
```

**Proof method:** ESR3 pairRadii_mono, ESR4 stageCovered_mono, then finite-filter membership.

### `placedOwner_card_mono`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem placedOwner_card_mono {M N D r : ℕ}
    {S CL CU DL DU J K : Finset ℕ}
    (hCL : CL ⊆ DL) (hCU : CU ⊆ DU) (hJK : J ⊆ K) :
    (placedOwnerMultipliers M N D r S CL CU J).card ≤
      (placedOwnerMultipliers M N D r S DL DU K).card
```

**Proof method:** Finite-cardinality monotonicity under endpoint family and stage-horizon inclusion.

## Placement certificates and distinct physical transport

### `sourceCertificate_of_image`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem sourceCertificate_of_image (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (h : orderedPrimeCofactorSources M N r ⊆
      (placedOwnerMultipliers M N D r S CL CU J).image
        (fun q => 2 * M - q * r)) :
    SourceStageCertificate M N D r S CL CU J
```

**Proof method:** Extract an image representative from Finset.mem_image.

### `sourceCertificate_of_placed_accepted_owners`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem sourceCertificate_of_placed_accepted_owners
    (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hPlace : ∀ q ∈ ESBoundedOwnerMultipliers M N D r S,
      (2*M-q*r) ∈ orderedPrimeCofactorSources M N r →
        ∃ R ∈ pairStageCovered M CL CU J,
          upperEndpoint M R = q*r) :
    SourceStageCertificate M N D r S CL CU J
```

**Proof method:** Transport each accepted ES ordered source representative into the independently certified physical stage placement.

### `radiusCertificate_of_endpoint_placement`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem radiusCertificate_of_endpoint_placement (M N r : ℕ)
    (CL CU J : Finset ℕ)
    (h : ∀ p ∈ orderedPrimeCofactorSources M N r,
      ∃ R ∈ pairStageCovered M CL CU J, lowerEndpoint M R = p) :
    RadiusStageCertificate M N r CL CU J
```

**Proof method:** Supply lower-endpoint membership by the exact Finset.image witness.

### `placedOwner_reflection_injOn`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem placedOwner_reflection_injOn (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    Set.InjOn (fun q : ℕ => 2*M-q*r)
      (placedOwnerMultipliers M N D r S CL CU J : Set ℕ)
```

**Proof method:** Restrict accepted ES bounded reflection injectivity to the placed multiplier subset.

### `source_card_le_placed_owner`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem source_card_le_placed_owner (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (h : SourceStageCertificate M N D r S CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (placedOwnerMultipliers M N D r S CL CU J).card
```

**Proof method:** Source-image inclusion and injective image cardinality.

### `source_card_le_stage_covered`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem source_card_le_stage_covered (M N r : ℕ) (CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (h : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (pairStageCovered M CL CU J).card
```

**Proof method:** ESR3 lower-endpoint injection on ESR4 stage-covered radii; image cardinality.

### `source_card_le_raw_sub_excess`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem source_card_le_raw_sub_excess (M N r : ℕ) (CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (h : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Proof method:** Compose the source-to-covered bound with ESR4 exact incidence/excess subtraction.

## Refined stage cost and capped bounds

### `refinedStageCost_le_ESBounded`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedStageCost_le_ESBounded (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤ ESBoundedStageCost M N D r S
```

**Proof method:** Minimum bound inherits the accepted ES resonance cap.

### `refinedStageCost_le_placed`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedStageCost_le_placed (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (placedOwnerMultipliers M N D r S CL CU J).card
```

**Proof method:** The nested minimum is bounded by the placed multiplier population.

### `refinedStageCost_le_covered`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedStageCost_le_covered (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (pairStageCovered M CL CU J).card
```

**Proof method:** The nested minimum is bounded by the ESR4 distinct covered-radius population.

### `refinedStageCost_le_raw_sub_excess`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedStageCost_le_raw_sub_excess (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Proof method:** Replace ESR4 covered-radius count by raw incidence count minus exact excess.

### `refinedStageCost_le_factor`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedStageCost_le_factor (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤ factorCappedStageCost M N D r S
```

**Proof method:** Compose ESR5 stage monotonicity with accepted ES factor-stage comparison.

### `source_card_le_refinedStageCost`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem source_card_le_refinedStageCost (M N D r : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hr : r ∈ freshTailWindowGPFStages M N)
    (hSource : SourceStageCertificate M N D r S CL CU J)
    (hRadius : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      refinedStageCost M N D r S CL CU J
```

**Proof method:** Use both physical source certificates and the accepted resonant source cap; form their minimum.

## Global capacity and native prime-source demand

### `refinedCapacity_le_ESBounded`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedCapacity_le_ESBounded (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J ≤ ESBoundedCapacity M N D S
```

**Proof method:** Finite sum of stagewise cost comparisons on freshTailWindowGPFStages.

### `refinedCapacity_le_factor`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedCapacity_le_factor (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J ≤ factorCappedCapacity M N D S
```

**Proof method:** Compose ESR5-to-ES capacity bound with the accepted factor-capped comparison.

### `fresh_tail_card_le_refinedCapacity`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem fresh_tail_card_le_refinedCapacity (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J) :
    (freshTailBlocked M N).card ≤ refinedCapacity M N D S CL CU J
```

**Proof method:** Use the accepted exact GPF source partition and sum the certified stage costs.

### `refinedCapacity_add_credit`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedCapacity_add_credit (M N D : ℕ) (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J +
      refinedEffectiveCredit M N D S CL CU J = ESBoundedCapacity M N D S
```

**Proof method:** Truncated-subtraction exact balance under cap monotonicity.

### `refinedCapacity_add_total_effective_credit`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedCapacity_add_total_effective_credit (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J +
      (factorEffectiveCredit M N D S +
        ESActivationEffectiveCredit M N D S +
          refinedEffectiveCredit M N D S CL CU J) =
      resonanceCappedCapacity M N D
```

**Proof method:** Compose the accepted factor and ES activation credits with ESR5 incremental capped credit.

### `refinedCapacity_native_lower_improves`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem refinedCapacity_native_lower_improves (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    es12c6Demand M N - ESBoundedCapacity M N D S ≤
      es12c6Demand M N - refinedCapacity M N D S CL CU J
```

**Proof method:** Antitonicity of truncated subtraction with a smaller capacity.

### `goldbach_card_lower_of_refined_capacity`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem goldbach_card_lower_of_refined_capacity (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J) :
    es12c6Demand M N - refinedCapacity M N D S CL CU J ≤
      (UnitProgression.goldbachSet M).card
```

**Proof method:** Accepted ES12C6 demand estimate and ESR5 certified fresh-tail capacity enter goldbach_card_lower_of_baseSafe_estimates.

### `goldbach_of_refined_capacity_gap`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem goldbach_of_refined_capacity_gap (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J)
    (hGap : refinedCapacity M N D S CL CU J < es12c6Demand M N) :
    (UnitProgression.goldbachSet M).Nonempty
```

**Proof method:** Positive cardinality follows from strict certified demand/capacity gap.

### `goldbach_of_refined_credit_gap`

**Scope:** Universal over displayed parameters under the exact Lean hypotheses; receiving-host verification target.

```lean
theorem goldbach_of_refined_credit_gap (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J)
    (hGap : resonanceCappedCapacity M N D < es12c6Demand M N +
      factorEffectiveCredit M N D S +
      ESActivationEffectiveCredit M N D S +
      refinedEffectiveCredit M N D S CL CU J) :
    (UnitProgression.goldbachSet M).Nonempty
```

**Proof method:** Transform the accepted resonance-capped budget using exact effective-credit identity.

## 4. Conditional demand/capacity gate

For `3 ≤ M`, `2 ≤ N`, `D ≤ N`, `N^2 ≤ 2*M`, `2*M < (N+1)^3`, and the typed `AllStageCertificates`, the ESR5 receiving theorem targets the exact inequality

`es12c6Demand M N - refinedCapacity M N D S CL CU J ≤ (UnitProgression.goldbachSet M).card`.

The strict capacity gap hypothesis supplies an admitted positive witness through the cardinality-to-nonempty interface. The arithmetic consequences apply whenever the displayed source-placement and window hypotheses are certified.

## 5. Relationship to the 5UP program

- **ESR1:** canonical support/exponent allocations and distinct native carriers.
- **ESR2:** activation, normalized signatures, native depth, and bounded exact integer families.
- **ESR3:** distinct reflected radius placement and GPF-rooted physical source families.
- **ESR4:** proper-prime incidence keys and exact redundancy excess over any finite physical carrier and stage horizon.
- **ESR5:** matched source/physical placement certificates, capped cost refinement, and ES12C6 demand/capacity interfaces.

## 6. Verification and deployment state

Current delivery is a source, pinned parent inventory, deterministic arithmetic controls, and a receiving-host compile/audit runner. Source-level integrity and arithmetic fixtures are evaluated separately from the receiving Lean proof reports. The source preserves the prior approved Lean/Mathlib foundation vocabulary with proof bodies authored using ordinary Lean tactics and theorem applications. The receiving audit enforces the approved foundation set and proof-source checks.

The receiving-host result directory contains stage logs, `.olean` hashes and a machine-readable ESR5 summary. The runner preserves existing active Lake and source configuration and uses the established six-core, 15 GB PSS and 20-minute limits.

