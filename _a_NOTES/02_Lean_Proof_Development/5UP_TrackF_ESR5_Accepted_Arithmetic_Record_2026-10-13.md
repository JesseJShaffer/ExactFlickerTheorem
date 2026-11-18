---
layout: "arithmetic_acceptance_record"
project: "5UP / Track F / Exact Species"
title: "ESR5 — Accepted Refined Capacity Integration"
date: "2026-10-13"
timezone: "America/Phoenix"
package: "5UP_TrackF_ESR5_v0_5_1"
host_receipt: "20261014T052146245929Z"
status: "Accepted staged Lean kernel and consumer"
documentation_style: "Neutral affirmative, exact hypotheses and bounds"
---

# ESR5 — Accepted Arithmetic Theorems, Methods, and Kernel Evidence

## 1. Receiving-kernel acceptance

The receiving host `~/Fork/FiberSpaceCombined` accepted `TrackF_ES_RefinedCapacityIntegration.lean` under `leanprover/lean4:v4.35.0-rc3` in the isolated staging import layer. The downstream `ESR5_consumer` compiled successfully. The receipt identifies the accepted package as `5UP_TrackF_ESR5_v0_5_1`, recorded at UTC `2026-10-14T05:21:46.245929Z` (the local research date is October 13, 2026 in America/Phoenix).

**Universal arithmetic — to infinity:** All 28 ESR5 theorem declarations quantify over arbitrary natural-number and finite-set parameters and hold for every choice satisfying the Lean statement’s displayed hypotheses. The stage capacity inequalities and effective-credit identities have their particular parameter scopes; the source-count, fresh-tail, and Goldbach-cardinality theorems additionally carry their explicitly quantified certificate and cube-window hypotheses.

**Bounded empirical arithmetic:** The independent deterministic arithmetic fixture was executed for every relevant odd physical midpoint radius in the range `3 ≤ M ≤ 500`, totaling **62,250 radius instances**. Its evidence is recorded separately from the accepted parameterized Lean proofs.

**Staged custody:** The source package and parent compilation artifacts are pinned by SHA-256. The receiving project toolchain, Lake manifest, and Lake configuration hashes match before and after the staged compilation.

## 2. Host receipt verification

| Verified field | Receipt result |
|---|---|
| Receipt ZIP | `20261014T052146245929Z.zip` |
| ESR5 stage | `TrackF_ES_RefinedCapacityIntegration`, exit 0 |
| Downstream consumer | `ESR5_consumer`, exit 0 |
| Stages successfully completed | **17 / 17** |
| ESR1–ESR4 parent foundation reports in this run | **203** (`49 + 28 + 17 + 61 + 48`) |
| New ESR5 foundation reports | **28 / 28** |
| All staged foundation reports in this run | **231** |
| Previously accepted cumulative inventory | **1,245 ordered reports** |
| Cumulative accepted inventory through ESR5 | **1,273 ordered reports** |
| ESR5 approved logical foundations | `propext`, `choice`, `Quot.sound` |
| ESR5 theorem names / declared order | **28 / 28**, exact match |
| Source SHA-256 checks | **6 / 6**, exact matches |
| Compiled `.olean` SHA-256 checks | **6 / 6**, exact matches |
| Receiving source/configuration hashes | Before/after match |
| Total of recorded stage durations | **190.943 seconds** |
| Peak observed process-group PSS | **6,965,320,704 bytes** (approximately 6.97 GB decimal) |
| CPU affinity | 6 cores, indices 0–5 |
| Lean threads per heavy stage | 2 |
| Memory panic threshold | 15,000,000,000 bytes |
| Whole-run deadline | 1,200 seconds |

**Audit method:** The 28 theorem declarations were compared in source order with both the package theorem inventory and the `#print axioms` reports recorded by the receiving host. Every report lists precisely the approved logical foundation set. The SHA-256 hashes of each parent and ESR5 source were recomputed from the package; the six `.olean` digests were recomputed directly from the uploaded acceptance ZIP.

## 3. Exact mathematical objects

Let `M,N,D,r : ℕ` denote the midpoint, native window stage, bounded owner depth, and prime-root/GPF stage. Let `S,CL,CU,J : Finset ℕ` be the admitted multiplier, lower endpoint, upper endpoint, and proper-prime horizon families.

### 3.1 ESR4 radius and excess integration

Write `B = pairStageCovered M CL CU J`, `I = pairStageIncidences M CL CU J`, and `X = pairStageExcess M CL CU J`. The accepted ESR4 balance yields, for every admissible parameter selection:

\[|B|=|I|-X,\qquad |I|=|B|+X.\]

ESR5 theorem `covered_card_eq_raw_sub_excess` transports this identity directly into the receiving refined-capacity interface.

### 3.2 Placed native owner multipliers

For each root stage `r`, define:

\[P_r=\left\{q\in\operatorname{ESBoundedOwnerMultipliers}(M,N,D,r,S):\exists R\in B,\; M+R=qr\right\}.\]

The accepted Lean definition is `placedOwnerMultipliers`. The source proves membership equivalence, inclusion in the accepted bounded-owner family, finite cardinality comparison, and monotonicity under enlarging `CL`, `CU`, and `J`. Reflection injectivity carries distinct multiplier representatives to distinct source values.

### 3.3 Native source and radius placement certificates

`SourceStageCertificate M N D r S CL CU J` supplies every actual `p ∈ orderedPrimeCofactorSources M N r` with a multiplier `q ∈ P_r` satisfying `2*M-q*r=p`.

`RadiusStageCertificate M N r CL CU J` supplies every such actual `p` as a lower endpoint `M-R` of a radius `R ∈ B`.

`AllStageCertificates M N D S CL CU J` supplies both certificates for each `r ∈ freshTailWindowGPFStages M N`. The Lean theorems construct these certificates from direct finite-set images and explicit endpoint-placement hypotheses, and use them to bound actual source cardinalities by distinct placed-owner and covered-radius cardinalities.

### 3.4 Exact refined stage cost and total capacity

With `C_r^{ES} = ESBoundedStageCost M N D r S`, ESR5 defines:

\[\boxed{C_r^{(5)}=\min\bigl(C_r^{ES},\ |P_r|,\ |B|\bigr).}\]

Equivalently, in accepted Lean syntax:

```lean
noncomputable def refinedStageCost (M N D r : ℕ)
    (S CL CU J : Finset ℕ) : ℕ :=
  min (ESBoundedStageCost M N D r S)
    (min (placedOwnerMultipliers M N D r S CL CU J).card
      (pairStageCovered M CL CU J).card)
```

The total capacity is the stage sum

\[C^{(5)}=\sum_{r\in\operatorname{freshTailWindowGPFStages}(M,N)} C_r^{(5)}.\]

The accepted stage and sum inequalities give `refinedStageCost ≤ ESBoundedStageCost`, `refinedCapacity ≤ ESBoundedCapacity`, and `refinedCapacity ≤ factorCappedCapacity` for all parameter choices. The source-placement and radius-placement certificates establish `card(orderedPrimeCofactorSources) ≤ refinedStageCost` at each certified active stage.

### 3.5 Exact effective-credit identity

Define the incremental refined effective credit by

\[E^{(5)}=\operatorname{ESBoundedCapacity}-C^{(5)}.\]

The accepted universal exact identities are

\[C^{(5)}+E^{(5)}=\operatorname{ESBoundedCapacity},\]

\[\boxed{C^{(5)}+E^{\rm factor}+E^{\rm activation}+E^{(5)}=\operatorname{resonanceCappedCapacity}.}\]

These identities preserve the existing factor, activation, and resonance budget in the refined accounting.

## 4. Conditional demand and positive Goldbach-set theorems

The receiving Lean theorems specify the following hypotheses:

- `3 ≤ M`, `2 ≤ N`, `N^2 ≤ 2*M`, `D ≤ N`, and `2*M < (N+1)^3`.
- `AllStageCertificates M N D S CL CU J` for the particular finite input families.

Under these hypotheses, the accepted universal cardinality inequality is

\[\boxed{\operatorname{es12c6Demand}(M,N)-C^{(5)}\le |\operatorname{goldbachSet}(M)|.}\]

The additional strict-gap certificate

\[C^{(5)}<\operatorname{es12c6Demand}(M,N)\]

yields `(UnitProgression.goldbachSet M).Nonempty`. A second accepted theorem supplies this same conclusion from the resonance-cap inequality

\[\operatorname{resonanceCappedCapacity}(M,N,D)<\operatorname{es12c6Demand}(M,N)+E^{\rm factor}+E^{\rm activation}+E^{(5)}.\]

**Universal arithmetic scope:** The quantified implications hold for every admissible tuple of natural-number parameters and finite families, including arbitrary magnitudes. Their displayed source/radius certificate, window, and strict-gap requirements determine the exact receiving theorem domains.

**Proof methods:** the ES12C6 native demand lower bound, accepted fresh-tail cofactor partition, stagewise `Finset.sum_le_sum`, ESR3 lower-endpoint injectivity, ESR4 incidence–excess exactness, and natural-number `omega` arithmetic combine to derive the lower bound and nonempty conclusion.

## 5. Independently reproduced finite arithmetic controls

An independent rerun of `tests/test_esr5_arithmetic.py --midpoint-max 500` completed successfully using the supplied package implementation. The script evaluates actual odd reflected endpoint pairs, proper divisors, the semiprime-upper/prime-lower placement fixture, exact incidence/excess counts, and certified cardinality inequalities in its stated finite scope.

| Fixture measure | Exact count |
|---|---:|
| Midpoint range | `3 ≤ M ≤ 500` |
| Physical radius instances | **62,250** |
| Prime-lower / semiprime-upper instances | **10,515** |
| GPF stage cases | **8,942** |
| Certified fixture instances | **10,515** |
| Resonant capped stage cases | **175** |
| Maximum distinct source count in one tested stage | **4** |
| Distinct proper-prime incidence keys (sum across shells) | **150,470** |
| Covered physical radii (sum across shells) | **54,029** |
| Excess proper-prime incidence counts | **96,441** |

The exact arithmetic verification satisfies `150,470 = 54,029 + 96,441`. The fixture checks the declared source/placement specimen families through its specified finite midpoint range, and the accepted Lean proofs provide the parameterized universal statements under their stated hypotheses.

## 6. Accepted theorem registry — all 28 Lean statements and methods

The definitions `placedOwnerMultipliers`, `SourceStageCertificate`, `RadiusStageCertificate`, `refinedStageCost`, `refinedCapacity`, `AllStageCertificates`, and `refinedEffectiveCredit` precede the theorem declarations in the source module. Every theorem in the registry compiled in the receiving host and passed its individual approved-foundation report.

### 1. `covered_card_eq_raw_sub_excess`

**Source line:** 23. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem covered_card_eq_raw_sub_excess (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card =
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Proof method:** Rewrite ESR4 `pairStage_balance` and solve the natural-number cardinality subtraction with `omega`.

### 2. `mem_placedOwnerMultipliers_iff`

**Source line:** 37. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem mem_placedOwnerMultipliers_iff {M N D r q : ℕ}
    {S CL CU J : Finset ℕ} :
    q ∈ placedOwnerMultipliers M N D r S CL CU J ↔
      q ∈ ESBoundedOwnerMultipliers M N D r S ∧
        ∃ R ∈ pairStageCovered M CL CU J,
          upperEndpoint M R = q * r
```

**Proof method:** Unfold the placed-owner filter and simplify finite-set filter membership.

### 3. `placedOwner_subset_accepted`

**Source line:** 45. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem placedOwner_subset_accepted (M N D r : ℕ) (S CL CU J : Finset ℕ) :
    placedOwnerMultipliers M N D r S CL CU J ⊆
      ESBoundedOwnerMultipliers M N D r S
```

**Proof method:** Project the accepted-owner conjunct from the placed-owner membership equivalence.

### 4. `placedOwner_card_le_accepted`

**Source line:** 51. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem placedOwner_card_le_accepted (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    (placedOwnerMultipliers M N D r S CL CU J).card ≤
      (ESBoundedOwnerMultipliers M N D r S).card
```

**Proof method:** Apply `Finset.card_le_card` to the proved placed-owner inclusion.

### 5. `placedOwner_mono`

**Source line:** 57. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem placedOwner_mono {M N D r : ℕ}
    {S CL CU DL DU J K : Finset ℕ}
    (hCL : CL ⊆ DL) (hCU : CU ⊆ DU) (hJK : J ⊆ K) :
    placedOwnerMultipliers M N D r S CL CU J ⊆
      placedOwnerMultipliers M N D r S DL DU K
```

**Proof method:** Transport endpoint-family inclusions through ESR3 `pairRadii_mono` and ESR4 `stageCovered_mono`.

### 6. `placedOwner_card_mono`

**Source line:** 69. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem placedOwner_card_mono {M N D r : ℕ}
    {S CL CU DL DU J K : Finset ℕ}
    (hCL : CL ⊆ DL) (hCU : CU ⊆ DU) (hJK : J ⊆ K) :
    (placedOwnerMultipliers M N D r S CL CU J).card ≤
      (placedOwnerMultipliers M N D r S DL DU K).card
```

**Proof method:** Apply `Finset.card_le_card` to placed-owner monotonicity.

### 7. `sourceCertificate_of_image`

**Source line:** 90. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem sourceCertificate_of_image (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (h : orderedPrimeCofactorSources M N r ⊆
      (placedOwnerMultipliers M N D r S CL CU J).image
        (fun q => 2 * M - q * r)) :
    SourceStageCertificate M N D r S CL CU J
```

**Proof method:** Extract an image representative with `Finset.mem_image` to construct the source-stage certificate.

### 8. `sourceCertificate_of_placed_accepted_owners`

**Source line:** 101. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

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

**Proof method:** Use the accepted bounded-owner image theorem, the explicit physical placement hypothesis, and the placed-owner filter characterization.

### 9. `radiusCertificate_of_endpoint_placement`

**Source line:** 119. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem radiusCertificate_of_endpoint_placement (M N r : ℕ)
    (CL CU J : Finset ℕ)
    (h : ∀ p ∈ orderedPrimeCofactorSources M N r,
      ∃ R ∈ pairStageCovered M CL CU J, lowerEndpoint M R = p) :
    RadiusStageCertificate M N r CL CU J
```

**Proof method:** Translate each supplied physical lower-endpoint witness into image membership.

### 10. `placedOwner_reflection_injOn`

**Source line:** 130. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem placedOwner_reflection_injOn (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    Set.InjOn (fun q : ℕ => 2*M-q*r)
      (placedOwnerMultipliers M N D r S CL CU J : Set ℕ)
```

**Proof method:** Restrict the accepted bounded-owner reflection injection to the placed-owner subset.

### 11. `source_card_le_placed_owner`

**Source line:** 139. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem source_card_le_placed_owner (M N D r : ℕ) (S CL CU J : Finset ℕ)
    (h : SourceStageCertificate M N D r S CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (placedOwnerMultipliers M N D r S CL CU J).card
```

**Proof method:** Embed actual sources in the placed-owner reflected image, then use image cardinality and reflection injectivity.

### 12. `source_card_le_stage_covered`

**Source line:** 156. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem source_card_le_stage_covered (M N r : ℕ) (CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (h : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (pairStageCovered M CL CU J).card
```

**Proof method:** Embed actual sources in the covered-radius lower-endpoint image and apply ESR3 lower-endpoint injectivity.

### 13. `source_card_le_raw_sub_excess`

**Source line:** 175. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem source_card_le_raw_sub_excess (M N r : ℕ) (CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (h : RadiusStageCertificate M N r CL CU J) :
    (orderedPrimeCofactorSources M N r).card ≤
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Proof method:** Replace covered-radius cardinality using the accepted ESR4 exact incidence/excess balance.

### 14. `refinedStageCost_le_ESBounded`

**Source line:** 190. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedStageCost_le_ESBounded (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤ ESBoundedStageCost M N D r S
```

**Proof method:** Unfold the triple minimum and apply `min_le_left`.

### 15. `refinedStageCost_le_placed`

**Source line:** 196. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedStageCost_le_placed (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (placedOwnerMultipliers M N D r S CL CU J).card
```

**Proof method:** Unfold the triple minimum and apply the nested minimum upper bound for placed multipliers.

### 16. `refinedStageCost_le_covered`

**Source line:** 203. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedStageCost_le_covered (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (pairStageCovered M CL CU J).card
```

**Proof method:** Unfold the triple minimum and apply the nested minimum upper bound for covered radii.

### 17. `refinedStageCost_le_raw_sub_excess`

**Source line:** 210. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedStageCost_le_raw_sub_excess (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤
      (pairStageIncidences M CL CU J).card - pairStageExcess M CL CU J
```

**Proof method:** Rewrite ESR4 exact incidence/excess and reuse the covered-radius bound.

### 18. `refinedStageCost_le_factor`

**Source line:** 217. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedStageCost_le_factor (M N D r : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedStageCost M N D r S CL CU J ≤ factorCappedStageCost M N D r S
```

**Proof method:** Compose the refined-to-ES bounded stage inequality with the accepted factor-capped stage inequality.

### 19. `source_card_le_refinedStageCost`

**Source line:** 225. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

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

**Proof method:** Combine the accepted bounded-stage source estimate with certified multiplier and radius counts using `le_min`.

### 20. `refinedCapacity_le_ESBounded`

**Source line:** 245. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedCapacity_le_ESBounded (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J ≤ ESBoundedCapacity M N D S
```

**Proof method:** Compare corresponding prime-root stage summands by `Finset.sum_le_sum`.

### 21. `refinedCapacity_le_factor`

**Source line:** 253. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedCapacity_le_factor (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J ≤ factorCappedCapacity M N D S
```

**Proof method:** Compose total capacity upper bounds through the accepted ES bounded/factor-capped comparison.

### 22. `fresh_tail_card_le_refinedCapacity`

**Source line:** 265. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem fresh_tail_card_le_refinedCapacity (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hDN : D ≤ N)
    (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J) :
    (freshTailBlocked M N).card ≤ refinedCapacity M N D S CL CU J
```

**Proof method:** Use the accepted fresh-tail prime-cofactor sum identity, then sum the certified stagewise source bounds.

### 23. `refinedCapacity_add_credit`

**Source line:** 285. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedCapacity_add_credit (M N D : ℕ) (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J +
      refinedEffectiveCredit M N D S CL CU J = ESBoundedCapacity M N D S
```

**Proof method:** Use the capacity inequality and the definition of effective credit; normalize natural-number subtraction with `omega`.

### 24. `refinedCapacity_add_total_effective_credit`

**Source line:** 292. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedCapacity_add_total_effective_credit (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity M N D S CL CU J +
      (factorEffectiveCredit M N D S +
        ESActivationEffectiveCredit M N D S +
          refinedEffectiveCredit M N D S CL CU J) =
      resonanceCappedCapacity M N D
```

**Proof method:** Combine the refined effective-credit identity with accepted factor/activation effective-credit accounting.

### 25. `refinedCapacity_native_lower_improves`

**Source line:** 303. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem refinedCapacity_native_lower_improves (M N D : ℕ)
    (S CL CU J : Finset ℕ) :
    es12c6Demand M N - ESBoundedCapacity M N D S ≤
      es12c6Demand M N - refinedCapacity M N D S CL CU J
```

**Proof method:** Transport the accepted capacity comparison through natural-number subtraction using `omega`.

### 26. `goldbach_card_lower_of_refined_capacity`

**Source line:** 312. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem goldbach_card_lower_of_refined_capacity (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J) :
    es12c6Demand M N - refinedCapacity M N D S CL CU J ≤
      (UnitProgression.goldbachSet M).card
```

**Proof method:** Invoke the accepted base-safe Goldbach cardinal lower bound with ES12C6 demand and the certified fresh-tail capacity bound.

### 27. `goldbach_of_refined_capacity_gap`

**Source line:** 324. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

```lean
theorem goldbach_of_refined_capacity_gap (M N D : ℕ)
    (S CL CU J : Finset ℕ)
    (hM : 3 ≤ M) (hN : 2 ≤ N) (hActive : N^2 ≤ 2*M)
    (hDN : D ≤ N) (hcut : 2*M < (N+1)^3)
    (hCert : AllStageCertificates M N D S CL CU J)
    (hGap : refinedCapacity M N D S CL CU J < es12c6Demand M N) :
    (UnitProgression.goldbachSet M).Nonempty
```

**Proof method:** Convert a strict demand/capacity gap to positive Goldbach-set cardinality, then apply `Finset.card_pos`.

### 28. `goldbach_of_refined_credit_gap`

**Source line:** 336. **Arithmetic scope:** all parameter choices meeting the statement's explicit hypotheses.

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

**Proof method:** Rewrite the resonance-capped budget by the total effective-credit identity and use the refined capacity-gap theorem.

## 7. Project relationships

| Existing accepted layer | ESR5 receiving relationship |
|---|---|
| ESR1 — Native signature realization | Supplies the root/species realization structures used by subsequent staged parents. |
| ESR2 — Bounded activation and depth | Supplies native bounded-signature and prime-depth family control. |
| ESR3 — Physical signature placement | Supplies the pair-radius embedding, physical lower-endpoint injectivity, and bounded owner placement context. |
| ESR4 — Native proper support and redundancy | Supplies exact covered-radius population, proper-prime incidence counts, and redundancy/excess accounting. |
| Track F bounded capacity and ES12C6 demand | Supplies the accepted stage cost, fresh-tail window stage decomposition, demand lower bound, and resonance/effective-credit formulas. |
| ESR5 — Refined capacity | Connects the same source population to certified distinct multipliers and covered radii and provides the quantified refined-demand and positivity interfaces. |

## 8. Source and compiled-artifact custody

Each listed `.olean` artifact is directly included in the uploaded host receipt; each listed source is included in the ESR5 package. The hashes below were independently recomputed and matched against the host receipt.

| Staged module | Foundation reports | Source SHA-256 | `.olean` SHA-256 |
|---|---:|---|---|
| `TrackF_ES_SignatureChoiceRealization` | 49 | `5cc1493632aad44f04c917e64ac516a845b2218e1e810750928f573d5ecf1f1c` | `d01453212276c5615fe1a3bfd791d36f7f5c51db482adb91b7aaed1057c2e7f9` |
| `TrackF_ES_BoundedSignatureActivation` | 28 | `14d32c1e76675d3b847086695b625d5de773489f9b3364a3132b1f2a88c81e30` | `b6ef567879dcb076d0b13991d1e66f63a4e1ab8b4ef55ed0096a3717d8cfb07a` |
| `TrackF_EX_BoundedDepthCoordinates` | 17 | `0c5e223c70cf620e42b547c326e90b58fe1406f5c077e00f50adca9969cb322d` | `bb5041fd33cd4e7fcc8754335fcb3e02c9b59d02d2f7806ae26664c99bcd5419` |
| `TrackF_ES_PhysicalSignaturePlacement` | 61 | `b580534d8dccfbdcb92be706216574eaa361649101059f66461122940bf93a43` | `4176120b92603677c52bd98767f38bf09fd81dd50d08d30d99236e4e94de5bff` |
| `TrackF_ES_ProperSupportExcessBridge` | 48 | `0c88108fe16312d8f5e2a05c0d824dbe7b879e774d9e2b42b1db326d68e5f36a` | `0fbffecc83c8c506872f2218bc69fcfa2ed511aca3c29f191ebfb54233a879cf` |
| `TrackF_ES_RefinedCapacityIntegration` | 28 | `30eb699e713c3a71ee37e847a4ffd791f46a6d71cbd09826f04d0b01e22d4c84` | `e31b903048065a274878fe9882e54f3a2bc5a21d2606f6936a3ee79777d0e822` |

**Receiving configuration hash custody:**

```json
{
  "lean-toolchain": "fe01b15878e13f2e8ea907e8fa578aa59cca379a189394a60b7048045537f19f",
  "lakefile.toml": "87e13c7f7c184dd6ee4e60712152c9c93d26bfac8b3bc66d89f3e8ef94482c1f",
  "lakefile.lean": null,
  "lake-manifest.json": "f8402d76ff2ca9dbf46eff9a3e37ff1ddcda4c8400148d8f454c0846a602a8fc"
}
```

**Host execution:** 17 accepted stages comprising compiler identification, nine prerequisites, six staged ESR modules, and an ESR5 consumer. The exact stage runtimes, PSS readings, source hashes, and foundation inventories are encoded in the companion acceptance JSON.

## 9. Accepted checkpoint

**ESR5 v0.5.1 has receiving-host staged Lean kernel acceptance:** 28 new theorem reports, exact ordered foundations, a passing downstream consumer, six matched parent/ESR5 source SHA-256 values and six matched compiled-artifact SHA-256 values. The cumulative accepted ordered theorem-report inventory is **1,273**.

**Arithmetic classifications:** 28 parameterized Lean theorems apply to all admissible parameter values under their displayed hypotheses. The independently reproduced numerical audit covers the finite midpoint range `3 ≤ M ≤ 500` with 62,250 physical radii.
