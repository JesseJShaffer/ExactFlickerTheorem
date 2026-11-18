---
title: "5UP Track F ESR6 — Accepted Registered-Kernel Arithmetic Record"
date: "2026-10-13"
timezone: "America/Phoenix"
receipt_utc_id: "20261014T070646958843Z"
status: "accepted_registered"
project: "/home/js-one/Fork/FiberSpaceCombined"
source_module: "TrackF_ES_SignedPhysicalContinuance"
namespace: "FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6"
---

# ESR6 — Signed Physical Species Continuation

## 1. Registered-kernel acceptance

ESR6 v0.6.1 is accepted and registered within the permanent **FiberSpaceCombined** receiving kernel. The receiving-host execution receipt is `20261014T070646958843Z`. The source, deployment aggregator, and `FiberSpaceTrackF` entrypoint passed the Lean build. All **29 ordered ESR6 theorem foundations** passed with the accepted logical foundations `propext`, `choice`, and `Quot.sound`.

The accepted cumulative ordered theorem-report ledger contains **1,302** reports, combining the recorded ESR1–ESR5 baseline of 1,273 with 29 ESR6 declarations. The ESR1–ESR6 series itself contributes **260** reports (231 from ESR1–ESR5, 29 from ESR6).

This acceptance identifies a **registered Lean theorem module with exact signed finite-set transport**. Universal quantification applies to each theorem under the hypotheses displayed in its declaration. The positive-witness continuation theorem uses certified gain, loss, and net-positivity hypotheses.

## 2. Proven arithmetic and geometric relationships

The finite-set population accounting uses the exact transported carrier `transportedPopulation A k = A.image (fun R => R + k)`, with carried, entrant, gain, and loss families defined in the accepted source. For each admissible finite population, the signed identity is

\[
|B| + |\operatorname{Loss}_{M,k}(A,B)| = |A| + |\operatorname{Gain}_{M,k}(A,B)| + |\operatorname{Entrant}_{M,k}(B)|.
\]

Taking `A = witnessRadii M` and `B = witnessRadii (M+k)` specializes this identity to the exact witness families. The positive-witness theorem uses independently stated gain-floor and loss-ceiling certificates.

The L3 retained-source shear is

\[
(M,R)\mapsto(M+k,R+k),\qquad L'=L,\qquad U'=U+2k,\qquad C'=C+2kL.
\]

The module also proves preservation of the lower proper-prime support, upper aligned-stage proper-prime transport under the explicit divisibility condition `q ∣ 2*k`, transported pair-radius subset/cardinality relations, species-filtered signed accounting, and the advanced ESR5 capacity identities. Its interfaces reuse the project's native species support and exponent infrastructure, including the native `omega5UP` and `bigOmega5UP` contracts through the installed parents.

## 3. Receiving-kernel registration and custody

| Item | Accepted result |
|---|---|
| Project | `/home/js-one/Fork/FiberSpaceCombined` |
| Source | `TrackF/ExactSpecies/TrackF_ES_SignedPhysicalContinuance.lean` |
| New aggregator | `TrackF/Integration/TrackF_ESR6_Deployment.lean` |
| Entrypoint | `TrackF/Integration/FiberSpaceTrackF.lean` imports `TrackF_ESR6_Deployment` |
| `lakefile.toml` | Two new `lean_lib` registrations |
| Library registrations | 491 before; 493 after |
| Existing default targets | Preserved, 259 entries |
| Receiving Lean version | 4.35.0-rc3 |
| Parent source pins checked by runner | 7 |
| Rollback performed | False |
| New ESR6 source hash | `812a729ce478df67dfb3b1e283d6574fce991a56b197ed917b1de6b5a09ed40b` |
| New aggregator hash | `7d13891ddb118ed82286941fccc1afbb52cb83477f0241e58c0e161b8d2df608` |
| Lake configuration hash after | `e256c6617ef1e86404daa9a0eb35d6cf45fabeb79dacaa5351c9db3240cf1945` |
| Entrypoint hash after | `54d612afef61fb9dff3199fbcc044339696aaab0bc4906ea4128df4d5303ad44` |
| Lake manifest and lean-toolchain hashes | Preserved across deployment |
| Receiving target build | Completed successfully, 9,465 jobs |
| CPU/memory/time controls | 6 cores; 15 GB PSS panic; 1,200 seconds |

Source, aggregator, and configuration hashes were independently reconstructed from the uploaded ZIP's patch and backed-up original files. The receipt supplies the on-host compilation and foundation logs.

## 4. Execution stages

| Stage | Exit code | Elapsed (s) | Peak PSS (GiB) |
|---|---:|---:|---:|
| `lean_version` | 0 | 1.506 | 0.742 |
| `build_TrackF_ES_SignedPhysicalContinuance` | 0 | 41.305 | 6.486 |
| `build_TrackF_ESR6_Deployment` | 0 | 36.618 | 6.431 |
| `build_FiberSpaceTrackF` | 0 | 30.848 | 6.495 |
| `audit_TrackF_ES_SignedPhysicalContinuance` | 0 | 8.894 | 6.344 |

**Total recorded stage execution:** 119.171 seconds. **Maximum stage PSS:** 6.495 GiB. Foundation audit: 29/29 in source order, accepted, with zero unexpected foundations.

## 5. Complete ESR6 theorem inventory and checked methods

The blocks below reproduce the exact 29 theorem declarations **including their Lean proof terms** from the accepted source reconstructed from the deployment receipt. Each theorem has universal scope under its displayed hypotheses. Proof methods and references are included literally for downstream Lean and arithmetic review.

### 01. `card_sdiff_inter`

Finite-set decomposition into retained and complementary members.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem card_sdiff_inter (A B : Finset ℕ) :
    (A \ B).card + (A ∩ B).card = A.card := by
  have hd : Disjoint (A \ B) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hu : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  calc
    (A \ B).card + (A ∩ B).card = ((A \ B) ∪ (A ∩ B)).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ = A.card := congrArg Finset.card hu
```

### 02. `card_exchange`

Exact finite replacement law for two populations.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem card_exchange (A B : Finset ℕ) :
    B.card + (A \ B).card = A.card + (B \ A).card := by
  have hA := card_sdiff_inter A B
  have hB := card_sdiff_inter B A
  have hs : (A ∩ B).card = (B ∩ A).card := by
    exact congrArg Finset.card (Finset.inter_comm A B)
  omega
```

### 03. `transportedPopulation_card`

Exact cardinality conservation for the transported source population.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem transportedPopulation_card (A : Finset ℕ) (k : ℕ) :
    (transportedPopulation A k).card = A.card := by
  unfold transportedPopulation
  apply Finset.card_image_of_injOn
  intro R hR S hS hEq
  change R + k = S + k at hEq
  exact Nat.add_right_cancel hEq
```

### 04. `transportedPopulation_subset_carried`

Any subset of the old physical carrier transports into the L3 carried set.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem transportedPopulation_subset_carried (M k : ℕ) (A : Finset ℕ)
    (hA : A ⊆ physicalRadii M) :
    transportedPopulation A k ⊆ carriedRadii M k := by
  intro T hT
  obtain ⟨R, hR, hEq⟩ := Finset.mem_image.mp hT
  exact Finset.mem_image.mpr ⟨R, hA hR, hEq⟩
```

### 05. `carriedPart_disjoint_entrantPart`

The carried and entrant portions of a new population are disjoint.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem carriedPart_disjoint_entrantPart (M k : ℕ) (B : Finset ℕ) :
    Disjoint (carriedPart M k B) (entrantPart M k B) := by
  apply Finset.disjoint_left.mpr
  intro R hC hE
  have hc : R ∈ carriedRadii M k := (Finset.mem_inter.mp hC).2
  have he : R ∈ entrantRadii M k := (Finset.mem_inter.mp hE).2
  exact ((entrant_mem_iff M k R).mp he).2 hc
```

### 06. `population_partition`

Every new population contained in the physical carrier has two parts.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem population_partition (M k : ℕ) (B : Finset ℕ)
    (hB : B ⊆ physicalRadii (M + k)) :
    B = carriedPart M k B ∪ entrantPart M k B := by
  ext R
  constructor
  · intro hR
    rcases carried_or_entrant M k R (hB hR) with hC | hE
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨hR, hC⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_inter.mpr ⟨hR, hE⟩))
  · intro hR
    rcases Finset.mem_union.mp hR with hc | he
    · exact (Finset.mem_inter.mp hc).1
    · exact (Finset.mem_inter.mp he).1
```

### 07. `population_card_split`

Exact disjoint carried/entrant cardinal splitting.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem population_card_split (M k : ℕ) (B : Finset ℕ)
    (hB : B ⊆ physicalRadii (M + k)) :
    B.card = (carriedPart M k B).card + (entrantPart M k B).card := by
  calc
    B.card = (carriedPart M k B ∪ entrantPart M k B).card :=
      congrArg Finset.card (population_partition M k B hB)
    _ = (carriedPart M k B).card + (entrantPart M k B).card :=
      Finset.card_union_of_disjoint (carriedPart_disjoint_entrantPart M k B)
```

### 08. `population_signed_balance`

Universal signed population balance across the native physical shear.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem population_signed_balance (M k : ℕ) (A B : Finset ℕ)
    (hB : B ⊆ physicalRadii (M + k)) :
    B.card + (populationLoss M k A B).card =
      A.card + (populationGain M k A B).card +
        (entrantPart M k B).card := by
  have hSplit := population_card_split M k B hB
  have hExchange := card_exchange (transportedPopulation A k) (carriedPart M k B)
  have hTransport := transportedPopulation_card A k
  unfold populationLoss populationGain
  omega
```

### 09. `witness_subset_physical`

The accepted L1 witness population is a subset of its physical carrier.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem witness_subset_physical (M : ℕ) :
    witnessRadii M ⊆ physicalRadii M := by
  intro R hR
  exact ((mem_witnessRadii_iff M R).mp hR).1
```

### 10. `witness_signed_balance`

Signed witness accounting for every admissible midpoint and advance.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem witness_signed_balance (M k : ℕ) (hM : 3 ≤ M) :
    (witnessRadii (M + k)).card +
      (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card =
    (witnessRadii M).card +
      (populationGain M k (witnessRadii M) (witnessRadii (M + k))).card +
      (entrantPart M k (witnessRadii (M + k))).card := by
  exact population_signed_balance M k (witnessRadii M) (witnessRadii (M + k))
    (witness_subset_physical (M + k))
```

### 11. `witnessed_source_carried`

All transported witnessed radii occupy the L3 carried physical carrier.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem witnessed_source_carried (M k : ℕ) :
    transportedPopulation (witnessRadii M) k ⊆ carriedRadii M k :=
  transportedPopulation_subset_carried M k (witnessRadii M)
    (witness_subset_physical M)
```

### 12. `witness_loss_bound`

Witness loss count is bounded by the old witness population.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem witness_loss_bound (M k : ℕ) :
    (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card ≤
      (witnessRadii M).card := by
  calc
    (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card ≤
        (transportedPopulation (witnessRadii M) k).card := by
      apply Finset.card_le_card
      intro R hR
      exact (Finset.mem_sdiff.mp hR).1
    _ = (witnessRadii M).card := transportedPopulation_card (witnessRadii M) k
```

### 13. `witness_gain_bound`

Witness gain count is bounded by the new carried witness population.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem witness_gain_bound (M k : ℕ) :
    (populationGain M k (witnessRadii M) (witnessRadii (M + k))).card ≤
      (carriedPart M k (witnessRadii (M + k))).card := by
  apply Finset.card_le_card
  intro R hR
  exact (Finset.mem_sdiff.mp hR).1
```

### 14. `next_witness_positive_of_signed_certificate`

Certified lower gains and upper losses yield a positive new witness set.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem next_witness_positive_of_signed_certificate
    (M k gainFloor lossCeiling : ℕ) (hM : 3 ≤ M)
    (hGain : gainFloor ≤
      (populationGain M k (witnessRadii M) (witnessRadii (M + k))).card +
        (entrantPart M k (witnessRadii (M + k))).card)
    (hLoss :
      (populationLoss M k (witnessRadii M) (witnessRadii (M + k))).card ≤
        lossCeiling)
    (hNet : lossCeiling < (witnessRadii M).card + gainFloor) :
    (witnessRadii (M + k)).Nonempty := by
  apply Finset.card_pos.mp
  have hb := witness_signed_balance M k hM
  omega
```

### 15. `retained_lower_endpoint`

L3 retains the lower endpoint for each carried physical radius.

**Foundations:** `Quot.sound, propext`.

```lean
theorem retained_lower_endpoint (M R k : ℕ) (hRM : R ≤ M) :
    lowerEndpoint (M + k) (R + k) = lowerEndpoint M R :=
  transport_lower M R k hRM
```

### 16. `advanced_upper_endpoint`

L3 advances the upper endpoint through the exact even shear.

**Foundations:** `Quot.sound, propext`.

```lean
theorem advanced_upper_endpoint (M R k : ℕ) :
    upperEndpoint (M + k) (R + k) = upperEndpoint M R + 2 * k :=
  transport_upper M R k
```

### 17. `carried_product_shear`

Product coordinate along a retained physical source.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem carried_product_shear (M R k : ℕ) (hM : 3 ≤ M)
    (hR : R ∈ physicalRadii M) :
    productAt (M + k) (R + k) =
      productAt M R + 2 * k * lowerEndpoint M R :=
  transport_product M R k hM hR
```

### 18. `proper_lower_support_preserved`

Proper lower support at every finite prime stage is source-preserved.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem proper_lower_support_preserved (M R k : ℕ) (J : Finset ℕ)
    (hRM : R ≤ M) :
    properSupport J (lowerEndpoint (M + k) (R + k)) =
      properSupport J (lowerEndpoint M R) := by
  change properSupport J (M + k - (R + k)) = properSupport J (M - R)
  have hTransport : M + k - (R + k) = M - R := by omega
  rw [hTransport]
```

### 19. `proper_upper_support_aligned`

Aligned upper proper-prime support transports at the same stage.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem proper_upper_support_aligned {M R k q : ℕ} {J : Finset ℕ}
    (hSupport : q ∈ properSupport J (upperEndpoint M R))
    (hq : q ∣ 2 * k) :
    q ∈ properSupport J (upperEndpoint (M + k) (R + k)) := by
  obtain ⟨hJ, hProper⟩ := mem_properSupport_iff.mp hSupport
  have hPhase := (FiveUP.TrackA.GeometricStrikeV091.properZeroPhase_iff_strike
    (upperEndpoint M R) q).mpr hProper
  have hNewPhase := transport_upper_properPhase M R q k hPhase hq
  exact mem_properSupport_iff.mpr
    ⟨hJ, (FiveUP.TrackA.GeometricStrikeV091.properZeroPhase_iff_strike
      (upperEndpoint (M + k) (R + k)) q).mp hNewPhase⟩
```

### 20. `aligned_stage_incidence_transport`

ESR4 stage incidence transports under L3's aligned-prime condition.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem aligned_stage_incidence_transport
    {M R q k : ℕ} {S T J : Finset ℕ}
    (hM : 3 ≤ M)
    (hInc : (R,q) ∈ stageIncidences M S J)
    (hq : q ∣ 2*k)
    (hT : R+k ∈ T) :
    (R+k,q) ∈ stageIncidences (M+k) T J := by
  obtain ⟨hRaw, _hS, hJ⟩ := mem_stageIncidences_iff.mp hInc
  apply mem_stageIncidences_iff.mpr
  exact ⟨transport_raw_incidence M R q k hM hRaw hq, hT, hJ⟩
```

### 21. `transportedPairRadii_subset_new`

ESR3 species-labeled placements retain their lower endpoint and receive the exactly shifted upper endpoint family on the later physical shell.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem transportedPairRadii_subset_new (M k : ℕ) (hM : 3 ≤ M)
    (CL CU : Finset ℕ) :
    transportedPairRadii M k CL CU ⊆
      pairRadii (M+k) CL (CU.image (fun U => U + 2*k)) := by
  intro T hT
  obtain ⟨R, hR, hEq⟩ := Finset.mem_image.mp hT
  obtain ⟨hPhys, hL, hU⟩ := mem_pairRadii_iff.mp hR
  have hRM : R ≤ M := by
    have hh := (FiveUP.mem_midpointParitySpace_iff M R hM).mp hPhys
    omega
  apply mem_pairRadii_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · rw [← hEq]
    exact transport_physical M R k hM hPhys
  · rw [← hEq]
    change M + k - (R + k) ∈ CL
    change M - R ∈ CL at hL
    have hTransport : M + k - (R + k) = M - R := by omega
    rw [hTransport]
    exact hL
  · rw [← hEq]
    change M + k + (R + k) ∈ CU.image (fun U => U + 2 * k)
    change M + R ∈ CU at hU
    have hTransport : M + k + (R + k) = M + R + 2 * k := by omega
    rw [hTransport]
    exact Finset.mem_image.mpr ⟨M + R, hU, rfl⟩
```

### 22. `transportedPairRadii_card`

ESR3's distinct-radius population is preserved by injection of the shear.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem transportedPairRadii_card (M k : ℕ) (CL CU : Finset ℕ) :
    (transportedPairRadii M k CL CU).card = (pairRadii M CL CU).card :=
  transportedPopulation_card (pairRadii M CL CU) k
```

### 23. `transportedPairRadii_card_le_new`

Each carried ESR3 species family satisfies the physical placement bound.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem transportedPairRadii_card_le_new (M k : ℕ) (hM : 3 ≤ M)
    (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤
      (pairRadii (M+k) CL (CU.image (fun U => U+2*k))).card := by
  rw [← transportedPairRadii_card M k CL CU]
  exact Finset.card_le_card (transportedPairRadii_subset_new M k hM CL CU)
```

### 24. `mem_witnessSpecies_iff`

Species membership retains the exact native witness and product profile.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem mem_witnessSpecies_iff {M R : ℕ} {P : ℕ → Prop} :
    R ∈ witnessSpecies M P ↔
      R ∈ witnessRadii M ∧ P (productAt M R) := by
  simp only [witnessSpecies, Finset.mem_filter]
```

### 25. `species_subset_physical`

Each native species-restricted witness lies on the physical carrier.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem species_subset_physical (M : ℕ) (P : ℕ → Prop) :
    witnessSpecies M P ⊆ physicalRadii M := by
  intro R hR
  exact witness_subset_physical M (mem_witnessSpecies_iff.mp hR).1
```

### 26. `species_signed_balance`

Exact signed balance for any two explicitly selected native species predicates, with each predicate evaluated on its own physical shell.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem species_signed_balance (M k : ℕ) (P Q : ℕ → Prop) :
    (witnessSpecies (M+k) Q).card +
      (populationLoss M k (witnessSpecies M P) (witnessSpecies (M+k) Q)).card =
    (witnessSpecies M P).card +
      (populationGain M k (witnessSpecies M P) (witnessSpecies (M+k) Q)).card +
      (entrantPart M k (witnessSpecies (M+k) Q)).card := by
  exact population_signed_balance M k (witnessSpecies M P)
    (witnessSpecies (M+k) Q) (species_subset_physical (M+k) Q)
```

### 27. `species_source_product_shear`

A species-selected exact product gains the L3 affine product update.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem species_source_product_shear (M R k : ℕ) (hM : 3 ≤ M)
    (P : ℕ → Prop) (hR : R ∈ witnessSpecies M P) :
    productAt (M+k) (R+k) = productAt M R + 2*k*lowerEndpoint M R := by
  exact carried_product_shear M R k hM
    (species_subset_physical M P hR)
```

### 28. `advanced_refined_capacity_le_old`

ESR5's independently certified refined cost remains capped on the advanced midpoint, using the same named finite source populations.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem advanced_refined_capacity_le_old (M k N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity (M+k) N D S CL CU J ≤ FiveUP.UnitModular.TrackC.ESBoundedCapacity (M+k) N D S :=
  refinedCapacity_le_ESBounded (M+k) N D S CL CU J
```

### 29. `advanced_refined_credit_balance`

ESR5's accepted effective-credit identity remains exact at any advance.

**Foundations:** `Quot.sound, choice, propext`.

```lean
theorem advanced_refined_credit_balance (M k N D : ℕ)
    (S CL CU J : Finset ℕ) :
    refinedCapacity (M+k) N D S CL CU J +
      refinedEffectiveCredit (M+k) N D S CL CU J =
        FiveUP.UnitModular.TrackC.ESBoundedCapacity (M+k) N D S :=
  refinedCapacity_add_credit (M+k) N D S CL CU J
```

## 6. Verification methods and relationships

The proof source uses exact `Finset` operations, `Nat` arithmetic, the `omega` proof tactic, and imported Track A L3/L4 and Track F ESR3–ESR5 interfaces. The `omega` proof tactic is distinct from the native `omega5UP` and `bigOmega5UP` factor-count functions. The registered compile and `#print axioms` ledger verify the 29 theorem implementations and allowed logical foundations.

The exact finite controls from the staged ESR6 development covered 1,736 midpoint/advance cases per recorded balance family and 108,500 physical transport points. The registered-kernel acceptance is supported separately by the receipt and Lean compiler.

## 7. Evidence

- Registered deployment receipt: `20261014T070646958843Z.zip`.
- Staged source acceptance receipt: `20261014T065348977926Z`.
- Exact source and installation diffs: `proposed.patch` within the registered deployment receipt.
- Independent acceptance comparison: reconstructed source SHA-256, both reconstructed configuration SHA-256 digests, ordered theorem names and foundations, and registered `FiberSpaceTrackF` build result.
