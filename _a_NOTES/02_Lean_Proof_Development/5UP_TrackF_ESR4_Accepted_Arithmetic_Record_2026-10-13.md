---
layout: "arithmetic_acceptance_record"
title: "5UP Track F ESR4 — Accepted Native Proper Support and Redundancy"
date: "2026-10-13"
timezone: "America/Phoenix"
package: "5UP_TrackF_ESR4_v0_4_0"
host_receipt: "20261014T041619580513Z"
kernel_reference: "FiberSpace-Oct13_v64_CMB"
compiler: "Lean 4.35.0-rc3"
status: "Accepted receiving-kernel staged compilation and foundations"
documentation_style: "Neutral, affirmative, exact hypotheses and arithmetic scope"
---

# ESR4 — accepted arithmetic, formal proofs, and receiving evidence

## 1. Scope and acceptance

**Receiving-kernel acceptance:** The workstation compiled the new `TrackF_ES_ProperSupportExcessBridge` module and its downstream consumer in the isolated staging layer. The receipt contains 14 successful stages, including seven native prerequisites, four ESR1–ESR3 parent modules, ESR4, and the consumer, together with compiler identification. All stages ended with exit status 0.

**New universal arithmetic, to infinity:** All 48 accepted ESR4 theorem declarations quantify over natural-number and finite-set parameters and hold for every admissible choice satisfying the exact hypotheses printed in Section 6. Fixed full-horizon transport theorems apply for every `M ≥ 3`.

**Bounded exact arithmetic:** The existing deterministic SPF and independent modulo-oracle controls cover 999,000 physical-radius instances in all shells `3 ≤ M ≤ 2,000`, as recorded in Section 5. These finite computations and the universal Lean proofs have separately stated ranges.

**Staged custody:** The receiving kernel retains its prior active source, toolchain, Lake configuration, and manifest hashes. Compilation products were staged with a downstream consumer using their explicit Lean import directory.

## 2. Receipt verification and audit totals

| Verified item | Result |
|---|---|
| Host receipt | `20261014T041619580513Z.zip` |
| Receipt timestamp UTC | `2026-10-14T04:16:19.580513Z` |
| Toolchain | `leanprover/lean4:v4.35.0-rc3` |
| Successfully completed stages | **14 / 14** |
| Recompiled ESR1/ESR2/ESR3 foundation reports | **155** (`49 + 28 + 17 + 61`) |
| New ESR4 foundation reports | **48 / 48**, exact source order |
| Reports within this staged run | **203** |
| Previously accepted cumulative baseline | **1,197** |
| Cumulative accepted ordered inventory after ESR4 | **1,245** |
| ESR4 logical foundation set | `{propext, choice, Quot.sound}` |
| Staged source SHA-256 comparisons | **5 / 5** match |
| Compiled `.olean` SHA-256 comparisons | **5 / 5** match |
| Downstream ESR4 consumer | Compiled successfully |
| Sum of recorded stage durations | 157.131 seconds |
| Maximum recorded process-group PSS | 6,916,640,768 bytes |
| CPU affinity | 6 cores, indices 0–5 |
| Per-heavy-stage Lean threads | 2 |
| Panic limit | 15,000,000,000 bytes |
| Source and configuration checks | Before/after SHA-256 values match |

All 48 ESR4 foundation report names were independently compared with the declarations and ordered `#print axioms` list of the submitted source. The public consumer resolves the accepted ESR4 interfaces, including `stage_card_eq_covered_add_excess` and `full_stage_balance_eq_v59c`.

## 3. Mathematical definitions and exact ranges

Let `M : ℕ` be a midpoint, let `S : Finset ℕ` be a finite carrier of radius candidates, and let `J : Finset ℕ` be a finite set of stage primes. For a physical radius `R`, the reflected endpoints are `L = M-R` and `U = M+R`.

### 3.1 Native proper support

For any natural-number endpoint `n`, ESR4 defines

\[\operatorname{ProperSupport}_J(n)=\{q\in\operatorname{nativePrimeSupport}(n):q\in J,\ q<n\}.\]

**Universal theorem:** For every `n`, `q` and `J`, membership is equivalent to membership in `J` together with the accepted V58 predicate `Nat.Prime q ∧ q ∣ n ∧ q < n`. The native support and proper-prime horizons are related by exact inclusions and monotonicity.

### 3.2 Pair support and exact incidence keys

\[D_J(M,R)=\operatorname{ProperSupport}_J(L)\cup\operatorname{ProperSupport}_J(U).\]

At each physical radius, a prime contributes one `(R,q)` incidence when it properly divides either endpoint. Both endpoint sides share the same `(R,q)` key for their shared proper primes. ESR4 proves membership equivalence with `v58RayProperStrike`.

ESR4 defines the stage carrier, covered radii and each fiber as

\[I_{M,S,J}=\{(R,q)\in\operatorname{v58RawAntiShieldIncidences}(M):R\in S,\ q\in J\},\]

\[C_{M,S,J}=\{R:(R,q)\in I_{M,S,J}\text{ for some }q\},\]

\[F_{M,S,J}(R)=\{(R,q)\in I_{M,S,J}\}.\]

For covered radii, `F` has positive cardinality. ESR4 sets

\[X_{M,S,J}=\sum_{R\in C_{M,S,J}}\bigl(|F_{M,S,J}(R)|-1\bigr).\]

### 3.3 Exact incidence/excess identity — universal, to infinity

For **every** midpoint `M` and finite sets `S,J`:

\[\boxed{|I_{M,S,J}|=|C_{M,S,J}|+X_{M,S,J}}.\]

**Proof method:** finite fibers partition incidences by radius; `Finset.card_eq_sum_card_fiberwise` reindexes cardinality; each occupied fiber contributes `1 + (fiber cardinality - 1)`; `Finset.sum_add_distrib` and the cardinality of the covered set give the equality.

Consequently `|C| ≤ |I|` and `|C| ≤ |S|` for every such parameter choice. Stage and carrier inclusions are monotone under subset enlargement.

### 3.4 Full native V59C recovery — universal for all M ≥ 3

Set `S = v56PhysicalOffsets M` and `J = Finset.Icc 2 (2*M)`. Then ESR4 proves the exact full-stage equality to the V58 raw incidence ledger, equality of covered radii to V58 proper blocked offsets, equality of each ray fiber with the V59 native fiber, and equality of stage excess with `v59cRedundancyExcess M`.

For each `M ≥ 3`, the recovered balance is

\[\#\operatorname{v58RawAntiShieldIncidences}(M)=\#\operatorname{v58ProperBlockedOffsets}(M)+\operatorname{v59cRedundancyExcess}(M).\]

**Proof method:** set extensionality, native V58 proper-strike membership and physical endpoint bounds, the V58 raw projection theorem, the V59 fiber identity, finite-sum congruence, and the accepted V59C exact balance.

### 3.5 Disjoint carrier splitting — universal, to infinity

For arbitrary finite carriers `S` and `T`, ESR4 proves incidence and coverage unions. When `Disjoint S T`, the exact cardinal and excess equalities are

\[|I_{M,S\cup T,J}|=|I_{M,S,J}|+|I_{M,T,J}|,\]

\[|C_{M,S\cup T,J}|=|C_{M,S,J}|+|C_{M,T,J}|,\]

\[X_{M,S\cup T,J}=X_{M,S,J}+X_{M,T,J}.\]

**Proof method:** Finset filter union distribution, `image_union`, disjointness of the two carrier populations, `Finset.card_union_of_disjoint`, and subtraction cancellation applied to the already-proved incidence balance.

### 3.6 ESR3 family and GPF relationships

For an ESR3 pair family `pairRadii M CL CU`, the ESR4 `pairStageCovered` set is a subset of that pair family. For `M ≥ 3`, the cardinality bound is

\[|\operatorname{pairStageCovered}(M,CL,CU,J)|\leq\min(|CL|,|CU|).\]

The pair-stage incidence count satisfies its exact covered-plus-excess balance for all finite `CL,CU,J`. Distinct lower-GPF fibers indexed by different GPF roots are disjoint, and their union has additive excess under their certified disjointness.

## 4. Methods and relationships to 5UP

| Interface | ESR4 result | Method |
|---|---|---|
| ES12A native exact species | Supported prime divisors filtered to proper stage support | Native prime-support membership, divisibility, strict endpoint guard |
| ESR1 signature realization | Certified finite native integer families supply the species carriers | Accepted native reconstruction and support/depth identity |
| ESR2 bounded activation/PrimeEX | Exact depth and bounded signature classification support the endpoint predicates | Accepted support, exponent, and anchor coordinates |
| ESR3 physical placement | Pair radii and lower-GPF fibers are available as typed stage carriers | Reflected endpoints, radius projections, finite cardinality bounds |
| BC V58 | A raw `(R,q)` key records a proper prime strike at a physical radius | Exact divisibility and finite filtering |
| BC V59/V59C | Stage fibers and their excess recover the complete redundancy ledger | Finite fiber sum and full-stage transport |
| ESR5 receiving capacity path | ESR4 supplies stage-filtered distinct covered-set and exact excess identities on matching carriers | Typed cardinality and disjoint-union certificates |

## 5. Exact bounded arithmetic controls

Existing deterministic controls evaluated all 999,000 physical radius instances for `3 ≤ M ≤ 2,000`, with an independent modulo trial-prime oracle on 15,500 radii for `3 ≤ M ≤ 250`. They also checked 5,994 midpoint/horizon GPF partition cases with a specified lower-GPF split at 19.

| Bounded population | Incidences | Covered radii | Exact excess |
|---|---:|---:|---:|
| Complete proper-prime stage | 2,909,488 | 912,149 | 1,997,339 |
| Prime stage through 3 | 554,111 | 554,111 | 0 |
| Prime stage through 11 | 1,347,589 | 823,531 | 524,058 |
| Prime stage through 29 | 1,855,541 | 895,984 | 959,557 |

The exact equality `incidences = covered + excess` holds for every displayed bounded population. The finite controls use smallest-prime-factor integer factorization, an independent divisibility oracle in the stated subset, and exact grouping of stage and lower-GPF partitions.

## 6. Full public theorem inventory — 48 universal Lean proofs

Namespace: `FiveUP.TrackF.ExactSpecies.ProperSupportExcessESR4`. Each displayed signature is kernel-accepted in the uploaded receipt. All arguments are universally quantified over their Lean types, with the hypotheses appearing in the corresponding statement.

### Native proper support — declarations 1–8

#### 1. `mem_properSupport_iff`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem mem_properSupport_iff {J : Finset ℕ} {n q : ℕ} :
    q ∈ properSupport J n ↔ q ∈ J ∧ v58PrimeProperStrike n q :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 2. `properSupport_subset_horizon`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_subset_horizon (J : Finset ℕ) (n : ℕ) :
    properSupport J n ⊆ J :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 3. `properSupport_subset_native`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_subset_native (J : Finset ℕ) (n : ℕ) :
    properSupport J n ⊆ nativePrimeSupport n :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 4. `properSupport_member_prime`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_member_prime {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : Nat.Prime q :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 5. `properSupport_member_divides`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_member_divides {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : q ∣ n :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 6. `properSupport_member_strict`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_member_strict {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : q < n :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 7. `properSupport_mono`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_mono {J K : Finset ℕ} (hJK : J ⊆ K) (n : ℕ) :
    properSupport J n ⊆ properSupport K n :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

#### 8. `properSupport_card_le_horizon`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem properSupport_card_le_horizon (J : Finset ℕ) (n : ℕ) :
    (properSupport J n).card ≤ J.card :=
```

**Proof method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality.

**Project relationship:** ES12A native prime support; V58 proper strike.

### Reflected endpoint proper support — declarations 9–12

#### 9. `mem_pairProperSupport_iff`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem mem_pairProperSupport_iff {M R q : ℕ} {J : Finset ℕ} :
    q ∈ pairProperSupport M R J ↔ q ∈ J ∧ v58RayProperStrike M R q :=
```

**Proof method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion.

**Project relationship:** ESR3 reflected endpoints; BC V58 strike predicate.

#### 10. `pairProperSupport_subset_horizon`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairProperSupport_subset_horizon (M R : ℕ) (J : Finset ℕ) :
    pairProperSupport M R J ⊆ J :=
```

**Proof method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion.

**Project relationship:** ESR3 reflected endpoints; BC V58 strike predicate.

#### 11. `pairProperSupport_card_le_horizon`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairProperSupport_card_le_horizon (M R : ℕ) (J : Finset ℕ) :
    (pairProperSupport M R J).card ≤ J.card :=
```

**Proof method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion.

**Project relationship:** ESR3 reflected endpoints; BC V58 strike predicate.

#### 12. `pairProperSupport_mono`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairProperSupport_mono {J K : Finset ℕ} (hJK : J ⊆ K)
    (M R : ℕ) : pairProperSupport M R J ⊆ pairProperSupport M R K :=
```

**Proof method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion.

**Project relationship:** ESR3 reflected endpoints; BC V58 strike predicate.

### Stage incidences and covered radii — declarations 13–19

#### 13. `mem_stageIncidences_iff`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem mem_stageIncidences_iff {M R q : ℕ} {S J : Finset ℕ} :
    (R,q) ∈ stageIncidences M S J ↔
      (R,q) ∈ v58RawAntiShieldIncidences M ∧ R ∈ S ∧ q ∈ J :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

#### 14. `stageIncidences_subset_raw`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageIncidences_subset_raw (M : ℕ) (S J : Finset ℕ) :
    stageIncidences M S J ⊆ v58RawAntiShieldIncidences M :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

#### 15. `stageIncidences_mono`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageIncidences_mono {S T J K : Finset ℕ}
    (hS : S ⊆ T) (hJ : J ⊆ K) (M : ℕ) :
    stageIncidences M S J ⊆ stageIncidences M T K :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

#### 16. `stageCovered_subset_carrier`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_subset_carrier (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ S :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 17. `stageCovered_subset_raw`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_subset_raw (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ v58RawCoveredRays M :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 18. `stageCovered_subset_physical`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_subset_physical (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ v56PhysicalOffsets M :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 19. `stageCovered_mono`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_mono {S T J K : Finset ℕ}
    (hS : S ⊆ T) (hJ : J ⊆ K) (M : ℕ) :
    stageCovered M S J ⊆ stageCovered M T K :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

### Finite incidence fibers and exact excess — declarations 20–27

#### 20. `mem_stageRayFiber_iff`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem mem_stageRayFiber_iff {M R q : ℕ} {S J : Finset ℕ} :
    (R,q) ∈ stageRayFiber M S J R ↔ (R,q) ∈ stageIncidences M S J :=
```

**Proof method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation.

**Project relationship:** BC V59A ray-prime fibers.

#### 21. `stageRayFiber_nonempty_iff_covered`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageRayFiber_nonempty_iff_covered (M : ℕ) (S J : Finset ℕ)
    (R : ℕ) :
    (stageRayFiber M S J R).Nonempty ↔ R ∈ stageCovered M S J :=
```

**Proof method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation.

**Project relationship:** BC V59A ray-prime fibers.

#### 22. `stageRayFiber_card_pos`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageRayFiber_card_pos (M : ℕ) (S J : Finset ℕ)
    {R : ℕ} (hR : R ∈ stageCovered M S J) :
    1 ≤ (stageRayFiber M S J R).card :=
```

**Proof method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation.

**Project relationship:** BC V59A ray-prime fibers.

#### 23. `stageRayFiber_one_plus_excess`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageRayFiber_one_plus_excess (M : ℕ) (S J : Finset ℕ)
    {R : ℕ} (hR : R ∈ stageCovered M S J) :
    (stageRayFiber M S J R).card =
      1 + ((stageRayFiber M S J R).card - 1) :=
```

**Proof method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation.

**Project relationship:** BC V59A ray-prime fibers.

#### 24. `stage_raw_card_eq_fiber_sum`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stage_raw_card_eq_fiber_sum (M : ℕ) (S J : Finset ℕ) :
    (stageIncidences M S J).card =
      ∑ R ∈ stageCovered M S J, (stageRayFiber M S J R).card :=
```

**Proof method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation.

**Project relationship:** BC V59A ray-prime fibers.

#### 25. `stage_card_eq_covered_add_excess`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stage_card_eq_covered_add_excess (M : ℕ) (S J : Finset ℕ) :
    (stageIncidences M S J).card =
      (stageCovered M S J).card + stageExcess M S J :=
```

**Proof method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting.

**Project relationship:** BC V59C redundancy excess; ESR3 distinct physical projections.

#### 26. `stage_covered_card_le_raw`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stage_covered_card_le_raw (M : ℕ) (S J : Finset ℕ) :
    (stageCovered M S J).card ≤ (stageIncidences M S J).card :=
```

**Proof method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting.

**Project relationship:** BC V59C redundancy excess; ESR3 distinct physical projections.

#### 27. `stage_covered_card_le_carrier`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stage_covered_card_le_carrier (M : ℕ) (S J : Finset ℕ) :
    (stageCovered M S J).card ≤ S.card :=
```

**Proof method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting.

**Project relationship:** BC V59C redundancy excess; ESR3 distinct physical projections.

### Physical support transport and V59C recovery — declarations 28–34

#### 28. `stage_incidence_iff_pairProperSupport`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stage_incidence_iff_pairProperSupport {M R q : ℕ} {S J : Finset ℕ}
    (hM : 3 ≤ M) (hS : R ∈ S) (hR : R ∈ v56PhysicalOffsets M) :
    (R,q) ∈ stageIncidences M S J ↔ q ∈ pairProperSupport M R J :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

#### 29. `full_stage_eq_raw`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem full_stage_eq_raw (M : ℕ) :
    stageIncidences M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58RawAntiShieldIncidences M :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

#### 30. `full_stage_covered_eq_raw`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem full_stage_covered_eq_raw (M : ℕ) :
    stageCovered M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58RawCoveredRays M :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

#### 31. `full_stage_covered_eq_blocked`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem full_stage_covered_eq_blocked (M : ℕ) (hM : 3 ≤ M) :
    stageCovered M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58ProperBlockedOffsets M :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

#### 32. `full_stage_fiber_eq_v59`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem full_stage_fiber_eq_v59 (M R : ℕ) :
    stageRayFiber M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) R =
      v59RawRayFiber M R :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

#### 33. `full_stage_excess_eq_v59c`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem full_stage_excess_eq_v59c (M : ℕ) (hM : 3 ≤ M) :
    stageExcess M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v59cRedundancyExcess M :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

#### 34. `full_stage_balance_eq_v59c`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem full_stage_balance_eq_v59c (M : ℕ) (hM : 3 ≤ M) :
    (v58RawAntiShieldIncidences M).card =
      (v58ProperBlockedOffsets M).card +
        stageExcess M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) :=
```

**Proof method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport.

**Project relationship:** ES12A native support; ESR3 physical placement; V58/V59C.

### Disjoint-carrier additivity — declarations 35–41

#### 35. `stageIncidences_union`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageIncidences_union (M : ℕ) (S T J : Finset ℕ) :
    stageIncidences M (S ∪ T) J =
      stageIncidences M S J ∪ stageIncidences M T J :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

#### 36. `stageCovered_union`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_union (M : ℕ) (S T J : Finset ℕ) :
    stageCovered M (S ∪ T) J =
      stageCovered M S J ∪ stageCovered M T J :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 37. `stageIncidences_disjoint`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageIncidences_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    Disjoint (stageIncidences M S J) (stageIncidences M T J) :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

#### 38. `stageCovered_disjoint`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    Disjoint (stageCovered M S J) (stageCovered M T J) :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 39. `stageIncidences_card_union_of_disjoint`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageIncidences_card_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    (stageIncidences M (S ∪ T) J).card =
      (stageIncidences M S J).card + (stageIncidences M T J).card :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

#### 40. `stageCovered_card_union_of_disjoint`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageCovered_card_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    (stageCovered M (S ∪ T) J).card =
      (stageCovered M S J).card + (stageCovered M T J).card :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 41. `stageExcess_union_of_disjoint`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem stageExcess_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    stageExcess M (S ∪ T) J = stageExcess M S J + stageExcess M T J :=
```

**Proof method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting.

**Project relationship:** BC V59C redundancy excess; ESR3 distinct physical projections.

### ESR3 pair-family incidence projection — declarations 42–46

#### 42. `pairStageCovered_subset_pair`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairStageCovered_subset_pair (M : ℕ) (CL CU J : Finset ℕ) :
    pairStageCovered M CL CU J ⊆ pairRadii M CL CU :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 43. `pairStageCovered_card_le_pair`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairStageCovered_card_le_pair (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card ≤ (pairRadii M CL CU).card :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 44. `pairStageCovered_card_le_min`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairStageCovered_card_le_min {M : ℕ} (hM : 3 ≤ M)
    (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card ≤ min CL.card CU.card :=
```

**Proof method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds.

**Project relationship:** ESR3 pair radii; BC coverage ledger.

#### 45. `pairStage_balance`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairStage_balance (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageIncidences M CL CU J).card =
      (pairStageCovered M CL CU J).card + pairStageExcess M CL CU J :=
```

**Proof method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting.

**Project relationship:** BC V59C redundancy excess; ESR3 distinct physical projections.

#### 46. `pairStage_subset_full`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem pairStage_subset_full (M : ℕ) (CL CU J : Finset ℕ) :
    pairStageIncidences M CL CU J ⊆ v58RawAntiShieldIncidences M :=
```

**Proof method:** Finite-set filter membership, subset monotonicity, and disjoint union.

**Project relationship:** BC V58 raw (R,q) ledger; filtered S and J populations.

### Lower-GPF stage partitions — declarations 47–48

#### 47. `lowerGpf_stage_disjoint`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem lowerGpf_stage_disjoint {M g h : ℕ} (CL CU J : Finset ℕ)
    (hne : g ≠ h) :
    Disjoint (stageIncidences M (lowerGpfFiber M CL CU g) J)
      (stageIncidences M (lowerGpfFiber M CL CU h) J) :=
```

**Proof method:** ESR3 disjoint lower-GPF partition and ESR4 stage/excess additivity.

**Project relationship:** ESR3 native lower-GPF fiber decomposition.

#### 48. `lowerGpf_stage_excess_union`

**Arithmetic range:** Universal, to infinity, under the exact displayed Lean hypotheses.

```lean
theorem lowerGpf_stage_excess_union {M g h : ℕ} (CL CU J : Finset ℕ)
    (hne : g ≠ h) :
    stageExcess M (lowerGpfFiber M CL CU g ∪ lowerGpfFiber M CL CU h) J =
      stageExcess M (lowerGpfFiber M CL CU g) J +
        stageExcess M (lowerGpfFiber M CL CU h) J :=
```

**Proof method:** ESR3 disjoint lower-GPF partition and ESR4 stage/excess additivity.

**Project relationship:** ESR3 native lower-GPF fiber decomposition.

## 7. Source and artifact SHA-256 custody

All five source bytes match the source pins in `ESR4_summary.json`, and all five received compiled `.olean` files match the receipt artifact pins.

| Module | Accepted source SHA-256 | Compiled `.olean` SHA-256 | Foundation reports |
|---|---|---|---:|
| `TrackF_ES_SignatureChoiceRealization` | `5cc1493632aad44f04c917e64ac516a845b2218e1e810750928f573d5ecf1f1c` | `d01453212276c5615fe1a3bfd791d36f7f5c51db482adb91b7aaed1057c2e7f9` | 49 |
| `TrackF_ES_BoundedSignatureActivation` | `14d32c1e76675d3b847086695b625d5de773489f9b3364a3132b1f2a88c81e30` | `cb885db5458d3e5b97b26e368440722f9610b991d57a8bc2fe7c191a071f7345` | 28 |
| `TrackF_EX_BoundedDepthCoordinates` | `0c5e223c70cf620e42b547c326e90b58fe1406f5c077e00f50adca9969cb322d` | `bb5041fd33cd4e7fcc8754335fcb3e02c9b59d02d2f7806ae26664c99bcd5419` | 17 |
| `TrackF_ES_PhysicalSignaturePlacement` | `b580534d8dccfbdcb92be706216574eaa361649101059f66461122940bf93a43` | `4176120b92603677c52bd98767f38bf09fd81dd50d08d30d99236e4e94de5bff` | 61 |
| `TrackF_ES_ProperSupportExcessBridge` | `0c88108fe16312d8f5e2a05c0d824dbe7b879e774d9e2b42b1db326d68e5f36a` | `0fbffecc83c8c506872f2218bc69fcfa2ed511aca3c29f191ebfb54233a879cf` | 48 |

### Receiving source/configuration pins

| Item | Matching before/after SHA-256 |
|---|---|
| `lean-toolchain` | `fe01b15878e13f2e8ea907e8fa578aa59cca379a189394a60b7048045537f19f` |
| `lakefile.toml` | `87e13c7f7c184dd6ee4e60712152c9c93d26bfac8b3bc66d89f3e8ef94482c1f` |
| `lakefile.lean` | `not present` |
| `lake-manifest.json` | `f8402d76ff2ca9dbf46eff9a3e37ff1ddcda4c8400148d8f454c0846a602a8fc` |

## 8. Execution-stage receipt

| Stage | Exit | Duration (s) | Peak PSS (bytes) |
|---|---:|---:|---:|
| `lean_version` | 0 | 1.289 | 805,377,024 |
| `prerequisite_01` | 0 | 18.273 | 944,770,048 |
| `prerequisite_02` | 0 | 18.478 | 945,462,272 |
| `prerequisite_03` | 0 | 18.583 | 945,629,184 |
| `prerequisite_04` | 0 | 18.810 | 946,662,400 |
| `prerequisite_05` | 0 | 1.751 | 813,729,792 |
| `prerequisite_06` | 0 | 2.607 | 821,225,472 |
| `prerequisite_07` | 0 | 19.317 | 945,494,016 |
| `TrackF_ES_SignatureChoiceRealization` | 0 | 10.514 | 6,897,518,592 |
| `TrackF_ES_BoundedSignatureActivation` | 0 | 9.274 | 6,887,664,640 |
| `TrackF_EX_BoundedDepthCoordinates` | 0 | 7.850 | 6,856,450,048 |
| `TrackF_ES_PhysicalSignaturePlacement` | 0 | 10.379 | 6,916,640,768 |
| `TrackF_ES_ProperSupportExcessBridge` | 0 | 9.809 | 6,872,264,704 |
| `ESR4_consumer` | 0 | 10.197 | 6,826,270,720 |

## 9. Audit custody and continuation boundary

ESR4 staged Lean acceptance includes successful compiled parents, the 48 exact new theorem reports, and the compiled consumer. This record certifies the universal statements under their hypotheses and retains the source/configuration checksum equality of the receiving checkout.

The recorded cumulative **1,245** reports count the accepted baseline once and append the 48 ESR4 reports. The 203 reports reprinted during this host run are compilation and foundation audits for the five staged modules.

ESR4 provides the native proper-support and redundancy layer for the next planned ESR5 receiving-capacity work. Its exact finite-carrier/horizon accounting identities and their BC V59C transport supply the reusable formal interfaces.

**Receipt:** `20261014T041619580513Z.zip` (`ESR4_summary.json`, stage logs, five compiled artifacts).

**Machine-readable parallel record:** `5UP_TrackF_ESR4_Acceptance_Receipt_2026-10-13.json`.
