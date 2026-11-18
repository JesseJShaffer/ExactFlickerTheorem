---
title: "Track F ESR4 — Exact Native Proper Support and Redundancy Theorem Catalog"
date: "2026-10-13"
timezone: "America/Phoenix"
version: "0.4.0"
status: "Staged receiving-kernel proof targets; local exact arithmetic controls accepted"
receiving_reference: "ESR3 receipt 20261014T035853474478Z"
---

# ESR4 — exact theorem, identity and method catalog

## Proven receiving foundations — universal arithmetic, to infinity

The accepted ESR3 source supplies 61 universal theorem reports, with every theorem quantified over its natural-number and finite-set parameters under its displayed hypotheses. The accepted V58/V59C kernel includes the following exact identity, valid for every `M ≥ 3`:

\[
\#\mathrm{RawIncidences}(M)=\#\mathrm{BlockedRadii}(M)+\mathrm{Excess}(M).
\]

V58 defines a proper strike by `Nat.Prime q ∧ q ∣ n ∧ q < n`, and its raw keys are distinct ordered pairs `(R,q)`. V59C uses one key for a prime properly striking either endpoint, including when it strikes both endpoints. The accepted BC identities use a complete prime horizon through `2*M`. ESR3 establishes finite physical family placement and exact cardinal bounds for `pairRadii` and its native GPF fibers.

## ESR4 mathematical construction and proof targets

For a finite stage set `J` and endpoint `n`, set

\[
\operatorname{ProperSupport}_J(n)=\{q\in\operatorname{nativePrimeSupport}(n):q\in J,\ q<n\}.
\]

For a midpoint `M`, physical radius `R`, and finite carrier `S`, define

\[
\begin{aligned}
L&=M-R,\qquad U=M+R,\\
D_J(M,R)&=\operatorname{ProperSupport}_J(L)\cup\operatorname{ProperSupport}_J(U),\\
I_{S,J}&=\{(R,q)\in\operatorname{v58RawAntiShieldIncidences}(M):R\in S,\ q\in J\},\\
C_{S,J}&=\{R: (R,q)\in I_{S,J}\text{ for some }q\},\\
F_{S,J}(R)&=\{(R,q)\in I_{S,J}\},\\
X_{S,J}&=\sum_{R\in C_{S,J}}(|F_{S,J}(R)|-1).
\end{aligned}
\]

Each occupied fiber has positive cardinality. The finite incidence decomposition has the exact form

\[
|I_{S,J}|=|C_{S,J}|+X_{S,J}.
\]

For `S = v56PhysicalOffsets M`, `J = Finset.Icc 2 (2*M)`, and `M ≥ 3`, the definitions recover the accepted V58/V59C full-stage incidence, coverage, and excess populations. Disjoint carrier partitions admit exact additive splitting of incidences, occupied radii and excess. ESR3 pair families and lower-GPF fibers supply typed restrictions to the same stage ledger.

**Arithmetic range labels:** All 48 ESR4 theorem targets are parameterized universal mathematical statements over their displayed Lean hypotheses, intended to apply to arbitrary admissible finite sets and arbitrarily large natural numbers after receiving Lean compilation. The accepted ES/V58/V59C sources above already carry universal proofs to infinity. Finite arithmetic testing is recorded separately below.

## Complete ESR4 Lean declaration inventory

The following 48 declarations are ordered exactly as the source foundation-audit list. Methods describe the proof bodies in `TrackF_ES_ProperSupportExcessBridge.lean`.

### 1. `mem_properSupport_iff`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem mem_properSupport_iff {J : Finset ℕ} {n q : ℕ} :
    q ∈ properSupport J n ↔ q ∈ J ∧ v58PrimeProperStrike n q :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 2. `properSupport_subset_horizon`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_subset_horizon (J : Finset ℕ) (n : ℕ) :
    properSupport J n ⊆ J :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 3. `properSupport_subset_native`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_subset_native (J : Finset ℕ) (n : ℕ) :
    properSupport J n ⊆ nativePrimeSupport n :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 4. `properSupport_member_prime`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_member_prime {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : Nat.Prime q :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 5. `properSupport_member_divides`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_member_divides {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : q ∣ n :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 6. `properSupport_member_strict`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_member_strict {J : Finset ℕ} {n q : ℕ}
    (hq : q ∈ properSupport J n) : q < n :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 7. `properSupport_mono`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_mono {J K : Finset ℕ} (hJK : J ⊆ K) (n : ℕ) :
    properSupport J n ⊆ properSupport K n :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 8. `properSupport_card_le_horizon`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem properSupport_card_le_horizon (J : Finset ℕ) (n : ℕ) :
    (properSupport J n).card ≤ J.card :=
```

**Method:** Native prime support, strict proper-divisor guard, and Finset filter extensionality. **Project interface:** ES12A native prime support; V58 proper strike.

### 9. `mem_pairProperSupport_iff`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem mem_pairProperSupport_iff {M R q : ℕ} {J : Finset ℕ} :
    q ∈ pairProperSupport M R J ↔ q ∈ J ∧ v58RayProperStrike M R q :=
```

**Method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion. **Project interface:** ESR3 reflected endpoints; BC V58 strike predicate.

### 10. `pairProperSupport_subset_horizon`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairProperSupport_subset_horizon (M R : ℕ) (J : Finset ℕ) :
    pairProperSupport M R J ⊆ J :=
```

**Method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion. **Project interface:** ESR3 reflected endpoints; BC V58 strike predicate.

### 11. `pairProperSupport_card_le_horizon`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairProperSupport_card_le_horizon (M R : ℕ) (J : Finset ℕ) :
    (pairProperSupport M R J).card ≤ J.card :=
```

**Method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion. **Project interface:** ESR3 reflected endpoints; BC V58 strike predicate.

### 12. `pairProperSupport_mono`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairProperSupport_mono {J K : Finset ℕ} (hJK : J ⊆ K)
    (M R : ℕ) : pairProperSupport M R J ⊆ pairProperSupport M R K :=
```

**Method:** Union membership over the two endpoint supports; direct native/V58 endpoint conversion. **Project interface:** ESR3 reflected endpoints; BC V58 strike predicate.

### 13. `mem_stageIncidences_iff`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem mem_stageIncidences_iff {M R q : ℕ} {S J : Finset ℕ} :
    (R,q) ∈ stageIncidences M S J ↔
      (R,q) ∈ v58RawAntiShieldIncidences M ∧ R ∈ S ∧ q ∈ J :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 14. `stageIncidences_subset_raw`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageIncidences_subset_raw (M : ℕ) (S J : Finset ℕ) :
    stageIncidences M S J ⊆ v58RawAntiShieldIncidences M :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 15. `stageIncidences_mono`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageIncidences_mono {S T J K : Finset ℕ}
    (hS : S ⊆ T) (hJ : J ⊆ K) (M : ℕ) :
    stageIncidences M S J ⊆ stageIncidences M T K :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 16. `stageCovered_subset_carrier`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_subset_carrier (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ S :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 17. `stageCovered_subset_raw`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_subset_raw (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ v58RawCoveredRays M :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 18. `stageCovered_subset_physical`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_subset_physical (M : ℕ) (S J : Finset ℕ) :
    stageCovered M S J ⊆ v56PhysicalOffsets M :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 19. `stageCovered_mono`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_mono {S T J K : Finset ℕ}
    (hS : S ⊆ T) (hJ : J ⊆ K) (M : ℕ) :
    stageCovered M S J ⊆ stageCovered M T K :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 20. `mem_stageRayFiber_iff`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem mem_stageRayFiber_iff {M R q : ℕ} {S J : Finset ℕ} :
    (R,q) ∈ stageRayFiber M S J R ↔ (R,q) ∈ stageIncidences M S J :=
```

**Method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation. **Project interface:** BC V59A ray-prime fibers.

### 21. `stageRayFiber_nonempty_iff_covered`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageRayFiber_nonempty_iff_covered (M : ℕ) (S J : Finset ℕ)
    (R : ℕ) :
    (stageRayFiber M S J R).Nonempty ↔ R ∈ stageCovered M S J :=
```

**Method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation. **Project interface:** BC V59A ray-prime fibers.

### 22. `stageRayFiber_card_pos`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageRayFiber_card_pos (M : ℕ) (S J : Finset ℕ)
    {R : ℕ} (hR : R ∈ stageCovered M S J) :
    1 ≤ (stageRayFiber M S J R).card :=
```

**Method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation. **Project interface:** BC V59A ray-prime fibers.

### 23. `stageRayFiber_one_plus_excess`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageRayFiber_one_plus_excess (M : ℕ) (S J : Finset ℕ)
    {R : ℕ} (hR : R ∈ stageCovered M S J) :
    (stageRayFiber M S J R).card =
      1 + ((stageRayFiber M S J R).card - 1) :=
```

**Method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation. **Project interface:** BC V59A ray-prime fibers.

### 24. `stage_raw_card_eq_fiber_sum`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stage_raw_card_eq_fiber_sum (M : ℕ) (S J : Finset ℕ) :
    (stageIncidences M S J).card =
      ∑ R ∈ stageCovered M S J, (stageRayFiber M S J R).card :=
```

**Method:** Finite fiber partition, nonempty fiber certificate, and exact cardinal summation. **Project interface:** BC V59A ray-prime fibers.

### 25. `stage_card_eq_covered_add_excess`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stage_card_eq_covered_add_excess (M : ℕ) (S J : Finset ℕ) :
    (stageIncidences M S J).card =
      (stageCovered M S J).card + stageExcess M S J :=
```

**Method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting. **Project interface:** BC V59C redundancy excess; ESR3 distinct physical projections.

### 26. `stage_covered_card_le_raw`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stage_covered_card_le_raw (M : ℕ) (S J : Finset ℕ) :
    (stageCovered M S J).card ≤ (stageIncidences M S J).card :=
```

**Method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting. **Project interface:** BC V59C redundancy excess; ESR3 distinct physical projections.

### 27. `stage_covered_card_le_carrier`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stage_covered_card_le_carrier (M : ℕ) (S J : Finset ℕ) :
    (stageCovered M S J).card ≤ S.card :=
```

**Method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting. **Project interface:** BC V59C redundancy excess; ESR3 distinct physical projections.

### 28. `stage_incidence_iff_pairProperSupport`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stage_incidence_iff_pairProperSupport {M R q : ℕ} {S J : Finset ℕ}
    (hM : 3 ≤ M) (hS : R ∈ S) (hR : R ∈ v56PhysicalOffsets M) :
    (R,q) ∈ stageIncidences M S J ↔ q ∈ pairProperSupport M R J :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 29. `full_stage_eq_raw`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem full_stage_eq_raw (M : ℕ) :
    stageIncidences M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58RawAntiShieldIncidences M :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 30. `full_stage_covered_eq_raw`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem full_stage_covered_eq_raw (M : ℕ) :
    stageCovered M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58RawCoveredRays M :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 31. `full_stage_covered_eq_blocked`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem full_stage_covered_eq_blocked (M : ℕ) (hM : 3 ≤ M) :
    stageCovered M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v58ProperBlockedOffsets M :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 32. `full_stage_fiber_eq_v59`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem full_stage_fiber_eq_v59 (M R : ℕ) :
    stageRayFiber M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) R =
      v59RawRayFiber M R :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 33. `full_stage_excess_eq_v59c`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem full_stage_excess_eq_v59c (M : ℕ) (hM : 3 ≤ M) :
    stageExcess M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) =
      v59cRedundancyExcess M :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 34. `full_stage_balance_eq_v59c`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem full_stage_balance_eq_v59c (M : ℕ) (hM : 3 ≤ M) :
    (v58RawAntiShieldIncidences M).card =
      (v58ProperBlockedOffsets M).card +
        stageExcess M (v56PhysicalOffsets M) (Finset.Icc 2 (2*M)) :=
```

**Method:** Native support/strike correspondence, physical endpoint bounds, full horizon and V59C exact transport. **Project interface:** ES12A native support; ESR3 physical placement; V58/V59C.

### 35. `stageIncidences_union`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageIncidences_union (M : ℕ) (S T J : Finset ℕ) :
    stageIncidences M (S ∪ T) J =
      stageIncidences M S J ∪ stageIncidences M T J :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 36. `stageCovered_union`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_union (M : ℕ) (S T J : Finset ℕ) :
    stageCovered M (S ∪ T) J =
      stageCovered M S J ∪ stageCovered M T J :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 37. `stageIncidences_disjoint`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageIncidences_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    Disjoint (stageIncidences M S J) (stageIncidences M T J) :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 38. `stageCovered_disjoint`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    Disjoint (stageCovered M S J) (stageCovered M T J) :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 39. `stageIncidences_card_union_of_disjoint`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageIncidences_card_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    (stageIncidences M (S ∪ T) J).card =
      (stageIncidences M S J).card + (stageIncidences M T J).card :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 40. `stageCovered_card_union_of_disjoint`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageCovered_card_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    (stageCovered M (S ∪ T) J).card =
      (stageCovered M S J).card + (stageCovered M T J).card :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 41. `stageExcess_union_of_disjoint`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem stageExcess_union_of_disjoint {S T : Finset ℕ}
    (hST : Disjoint S T) (M : ℕ) (J : Finset ℕ) :
    stageExcess M (S ∪ T) J = stageExcess M S J + stageExcess M T J :=
```

**Method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting. **Project interface:** BC V59C redundancy excess; ESR3 distinct physical projections.

### 42. `pairStageCovered_subset_pair`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairStageCovered_subset_pair (M : ℕ) (CL CU J : Finset ℕ) :
    pairStageCovered M CL CU J ⊆ pairRadii M CL CU :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 43. `pairStageCovered_card_le_pair`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairStageCovered_card_le_pair (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card ≤ (pairRadii M CL CU).card :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 44. `pairStageCovered_card_le_min`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairStageCovered_card_le_min {M : ℕ} (hM : 3 ≤ M)
    (CL CU J : Finset ℕ) :
    (pairStageCovered M CL CU J).card ≤ min CL.card CU.card :=
```

**Method:** Finite image through first coordinate, monotonicity, and distinct physical-ray bounds. **Project interface:** ESR3 pair radii; BC coverage ledger.

### 45. `pairStage_balance`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairStage_balance (M : ℕ) (CL CU J : Finset ℕ) :
    (pairStageIncidences M CL CU J).card =
      (pairStageCovered M CL CU J).card + pairStageExcess M CL CU J :=
```

**Method:** Positive finite fibers, natural-number subtraction, sum additivity, and disjoint accounting. **Project interface:** BC V59C redundancy excess; ESR3 distinct physical projections.

### 46. `pairStage_subset_full`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem pairStage_subset_full (M : ℕ) (CL CU J : Finset ℕ) :
    pairStageIncidences M CL CU J ⊆ v58RawAntiShieldIncidences M :=
```

**Method:** Finite-set filter membership, subset monotonicity, and disjoint union. **Project interface:** BC V58 raw (R,q) ledger; filtered S and J populations.

### 47. `lowerGpf_stage_disjoint`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem lowerGpf_stage_disjoint {M g h : ℕ} (CL CU J : Finset ℕ)
    (hne : g ≠ h) :
    Disjoint (stageIncidences M (lowerGpfFiber M CL CU g) J)
      (stageIncidences M (lowerGpfFiber M CL CU h) J) :=
```

**Method:** ESR3 disjoint lower-GPF partition and ESR4 stage/excess additivity. **Project interface:** ESR3 native lower-GPF fiber decomposition.

### 48. `lowerGpf_stage_excess_union`

**Arithmetic scope:** Universal over the displayed types and hypotheses; staged receiving-kernel proof target.

```lean
theorem lowerGpf_stage_excess_union {M g h : ℕ} (CL CU J : Finset ℕ)
    (hne : g ≠ h) :
    stageExcess M (lowerGpfFiber M CL CU g ∪ lowerGpfFiber M CL CU h) J =
      stageExcess M (lowerGpfFiber M CL CU g) J +
        stageExcess M (lowerGpfFiber M CL CU h) J :=
```

**Method:** ESR3 disjoint lower-GPF partition and ESR4 stage/excess additivity. **Project interface:** ESR3 native lower-GPF fiber decomposition.

## Exact bounded arithmetic controls

`tests/test_esr4_arithmetic.py` checks the complete physical radius population for each integer midpoint `3 ≤ M ≤ 2000`, totaling 999,000 radius instances. Its arithmetic uses a smallest-prime-factor sieve for complete native support, an independently implemented trial-prime/divisibility oracle for all 15,500 radii at `3 ≤ M ≤ 250`, and exact stage horizons `q ≤ 3`, `q ≤ 11`, and `q ≤ 29`.

At each midpoint and horizon, integer accounting checks the incidence = covered + excess equality and a disjoint lower-GPF partition at `g(L) ≤ 19` versus `g(L) > 19`. The bounded result values are saved in `tests/ESR4_finite_control.json`.

## Host acceptance and resource method

The runner compiles accepted ESR1 (49), ESR2 activation (28), ESR2 depth (17), and ESR3 (61) sources in order, then compiles the new ESR4 module (48), checks the 48 ordered foundation reports, and compiles an ESR4 consumer. The cumulative accepted ESR3 baseline is 1,197 ordered reports and the ESR4 acceptance target is 1,245. Reports and compiled artifacts are audited independently, with retained source/configuration SHA-256 values.

CPU affinity is at most six cores; staged Lean targets run sequentially with two Lean threads; a 15,000,000,000-byte process-group PSS panic threshold and a 1,200-second default shared deadline apply.

**Document status:** Lean source and proof methods prepared and package-level static audit performed. The receiving-host run supplies ESR4 proof compilation, proof foundations and source/artifact acceptance. Parent theorem acceptance remains grounded in the previous receiving receipts.
