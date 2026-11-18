---
title: "5UP Track F ESR3 — Theorem Statements, Methods, and Arithmetic Scope"
date: "2026-10-13"
timezone: "America/Phoenix"
version: "0.3.0"
status: "ESR3 staged source; receiving-host compilation and foundation audit scheduled"
---

# ESR3 — Physical Signature Placement Theorem Catalog

## Arithmetic quantification

The 61 ESR3 theorem declarations below are universally quantified over the displayed natural-number, finite-set and integer-species parameters. Each theorem states its exact hypotheses and its resulting equality, inclusion, cardinal bound, or congruence. These statements carry **to-infinity quantification**: every admissible parameter value is covered by its respective theorem statement. A fixed height or midpoint supplies a finite carrier at that arbitrary height or midpoint.

The source includes complete Lean proof terms and an ordered 61-name `#print axioms` inventory. Its receiving-host compilation and foundation report provide the staged ESR3 acceptance record. The accepted ESR2 parent contributes 44 universal declarations and one fixed exact arithmetic identity, as separately documented in its October 13 accepted arithmetic record.

**Proof methods** are recorded with each exact Lean statement. The parent ESR2 record gives the accepted source-level arithmetic reconstruction, floor, signature choice, depth and residue methods.

## Ordered theorem declarations and methods

### 1. `mem_pairRadii_iff`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem mem_pairRadii_iff {M R : ℕ} {CL CU : Finset ℕ} :
    R ∈ pairRadii M CL CU ↔
      R ∈ FiveUP.midpointParitySpace M ∧
      lowerEndpoint M R ∈ CL ∧ upperEndpoint M R ∈ CU :=
```

**Proof method:** Expand finite-set membership and the established native membership equivalences.

### 2. `pairRadii_subset_physical`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_subset_physical (M : ℕ) (CL CU : Finset ℕ) :
    pairRadii M CL CU ⊆ FiveUP.midpointParitySpace M :=
```

**Proof method:** Project finite-filter membership and apply the established parent inclusion.

### 3. `pairRadii_mono`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_mono {M : ℕ} {CL CU DL DU : Finset ℕ}
    (hL : CL ⊆ DL) (hU : CU ⊆ DU) :
    pairRadii M CL CU ⊆ pairRadii M DL DU :=
```

**Proof method:** Apply subset monotonicity to both endpoint-choice predicates.

### 4. `pairRadii_empty_left`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_empty_left (M : ℕ) (CU : Finset ℕ) :
    pairRadii M ∅ CU = ∅ :=
```

**Proof method:** Use exact finite membership and arithmetic clipping, with the displayed empty-family condition.

### 5. `pairRadii_empty_right`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_empty_right (M : ℕ) (CL : Finset ℕ) :
    pairRadii M CL ∅ = ∅ :=
```

**Proof method:** Use exact finite membership and arithmetic clipping, with the displayed empty-family condition.

### 6. `pairRadii_disjoint_left`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_disjoint_left {M : ℕ} {CL CU DL DU : Finset ℕ}
    (h : Disjoint CL DL) : Disjoint (pairRadii M CL CU) (pairRadii M DL DU) :=
```

**Proof method:** Combine canonical key equality with disjoint finite fibers.

### 7. `pairRadii_disjoint_right`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_disjoint_right {M : ℕ} {CL CU DL DU : Finset ℕ}
    (h : Disjoint CU DU) : Disjoint (pairRadii M CL CU) (pairRadii M DL DU) :=
```

**Proof method:** Combine canonical key equality with disjoint finite fibers.

### 8. `leftCarriers_subset`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftCarriers_subset (M : ℕ) (CL CU : Finset ℕ) :
    leftCarriers M CL CU ⊆ CL :=
```

**Proof method:** Project finite-filter membership and apply the established parent inclusion.

### 9. `rightCarriers_subset`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem rightCarriers_subset (M : ℕ) (CL CU : Finset ℕ) :
    rightCarriers M CL CU ⊆ CU :=
```

**Proof method:** Project finite-filter membership and apply the established parent inclusion.

### 10. `leftCarriers_injOn`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftCarriers_injOn {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    Set.InjOn (lowerEndpoint M) (pairRadii M CL CU : Set ℕ) :=
```

**Proof method:** Cancel the reflected endpoint coordinate on the physical interval using natural-number linear arithmetic.

### 11. `rightCarriers_injOn`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem rightCarriers_injOn (M : ℕ) (CL CU : Finset ℕ) :
    Set.InjOn (upperEndpoint M) (pairRadii M CL CU : Set ℕ) :=
```

**Proof method:** Cancel the reflected endpoint coordinate on the physical interval using natural-number linear arithmetic.

### 12. `leftCarriers_card_eq`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftCarriers_card_eq {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    (leftCarriers M CL CU).card = (pairRadii M CL CU).card :=
```

**Proof method:** Apply finite-image cardinality preservation under the proved endpoint injection.

### 13. `rightCarriers_card_eq`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem rightCarriers_card_eq (M : ℕ) (CL CU : Finset ℕ) :
    (rightCarriers M CL CU).card = (pairRadii M CL CU).card :=
```

**Proof method:** Apply finite-image cardinality preservation under the proved endpoint injection.

### 14. `pairRadii_card_le_left`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_card_le_left {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ CL.card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 15. `pairRadii_card_le_right`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_card_le_right (M : ℕ) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ CU.card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 16. `pairRadii_card_le_min`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_card_le_min {M : ℕ} (hM : 3 ≤ M) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ min CL.card CU.card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 17. `pairRadii_card_le_physical`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_card_le_physical (M : ℕ) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card ≤ (FiveUP.midpointParitySpace M).card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 18. `pairRadii_left_all_eq_physicalFamilyRadii`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_left_all_eq_physicalFamilyRadii {M : ℕ} (hM : 3 ≤ M)
    (CL : Finset ℕ) :
    pairRadii M CL (Finset.Icc 3 (2*M)) = physicalFamilyRadii M CL :=
```

**Proof method:** Finite-set extensionality and the accepted native arithmetic interface.

### 19. `admitted_pair_geometry`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_pair_geometry {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    3 ≤ lowerEndpoint M R ∧ lowerEndpoint M R ≤ upperEndpoint M R ∧
      lowerEndpoint M R + upperEndpoint M R = 2*M :=
```

**Proof method:** Instantiate the accepted native physical endpoint geometry or parity theorem.

### 20. `admitted_pair_odd`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_pair_odd {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    Odd (lowerEndpoint M R) ∧ Odd (upperEndpoint M R) :=
```

**Proof method:** Instantiate the accepted native physical endpoint geometry or parity theorem.

### 21. `pairRadii_subset_floorEnvelope`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_subset_floorEnvelope {M A B : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ}
    (hL : ∀ n ∈ CL, A ≤ n) (hU : ∀ n ∈ CU, B ≤ n) :
    pairRadii M CL CU ⊆ radiusFloorEnvelope M A B :=
```

**Proof method:** Transport certified endpoint floors into physical radius clipping inequalities.

### 22. `pairRadii_card_le_floorEnvelope`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_card_le_floorEnvelope {M A B : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ}
    (hL : ∀ n ∈ CL, A ≤ n) (hU : ∀ n ∈ CU, B ≤ n) :
    (pairRadii M CL CU).card ≤ (radiusFloorEnvelope M A B).card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 23. `pairRadii_empty_of_floor_sum`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_empty_of_floor_sum {M A B : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hSum : 2*M < A+B)
    (hL : ∀ n ∈ CL, A ≤ n) (hU : ∀ n ∈ CU, B ≤ n) :
    pairRadii M CL CU = ∅ :=
```

**Proof method:** Use exact finite membership and arithmetic clipping, with the displayed empty-family condition.

### 24. `pairRadii_empty_of_lower_floor`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_empty_of_lower_floor {M A : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hLarge : M < A)
    (hL : ∀ n ∈ CL, A ≤ n) : pairRadii M CL CU = ∅ :=
```

**Proof method:** Use exact finite membership and arithmetic clipping, with the displayed empty-family condition.

### 25. `reflectedProduct_formula`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem reflectedProduct_formula (M R : ℕ) :
    reflectedProduct M R = (M-R)*(M+R) :=
```

**Proof method:** Finite-set extensionality and the accepted native arithmetic interface.

### 26. `reflectedProduct_square`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem reflectedProduct_square {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    reflectedProduct M R + R^2 = M^2 :=
```

**Proof method:** Use physical subtraction bounds and a polynomial square expansion.

### 27. `admitted_pair_unique_lower`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_pair_unique_lower {M R S : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hS : S ∈ pairRadii M CL CU)
    (heq : lowerEndpoint M R = lowerEndpoint M S) : R = S :=
```

**Proof method:** Cancel the reflected endpoint coordinate on the physical interval using natural-number linear arithmetic.

### 28. `admitted_pair_unique_upper`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_pair_unique_upper {M R S : ℕ}
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hS : S ∈ pairRadii M CL CU)
    (heq : upperEndpoint M R = upperEndpoint M S) : R = S :=
```

**Proof method:** Cancel the reflected endpoint coordinate on the physical interval using natural-number linear arithmetic.

### 29. `mem_leftSignatureRadii_iff`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem mem_leftSignatureRadii_iff {M p k m H start b R : ℕ}
    {CU : Finset ℕ} :
    R ∈ leftSignatureRadii M p k m H start b CU ↔
      R ∈ FiveUP.midpointParitySpace M ∧
      lowerEndpoint M R ∈ eligibleNativeFamily p k m H start b ∧
      upperEndpoint M R ∈ CU :=
```

**Proof method:** Expand finite-set membership and the established native membership equivalences.

### 30. `mem_rightSignatureRadii_iff`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem mem_rightSignatureRadii_iff {M p k m H start b R : ℕ}
    {CL : Finset ℕ} :
    R ∈ rightSignatureRadii M p k m H start b CL ↔
      R ∈ FiveUP.midpointParitySpace M ∧
      lowerEndpoint M R ∈ CL ∧
      upperEndpoint M R ∈ eligibleNativeFamily p k m H start b :=
```

**Proof method:** Expand finite-set membership and the established native membership equivalences.

### 31. `leftSignatureRadii_card_le`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftSignatureRadii_card_le {M p k m H start b : ℕ}
    (hM : 3 ≤ M) (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    (leftSignatureRadii M p k m H start b CU).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k-1) *
        (m-1).choose (k-1) :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 32. `rightSignatureRadii_card_le`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem rightSignatureRadii_card_le {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CL : Finset ℕ) :
    (rightSignatureRadii M p k m H start b CL).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k-1) *
        (m-1).choose (k-1) :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 33. `leftSignatureRadii_empty_of_inactive`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftSignatureRadii_empty_of_inactive {M H start r b k m : ℕ}
    (hb : 2 ≤ b) (hinactive : (k,m) ∉ activatedRootShapes H start r b)
    (CU : Finset ℕ) :
    leftSignatureRadii M (primeAt r) k m H start b CU = ∅ :=
```

**Proof method:** Use exact finite membership and arithmetic clipping, with the displayed empty-family condition.

### 34. `rightSignatureRadii_empty_of_inactive`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem rightSignatureRadii_empty_of_inactive {M H start r b k m : ℕ}
    (hb : 2 ≤ b) (hinactive : (k,m) ∉ activatedRootShapes H start r b)
    (CL : Finset ℕ) :
    rightSignatureRadii M (primeAt r) k m H start b CL = ∅ :=
```

**Proof method:** Use exact finite membership and arithmetic clipping, with the displayed empty-family condition.

### 35. `admitted_left_visibleDepth_threshold`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_left_visibleDepth_threshold {M R q B a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) (hB : B ≠ 0) :
    a ≤ visibleDepth (lowerEndpoint M R) q B ↔
      q^a ∣ lowerEndpoint M R ∧ q^a ∣ B :=
```

**Proof method:** Apply the accepted ESR2 PrimeEX visible-depth threshold equivalence to a positive physical endpoint.

### 36. `admitted_right_visibleDepth_threshold`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_right_visibleDepth_threshold {M R q B a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) (hB : B ≠ 0) :
    a ≤ visibleDepth (upperEndpoint M R) q B ↔
      q^a ∣ upperEndpoint M R ∧ q^a ∣ B :=
```

**Proof method:** Apply the accepted ESR2 PrimeEX visible-depth threshold equivalence to a positive physical endpoint.

### 37. `admitted_left_exponent_residues`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_left_exponent_residues {M R q a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) :
    nativeExponentValue (lowerEndpoint M R) q = a ↔
      lowerEndpoint M R % (q^a) = 0 ∧
        lowerEndpoint M R % (q^(a+1)) ≠ 0 :=
```

**Proof method:** Apply the accepted exact native prime-power frontier/residue equivalence to a positive physical endpoint.

### 38. `admitted_right_exponent_residues`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem admitted_right_exponent_residues {M R q a : ℕ}
    (hM : 3 ≤ M) {CL CU : Finset ℕ}
    (hR : R ∈ pairRadii M CL CU) (hp : Nat.Prime q) :
    nativeExponentValue (upperEndpoint M R) q = a ↔
      upperEndpoint M R % (q^a) = 0 ∧
        upperEndpoint M R % (q^(a+1)) ≠ 0 :=
```

**Proof method:** Apply the accepted exact native prime-power frontier/residue equivalence to a positive physical endpoint.

### 39. `leftSignatureShapeImage_subset_catalog`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftSignatureShapeImage_subset_catalog {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    leftSignatureShapeImage M p k m H start b CU ⊆
      activatedSignatureCatalog p k m H start b hp hk hkm :=
```

**Proof method:** Finite-set extensionality and the accepted native arithmetic interface.

### 40. `leftSignatureShapeImage_card_le_catalog`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftSignatureShapeImage_card_le_catalog {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    (leftSignatureShapeImage M p k m H start b CU).card ≤
      (activatedSignatureCatalog p k m H start b hp hk hkm).card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 41. `leftSignatureShapeImage_card_le_choices`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem leftSignatureShapeImage_card_le_choices {M p k m H start b : ℕ}
    (hp : Nat.Prime p) (hk : 1 ≤ k) (hkm : k ≤ m)
    (CU : Finset ℕ) :
    (leftSignatureShapeImage M p k m H start b CU).card ≤
      (FiveUP.TrackA.PrimorialPopulationV060.generatorCount p - 1).choose (k-1) *
        (m-1).choose (k-1) :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 42. `mem_lowerGpfFiber_iff`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem mem_lowerGpfFiber_iff {M R g : ℕ} {CL CU : Finset ℕ} :
    R ∈ lowerGpfFiber M CL CU g ↔
      R ∈ pairRadii M CL CU ∧
        nativeGreatestPrimeFactor (lowerEndpoint M R) = g :=
```

**Proof method:** Expand finite-set membership and the established native membership equivalences.

### 43. `lowerGpfFiber_subset`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem lowerGpfFiber_subset (M g : ℕ) (CL CU : Finset ℕ) :
    lowerGpfFiber M CL CU g ⊆ pairRadii M CL CU :=
```

**Proof method:** Project finite-filter membership and apply the established parent inclusion.

### 44. `lowerGpfFiber_disjoint`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem lowerGpfFiber_disjoint {M g h : ℕ} (CL CU : Finset ℕ)
    (hne : g ≠ h) :
    Disjoint (lowerGpfFiber M CL CU g) (lowerGpfFiber M CL CU h) :=
```

**Proof method:** Combine canonical key equality with disjoint finite fibers.

### 45. `pairRadii_card_eq_lowerGpf_sum`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pairRadii_card_eq_lowerGpf_sum (M : ℕ) (CL CU : Finset ℕ) :
    (pairRadii M CL CU).card =
      ∑ g ∈ (pairRadii M CL CU).image
        (fun R => nativeGreatestPrimeFactor (lowerEndpoint M R)),
        (lowerGpfFiber M CL CU g).card :=
```

**Proof method:** Partition the admitted radii by actual native lower GPF and sum disjoint finite fibers.

### 46. `pair_residue_sum`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_residue_sum {M R t : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (lowerEndpoint M R % t + upperEndpoint M R % t) % t = (2*M) % t :=
```

**Proof method:** Reduce the exact reflected endpoint sum through Euclidean modular addition.

### 47. `pair_residue_mod_four`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_residue_mod_four {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (lowerEndpoint M R % 4 + upperEndpoint M R % 4) % 4 = (2*M) % 4 :=
```

**Proof method:** Combine endpoint parity, endpoint sum, and exact modulo-four arithmetic.

### 48. `pair_residue_mod_twelve`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_residue_mod_twelve {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (lowerEndpoint M R % 12 + upperEndpoint M R % 12) % 12 = (2*M) % 12 :=
```

**Proof method:** Reduce the exact reflected endpoint sum through Euclidean modular addition.

### 49. `pair_mod_four_zero_class`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_mod_four_zero_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (2*M) % 4 = 0 ↔
      (lowerEndpoint M R % 4 = 1 ∧ upperEndpoint M R % 4 = 3) ∨
      (lowerEndpoint M R % 4 = 3 ∧ upperEndpoint M R % 4 = 1) :=
```

**Proof method:** Combine endpoint parity, endpoint sum, and exact modulo-four arithmetic.

### 50. `pair_mod_four_two_class`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_mod_four_two_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU) :
    (2*M) % 4 = 2 ↔
      (lowerEndpoint M R % 4 = 1 ∧ upperEndpoint M R % 4 = 1) ∨
      (lowerEndpoint M R % 4 = 3 ∧ upperEndpoint M R % 4 = 3) :=
```

**Proof method:** Combine endpoint parity, endpoint sum, and exact modulo-four arithmetic.

### 51. `pair_product_mod_four_of_zero_class`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_product_mod_four_of_zero_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hc : (2*M) % 4 = 0) : reflectedProduct M R % 4 = 3 :=
```

**Proof method:** Use odd endpoint residue classification and exact modular multiplication.

### 52. `pair_product_mod_four_of_two_class`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem pair_product_mod_four_of_two_class {M R : ℕ} (hM : 3 ≤ M)
    {CL CU : Finset ℕ} (hR : R ∈ pairRadii M CL CU)
    (hc : (2*M) % 4 = 2) : reflectedProduct M R % 4 = 1 :=
```

**Proof method:** Use odd endpoint residue classification and exact modular multiplication.

### 53. `mem_placedSpeciesPairRadii_iff`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem mem_placedSpeciesPairRadii_iff {M R : ℕ}
    {ab : NamedArithmeticSpecies × NamedArithmeticSpecies} {CL CU : Finset ℕ} :
    R ∈ placedSpeciesPairRadii M ab CL CU ↔
      R ∈ speciesCell M ab ∧
      lowerEndpoint M R ∈ CL ∧ upperEndpoint M R ∈ CU :=
```

**Proof method:** Expand finite-set membership and the established native membership equivalences.

### 54. `placedSpeciesPairRadii_subset_cell`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_subset_cell (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    placedSpeciesPairRadii M ab CL CU ⊆ speciesCell M ab :=
```

**Proof method:** Project finite-filter membership and apply the established parent inclusion.

### 55. `placedSpeciesPairRadii_subset_pair`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_subset_pair (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    placedSpeciesPairRadii M ab CL CU ⊆ pairRadii M CL CU :=
```

**Proof method:** Project finite-filter membership and apply the established parent inclusion.

### 56. `placedSpeciesPairRadii_card_le_cell`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_card_le_cell (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤ (speciesCell M ab).card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 57. `placedSpeciesPairRadii_card_le_pair`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_card_le_pair (M : ℕ)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤ (pairRadii M CL CU).card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 58. `placedSpeciesPairRadii_disjoint`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_disjoint {M : ℕ}
    {ab cd : NamedArithmeticSpecies × NamedArithmeticSpecies} (hne : ab ≠ cd)
    (CL CU DL DU : Finset ℕ) :
    Disjoint (placedSpeciesPairRadii M ab CL CU)
      (placedSpeciesPairRadii M cd DL DU) :=
```

**Proof method:** Combine canonical key equality with disjoint finite fibers.

### 59. `placedSpeciesPairRadii_card_le_min`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_card_le_min {M : ℕ} (hM : 3 ≤ M)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤ min CL.card CU.card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

### 60. `placedSpeciesPairRadii_odd_floor_envelope`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_odd_floor_envelope {M : ℕ} (hM : 3 ≤ M)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    placedSpeciesPairRadii M ab CL CU ⊆
      radiusFloorEnvelope M (oddSpeciesMinimum ab.1) (oddSpeciesMinimum ab.2) :=
```

**Proof method:** Instantiate the accepted native physical endpoint geometry or parity theorem.

### 61. `placedSpeciesPairRadii_card_le_odd_envelope`

**Arithmetic range:** Universal to infinity under the displayed hypotheses.

**Exact Lean statement:**

```lean
theorem placedSpeciesPairRadii_card_le_odd_envelope {M : ℕ} (hM : 3 ≤ M)
    (ab : NamedArithmeticSpecies × NamedArithmeticSpecies) (CL CU : Finset ℕ) :
    (placedSpeciesPairRadii M ab CL CU).card ≤
      (radiusFloorEnvelope M (oddSpeciesMinimum ab.1)
        (oddSpeciesMinimum ab.2)).card :=
```

**Proof method:** Transfer finite-set inclusion, injection, ESR2 binomial choice count, or certified envelope cardinality.

## ESR3 relationships to the existing 5UP proof tree

ESR1 provides native integer realization and canonical support/exponent choices. ESR2 provides the fixed-GPF, support-count, multiplicity and height-bounded source family together with PrimeEX thresholds. ESR3 projects those finite source families to the canonical `midpointParitySpace M` through exact lower and upper endpoint coordinates. It retains actual native GPF and full carrier identity while grouping by normalized exponent shape.

ESR3 uses `TrackF_ES_BoundedPhysicalCounts` and `TrackF_ES_PhysicalCellActivation` for native physical radius envelopes, distinct projected carriers, exact parity, endpoint-floor clipping, and existing native species cells. The L0–L4 geometric carrier handoff identifies the same midpoint/radius/product objects and provides the product/radius inverse equivalence as an established parallel geometric interface.

At each admissible `M ≥ 3`, `L=M−R`, `U=M+R` and `C=LU` obey `L+U=2M` and `C+R²=M²`. The admitted radius set is a finite filter of the physical carrier. Its lower and upper projections are injective, so each distinct admitted radius corresponds to one distinct lower and one distinct upper endpoint.

The modulo-four and modulo-twelve theorems express exact necessary residue compatibility. The PrimeEX endpoint theorems express exact visible prime-power depth and native exponent frontiers. The GPF-fiber theorem partitions actual admitted radii into disjoint native-root groups. The combined families provide the distinct physical membership and finite upper-bound interface for ESR4 proper-incidence accounting and ESR5 capacity integration.

## Finite arithmetic controls

The deterministic integer oracle tests every physical radius at every midpoint `3 ≤ M ≤ 2000` (999,000 radius instances) and checks exact pair sum, parabola, odd endpoints, modulo-four product class, modulo-twelve sum, and both endpoint projection cardinalities. It additionally tests 248 midpoint-indexed finite family filters with native prime supports/exponent signatures and checks the three named boundary fixtures at `E=6,10,18`. These statements refer to the specified finite controls; the parameterized Lean declarations have their respective displayed universal scopes.

## Receiving acceptance

Run `bash RUN_ESR3.sh --project ~/Fork/FiberSpaceCombined` after the ESR2 staged imports are available in the receiving project. The runner records Lean exit status, 61 ordered foundation reports, allowed foundations, source SHA-256, elapsed time, six-core affinity and process-tree PSS with the 15 GB panic threshold. The source is staged independently of active kernel files.
