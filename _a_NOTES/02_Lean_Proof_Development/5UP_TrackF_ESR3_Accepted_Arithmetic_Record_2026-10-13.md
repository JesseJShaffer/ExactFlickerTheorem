---
title: "5UP Track F ESR3 — Accepted Arithmetic Theorems, Identities and Methods"
date: "2026-10-13"
timezone: "America/Phoenix"
version: "1.0"
status: "Accepted staged receiving-kernel compilation and complete foundation audit"
module: "TrackF_ES_PhysicalSignaturePlacement"
package: "5UP_TrackF_ESR3_v0_3_4"
receiving_host_receipt: "20261014T035853474478Z"
parent_host_receipt: "20261014T010829282972Z"
logical_namespace: "FiveUP.TrackF.ExactSpecies.PhysicalSignaturePlacementESR3"
public_theorem_count: 61
cumulative_documented_ordered_reports: 1197
---

# Track F ESR3 accepted arithmetic record

## 1. Acceptance and arithmetic scope

The ESR3 v0.3.4 receiving-host run **accepted** the physical signature placement module on October 13, 2026 (America/Phoenix). Its source contains **61 public theorem declarations**, and the receiving proof audit printed **61 corresponding ordered foundation reports**. The source, log and manifest inventories agree name by name and in order. The consumer successfully resolved the staged compiled ESR3 module and the selected physical-placement interfaces.

**Universal arithmetic — to infinity.** Every parameterized ESR3 theorem in section 7 holds for every natural-number parameter, finite endpoint family, and named arithmetic-species value satisfying its exact Lean hypotheses. For instance, the laws with `hM : 3 ≤ M` apply at every midpoint `M ≥ 3`. Height-bounded families are defined by finite range constructions for **arbitrarily chosen finite heights H**. Their theorems hold for every admissible height and associated finite family. The definitions and proof certificates use ordinary exact natural-number arithmetic, finite-set reasoning, native prime support/exponents, and established physical geometry.

**Exact finite controls — previously executed.** The ESR3 v0.3.4 source manifest records a deterministic arithmetic census across **1,998 midpoints** (`3 ≤ M ≤ 2000`) and **999,000 physical-radius instances**, together with **248 filtered shells** and **3 boundary shells**. This finite census is a separate arithmetic-control record; the new receiving receipt certifies the universal Lean theorem stage.

**Receiving acceptance mode.** The package was built in an isolated staged `.olean` root using the host's current dependencies, while the receiving toolchain, Lake configuration, and manifest hashes were preserved. The host audit and consumer provide a reproducible staged acceptance record. Registered source installation is tracked separately through the receiving project's normal integration workflow.

## 2. Receiving evidence and independent checks

| Evidence | Verified value |
|---|---|
| Host receipt | `20261014T035853474478Z.zip` / `ESR3_summary.json` |
| Receiving checkout | `/home/js-one/Fork/FiberSpaceCombined` |
| Lean toolchain | `leanprover/lean4:v4.35.0-rc3` |
| Package | `5UP_TrackF_ESR3_v0_3_4` |
| Stages with exit code zero | **12 / 12** |
| Prerequisites | Six accepted sequential stages |
| ESR1 public foundation reports in this run | **49** |
| ESR2 activation foundation reports in this run | **28** |
| ESR2 depth foundation reports in this run | **17** |
| ESR3 public foundation reports in this run | **61** |
| Four-module foundation reports in this run | **155** |
| Parent accepted ordered inventory | **1,136** (receipt `20261014T010829282972Z`) |
| Parent inventory + new ESR3 reports | **1,197** |
| ESR3 consumer | Compiled successfully, exit status zero |
| Approved logical foundation names | `propext`, `choice` / `Classical.choice`, `Quot.sound` |
| Source/compiled artifact digest comparisons | **4 / 4 matched** |
| ESR3 theorem declarations matched to source audits | **61 / 61 in order** |
| Sum of recorded stage durations | **122.132 seconds** |
| Highest recorded per-stage process-group PSS | **6,927,994,880 bytes** |
| CPU affinity | Cores 0 through 5; two Lean threads |
| Memory panic threshold | **15,000,000,000 bytes** |
| Recorded full-run exit status | **0** |
| Toolchain/configuration snapshot | Same hashes before and after the run |

**Foundation audit method:** The audit compares the source's ordered `#print axioms` names with the printed declarations, parses each dependency list, checks the approved foundation basis, checks all four `.olean` SHA-256 hashes, compares the ESR3 source SHA-256 to the manifest and host receipt, and reads the consumer and stage exit results. The report inventory is reproducible from the accompanying receipt and source package.

**Inventory accounting method:** The 94 ESR1/ESR2 reports printed during the ESR3 run are recompilations of accepted parent interfaces. The prior accepted ledger contains 1,136 ordered reports. Adding ESR3's 61 new declarations gives **1,197 cumulative documented ordered reports**. This cumulative count combines the cited accepted parent receipt with the new ESR3 source/host audit.

## 3. Native physical carrier and exact coordinate identities

For an admissible midpoint `M ≥ 3`, set `E = 2*M` and let the native physical radius domain be `FiveUP.midpointParitySpace M`. For any two finite sets of endpoint candidates `CL` and `CU`, ESR3 defines the admitted radius family:

```lean
pairRadii M CL CU :=
  (FiveUP.midpointParitySpace M).filter
    (fun R => lowerEndpoint M R ∈ CL ∧ upperEndpoint M R ∈ CU)
```

The accepted endpoint identities and inequalities, for each admitted R, are:

\[
L=M-R,\quad U=M+R,\quad 3\le L\le U,\quad L+U=2M,\quad C=LU,
\]
\[
L\equiv U\equiv 1\pmod 2,\qquad C+R^2=M^2.
\]

**Method:** Finite-set filter equivalence, the accepted midpoint parity space and endpoint geometry, natural subtraction under its certified physical radius bound, and the exact ring identity for `(M-R)*(M+R)+R²`.

**Distinct physical accounting:** Admitted lower endpoints and upper endpoints are injective images of the radius family at the specified midpoint. The accepted counting bounds include

\[
|\operatorname{pairRadii}(M,CL,CU)|\le
\min(|CL|,|CU|),
\qquad
|\operatorname{pairRadii}(M,CL,CU)|\le|\operatorname{midpointParitySpace}(M)|.
\]

The pair-family cardinality equals either endpoint-image cardinality under its Lean hypotheses. **Method:** Endpoint injectivity and `Finset.card_image_iff`, finite-filter subset inclusion and cardinal monotonicity.

**Certified floors:** If every `x ∈ CL` satisfies `A ≤ x` and every `y ∈ CU` satisfies `B ≤ y`, then

\[
\operatorname{pairRadii}(M,CL,CU)
\subseteq\operatorname{radiusFloorEnvelope}(M,A,B).
\]

The associated cardinal bound holds for every admissible midpoint. The admitted family is empty when the stated floor hypotheses combine with `2*M < A+B`, or when `M < A` and the lower-family floor applies. **Method:** Endpoint inequalities, radius-bound equivalences, finite-set subset extensionality, and Presburger arithmetic.

## 4. Exact ESR1/ESR2 signature-to-physical placement

ESR3 reuses ESR2's `eligibleNativeFamily p k m H start b` as a finite native integer family. Its `leftSignatureRadii` and `rightSignatureRadii` apply that family to one endpoint of the reflected physical pair and a separate finite family to the other endpoint.

For prime `p` and `1 ≤ k ≤ m`, ESR3 certifies both admitted endpoint-cardinality bounds:

\[
|\operatorname{leftSignatureRadii}|,
|\operatorname{rightSignatureRadii}|
\le
\binom{\operatorname{generatorCount}(p)-1}{k-1}
\binom{m-1}{k-1}.
\]

For `(k,m)` outside the ESR2 activated root/depth catalog with certified `b ≥ 2`, the corresponding admitted physical signature families are empty. The theorem retains the fixed GPF root `primeAt r` and all native activation parameters.

**Method:** ESR1 support/cut realizations, ESR2 native/generated family equality and finite cardinal bounds, injective radius-to-endpoint projection and exact finite-set filtering. ESR2's inactive-family theorem supplies empty-family certificates for the reflected physical images.

**Normalized shape:** ESR3's `leftSignatureShapeImage` is the finite image of admitted lower endpoint carriers under `normalizedNativeShape`. Its shape membership lies in ESR2's `activatedSignatureCatalog`, and its cardinality is bounded both by that catalog and by ESR1's binomial choice count. The integer carrier retains the full prime-labelled profile used by these relations.

## 5. PrimeEX depth, GPF fibers, residues, and named species

### 5.1 Exact PrimeEX coordinates — to infinity

For prime q, positive anchor B, and an admitted left or right endpoint x, ESR3 proves

\[
a\le\operatorname{visibleDepth}(x,q,B)
\iff(q^a\mid x\land q^a\mid B).
\]

The exact native exponent characterization on either endpoint is

\[
\operatorname{nativeExponentValue}(x,q)=a
\iff
x\bmod q^a=0\ \land\ x\bmod q^{a+1}\ne0.
\]

**Method:** Admission supplies positive odd endpoints, ESR2's visible-depth threshold and exact residue-frontier theorems identify the corresponding prime-power divisibility conditions.

### 5.2 Fixed GPF fiber partition — to infinity

`lowerGpfFiber M CL CU g` filters the admitted radii by the GPF of the lower endpoint. Distinct GPF labels identify disjoint fibers, and the exact finite decomposition is

\[
|\operatorname{pairRadii}(M,CL,CU)|
=\sum_{g\in\operatorname{GPFImage}}
|\operatorname{lowerGpfFiber}(M,CL,CU,g)|.
\]

**Method:** `Finset.card_eq_sum_card_fiberwise`, exact GPF label equality, and disjointness of distinct filters.

### 5.3 Modular endpoint compatibility — to infinity

For every natural modulus t and each admitted pair,

\[
((L\bmod t)+(U\bmod t))\bmod t=2M\bmod t.
\]

The source specializes this to moduli 4 and 12. Its two modulo-four target classes have exact endpoint and product residues:

| Target | Endpoint residues `(L % 4, U % 4)` | Product `C % 4` |
|---|---|---|
| `2*M % 4 = 0` | `(1,3)` or `(3,1)` | `3` |
| `2*M % 4 = 2` | `(1,1)` or `(3,3)` | `1` |

**Method:** Native endpoint sum, oddness of both endpoints, arithmetic residue classification, `Nat.add_mod` and `Nat.mul_mod`, and exact rewriting under the certified residue cases.

### 5.4 Named physical species and certified envelopes — to infinity

`placedSpeciesPairRadii M ab CL CU` intersects the native physical species cell `speciesCell M ab` with the independently selected endpoint families. The accepted theorems certify membership, inclusion in both species and pair carriers, disjointness across distinct named species pairs, and bounds by the cardinalities of the cell, endpoint sets and their minimum. Using the native odd-species minima gives the inclusion and count bound

\[
\operatorname{placedSpeciesPairRadii}(M,ab,CL,CU)
\subseteq
\operatorname{radiusFloorEnvelope}
(M,\operatorname{oddSpeciesMinimum}(ab_1),
\operatorname{oddSpeciesMinimum}(ab_2)).
\]

**Method:** Native species-cell partition, finite-filter intersection, established odd-species floors, and finite-set cardinal monotonicity.

## 6. Project relationships and custody

| Project surface | Accepted role of ESR3 |
|---|---|
| ESR1 signature realization | Exact reconstruction of prime support/exponent choices as distinct native integer carriers |
| ESR2 bounded activation | Eligible native families, activated root/depth catalogs, normalized shapes, PrimeEX frontiers |
| Track A geometric carrier and inverse | Physical midpoint/radius interpretation and reflected integer-product geometry |
| Track F existing Exact Species cell layer | Native species membership, odd-species minima, certified finite physical envelopes |
| ESR3 | Intersects native signature families with the physical endpoint carrier; preserves unique radius ownership, exact counting, GPF fibers and modular compatibility |
| ESR4 proper-support bridge | Receives the certified physical carrier and native endpoint support coordinates |
| ESR5 capacity integration | Receives the admitted distinct-radius cardinality and certified envelope inequalities |

**Receiving source SHA-256** — `TrackF_ES_PhysicalSignaturePlacement.lean`:

```text
b580534d8dccfbdcb92be706216574eaa361649101059f66461122940bf93a43
```

**Staged compiled artifact SHA-256** — `TrackF_ES_PhysicalSignaturePlacement.olean`:

```text
4176120b92603677c52bd98767f38bf09fd81dd50d08d30d99236e4e94de5bff
```

| Imported parent module | Source SHA-256 | Staged `.olean` SHA-256 |
|---|---|---|
| `TrackF_ES_SignatureChoiceRealization` | `5cc1493632aad44f04c917e64ac516a845b2218e1e810750928f573d5ecf1f1c` | `d01453212276c5615fe1a3bfd791d36f7f5c51db482adb91b7aaed1057c2e7f9` |
| `TrackF_ES_BoundedSignatureActivation` | `14d32c1e76675d3b847086695b625d5de773489f9b3364a3132b1f2a88c81e30` | `185bc45134ade68727afd69bf15aa8c9cbc2f0483ff3b4f2e1294166b99d607b` |
| `TrackF_EX_BoundedDepthCoordinates` | `0c5e223c70cf620e42b547c326e90b58fe1406f5c077e00f50adca9969cb322d` | `bb5041fd33cd4e7fcc8754335fcb3e02c9b59d02d2f7806ae26664c99bcd5419` |

The logs record working-tree modifications in the host's Mathlib and Batteries dependencies. All 12 stages passed using that host state; the checkpoint's toolchain, Lake and manifest hashes are preserved in the before/after source/configuration inventory.

## 7. All 61 public theorem statements and methods — universal arithmetic to infinity

Every numbered statement below is reproduced from the accepted ESR3 v0.3.4 source catalog. The exact quantifiers, hypotheses, arithmetic definitions, finite-set constructions, relations and proof methods are the operative mathematical scope of each theorem.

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


## v0.3.2 source correction receipt

The theorem statements, physical carrier definitions, counting predicates and ordered 61-report inventory agree with the v0.3.1 source. The two modular-four product proof bodies now group each endpoint residue explicitly before multiplication, aligning the expression with `Nat.mul_mod`. This source-stage correction is a syntactic elaboration repair; the receiving host will certify compilation and the theorem foundations.

Accepted ESR1 and ESR2 theorem interfaces, universal parameter hypotheses and fixed arithmetic controls remain the receiving baseline.

## v0.3.3 proof closure receipt

The v0.3.2 receiving attempt completed the prerequisites and ESR1/ESR2 parent compilations and located four redundant arithmetic-normalization steps in the two modulo-four product proof bodies. Each `rw [h.1, h.2]` substitution completes its branch. Version v0.3.3 retains the same product/residue identities, universal parameter hypotheses, pair-admission predicates and ordered 61-name theorem audit. The proof method uses the established endpoint residue classification and `Nat.mul_mod` to derive the product class. The receiving host will record the Lean compiler acceptance and foundation inventory for this revision.


## 8. Source and receipt inventory

- Source package: `5UP_TrackF_ESR3_v0_3_4.zip`.
- Receiving host evidence: `20261014T035853474478Z.zip`.
- Stage summary: `ESR3_summary.json`.
- ESR3 foundation printout: `TrackF_ES_PhysicalSignaturePlacement.log`.
- Import consumer: `ESR3_consumer.log`.
- Four staged binaries: `staged-oleans/*.olean`.
- Source theorem signature and audit order: `ESR3_SOURCE_MANIFEST.json`.
- Parent arithmetic record: `5UP_TrackF_ESR2_Accepted_Arithmetic_Record_2026-10-13.md`.

**Acceptance statement:** ESR3 physical signature placement is accepted as a 61-theorem, universally quantified Lean 4 receiving layer in the specified staging environment. Every formula is interpreted over the carrier and hypotheses in its formal theorem signature, with separate exact finite-control ranges and exact source/compiled-artifact custody.
