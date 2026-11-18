# Batch 063 — LedgerLog2 Verified Arithmetic: September 21 LPF and Signed Prefix

**Project:** 5UP-MUR-Space / ProjectReview
**Archive:** `ProjectReview/Batches/Batch_063_Verified_Arithmetic.md`
**Research snapshot:** 2026-09-21, reviewed 2026-10-14
**Corpus:** 12 direct source files from `LedgerLog2/2026-09-21/`; six Lean files, two Python scripts, two original Lean build logs, canonical mathematical checkpoint, and discussion context. All originals remain preserved.

## Classification standard

**Universal arithmetic:** algebraic and finite-set identities that hold for every value in their stated mathematical domains. **Conditional:** named inequalities and source-certified hypotheses are part of each theorem statement. **Formal evidence:** historical host log reporting specific compiled modules and printed axiom results. **Finite:** exact integer/rational checks with explicit bounds and no extrapolation. **Research directives:** defined mathematical targets for subsequent verification. The Lean statements retain the original source imports, theorem signatures and proof clauses.

### Corpus integrity and source-specific caveats

- The **full physical geometric ray capacity** `ZRayCapacity(M,p)=⌊2M/p⌋`, the **midpoint-anchored broad sliding quotient capacity**, and the **window-specific LPF/cofactor capacity** are separately defined populations. Their source and carrier hypotheses are written at each use.
- The full-carrier `prefixSurvivorReserve` source expression includes the cardinality of `finalOddSurvivors`; the signed CRT prefix-error source expressions include the observed `prefixSurvivors` cardinality. These are exact source-level identities. The independent-envelope objective is expressed by a separately proved upper bound and lower reserve.
- Raw interval length `L`, inclusive `slidingWindow=[0,L]` offset radius count and parity-valid physical population `A₀` are distinct units. All independent CRT baseplate checks below normalize the candidate count explicitly.
- The historical successful 8,984-job build certifies its named geometric modules and printed foundation declarations at that host snapshot. The 9,187-job source log records an earlier geometry import-collision attempt. These receipts are preserved chronologically.

## Source register — LedgerLog2 September 21

| ID | Original preserved source | Bytes | Source use |
|---|---|---:|---|
| S01 | [LPFSlidingTailBound.lean](https://drive.google.com/file/d/14wJny4UB-WuLVLcpMwf4WRO5NVm8ThGU/view) | 9,843 | Exact midpoint-anchored physical-window count, quotient cofactor caps and conditional strict certificate |
| S02 | [LPFDirectCertificate.lean](https://drive.google.com/file/d/1bXu91IqoOTZsFBda5tq64MgEoNgvYb3r/view) | 3,157 | Full-carrier final-survivor plus tail-new-hit reserve and geometric tail capacity |
| S03 | [LPFCrtPrefixBound.lean](https://drive.google.com/file/d/19wqdJ4rPu1jN0uQww-9DuEZBYBE9Ji4j/view) | 2,975 | Exact definitional CRT-mass-minus-observed-error and strict conditional interface |
| S04 | [LPFSlidingPrefixBound.lean](https://drive.google.com/file/d/1wCwHQ-qjYLvNuVP9iKFPSsqdZ0HPDWY6/view) | 2,872 | Exact allowable-defect rearrangement on the midpoint prefix |
| S05 | [LPFGeometricPrefixBound(3).lean](https://drive.google.com/file/d/1tvbaPwkhxGiIk3Jhc1GOi80bT2uQf-Xg/view) | 8,120 | Injective p-multiple capacity and weighted prefix discrepancy cap |
| S06 | [LPFGeometricTailBound(3).lean](https://drive.google.com/file/d/1UC_Bz-uhieYcEHdQXUrQNLizKq9jHfyM/view) | 3,198 | Geometric tail discrepancy cap and re-use of prefix module owner bound |
| S07 | [5UP_Direct_Certificate_Search.py](https://drive.google.com/file/d/1G4pfEIWVZt5qj4Pqvx4AnV4pJ70E27uf/view) | 4,128 | Odd Goldbach-source enumeration, stage-new hits, broad cofactor bound and weighted hybrid search |
| S08 | [5UP_Analytic_Prefix_Envelope_REJECTED_2026-09-21.py](https://drive.google.com/file/d/1s7u362j5FcXeZf8zfNEBDHxrC1wFJM_6/view) | 3,643 | Reproducible historical phase-bound regression and exact boundary-defect reference |
| S09 | [5UP_LedgerLog2_Canonical_Research_Update_2026-09-21.md](https://drive.google.com/file/d/1xC2RVD5uxCiH4hSe4fW492HpBz34YxHE/view) | 14,984 | Canonical definitions and separation of LPF restricted and broad quotient tails |
| S10 | [HideoDiscussion.txt](https://drive.google.com/file/d/1Ya7cEdIW3LW8BJGzxltsHY4_YZSGdVs7/view) | 11,193 | Historic cut-off sweep, reported target 4,924,920, full-tail-zero observation |
| S11 | [lake-build.log](https://drive.google.com/file/d/1OvKtj3qd5_9nihvoJf1ryXrvYVyCRp2b/view) | 23,490 | Historical 9,187-job build attempt and geometric import collision |
| S12 | [geometric-bounds-retest.log](https://drive.google.com/file/d/1aO0s4ACqBofVefihAH_EqkkP__mv6Npt/view) | 8,099 | Historical 8,984-job successful geometric-module retest and dependency axiom samples |

## Record classification

| Category | Records |
|---|---:|
| Exact mathematical definition | 19 |
| Universal exact arithmetic identity | 32 |
| Universal exact conditional theorem | 12 |
| Source-reported Lean/formal validation | 7 |
| Source-reported bounded arithmetic | 3 |
| Independently verified finite arithmetic | 9 |
| Source-provenance and implementation finding | 8 |
| Precisely scoped research directive | 6 |
| **Total** | **96** |

## Individually numbered records

#### PR-063-001 — LPFSlidingTailBound.lean: slidingWindow

**Classification:** Exact mathematical definition

**Statement:** `slidingWindow` — `Finset.Icc 0 L` (inclusive). Literal source declaration:

```lean
def slidingWindow (L : ℕ) : Finset ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S01; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Anchors the candidate region at the midpoint in radius coordinates; the legal parity filter comes later.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `slidingWindow`

#### PR-063-002 — LPFSlidingTailBound.lean: slidingZRayCapacity

**Classification:** Exact mathematical definition

**Statement:** `slidingZRayCapacity` — Count the lower and upper quotient intervals, each inclusive.. Literal source declaration:

```lean
noncomputable def slidingZRayCapacity (M L p : ℕ) : ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S01; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Supplies a broad, computable capacity for raw p-divisibility at any source-filtered subset of `[0,L]`.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `slidingZRayCapacity`

#### PR-063-003 — LPFSlidingTailBound.lean: window_raw_hits_bound

**Classification:** Universal exact arithmetic identity

**Statement:** `window_raw_hits_bound` — exact source declaration:

```lean
lemma window_raw_hits_bound (M L p : ℕ) (_hp : 0 < p) {S : Finset ℕ} (hS : S ⊆ slidingWindow L) (hL : L ≤ M) :
  (S.filter (fun R => p ∣ M - R ∨ p ∣ M + R)).card ≤ slidingZRayCapacity M L p
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Each divisible endpoint maps injectively to its quotient in the clipped lower/upper interval; bound the union by the sum of image cardinalities.

**Method / project relationship:** Native Ray/Shear quotient interval bound, with `p>0`, `L≤M`, and carrier subset guard.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `window_raw_hits_bound`

#### PR-063-004 — LPFSlidingTailBound.lean: prefixSurvivors

**Classification:** Exact mathematical definition

**Statement:** `prefixSurvivors` — `slidingWindow L ∩ goldbachOffsetSpace M`, filtered by all prefix `PairedObstructs` predicates.. Literal source declaration:

```lean
noncomputable def prefixSurvivors (M L z : ℕ) : Finset ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S01; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Exact proper-prime candidate reserve for the same physical prefix.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `prefixSurvivors`

#### PR-063-005 — LPFSlidingTailBound.lean: slidingTailCapacity

**Classification:** Exact mathematical definition

**Statement:** `slidingTailCapacity` — Sum `slidingZRayCapacity M L p` for generators with `z<p`.. Literal source declaration:

```lean
noncomputable def slidingTailCapacity (M L z : ℕ) : ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S01; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** A broad upper-owner capacity sharing the same anchored radius window.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `slidingTailCapacity`

#### PR-063-006 — LPFSlidingTailBound.lean: prefix_survivor_hit_in_tail

**Classification:** Universal exact arithmetic identity

**Statement:** `prefix_survivor_hit_in_tail` — exact source declaration:

```lean
lemma prefix_survivor_hit_in_tail (M L z R : ℕ)
  (hR_pref : R ∈ prefixSurvivors M L z)
  (hR_not_goldbach : R ∉ goldbachZeroMultiplicitySet M) :
  ∃ p ∈ (primeGenerators M).filter (fun p => z < p), p ∣ M - R ∨ p ∣ M + R
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** From absence in the zero-multiplicity carrier obtain a proper prime obstruction. The prefix filter makes its label exceed z; erase properness to derive raw divisibility.

**Method / project relationship:** Links exact physical pair failure to one remaining prime label.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `prefix_survivor_hit_in_tail`

#### PR-063-007 — LPFSlidingTailBound.lean: card_failed_survivors_le_tailCapacity

**Classification:** Universal exact arithmetic identity

**Statement:** `card_failed_survivors_le_tailCapacity` — exact source declaration:

```lean
lemma card_failed_survivors_le_tailCapacity (M L z : ℕ) (hL : L ≤ M) :
  ((prefixSurvivors M L z) \ goldbachZeroMultiplicitySet M).card ≤ slidingTailCapacity M L z
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Map each failed prefix survivor into a tail-labeled hit fiber; use finite biUnion cardinality and the per-prime quotient capacity.

**Method / project relationship:** Gives an independently placed upper capacity for the physical midpoint prefix.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `card_failed_survivors_le_tailCapacity`

#### PR-063-008 — LPFSlidingTailBound.lean: goldbach_verified_of_sliding_direct_certificate

**Classification:** Universal exact conditional theorem

**Statement:** `goldbach_verified_of_sliding_direct_certificate` — exact source declaration:

```lean
theorem goldbach_verified_of_sliding_direct_certificate (M L z : ℕ) (hM : 3 ≤ M) (hL : L ≤ M)
  (h_cert : slidingTailCapacity M L z < (prefixSurvivors M L z).card) :
  0 < (goldbachSet M).card
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Split prefix survivors into Goldbach intersection and failed remainder. Strict reserve over capacity forces nonempty witness intersection, then transport cardinality to `goldbachSet`.

**Method / project relationship:** Conditional physical Goldbach extraction for `M≥3` and `L≤M`.

**Source:** S01 — LPFSlidingTailBound.lean, source declaration `goldbach_verified_of_sliding_direct_certificate`

#### PR-063-009 — LPFDirectCertificate.lean: tailNewHits

**Classification:** Exact mathematical definition

**Statement:** `tailNewHits` — Sum `physicalNewHitsOdd M p` over all odd generators `p>z`.. Literal source declaration:

```lean
noncomputable def tailNewHits (M z : ℕ) : ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S02; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Exact count of stage-new physical obstructions in the remaining prime list.

**Source:** S02 — LPFDirectCertificate.lean, source declaration `tailNewHits`

#### PR-063-010 — LPFDirectCertificate.lean: tailZRayCapacity

**Classification:** Exact mathematical definition

**Statement:** `tailZRayCapacity` — Sum `ZRayCapacity M p` over all odd generators `p>z`.. Literal source declaration:

```lean
noncomputable def tailZRayCapacity (M z : ℕ) : ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S02; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Full-carrier geometric upper bound for the exact tail-new-hit count.

**Source:** S02 — LPFDirectCertificate.lean, source declaration `tailZRayCapacity`

#### PR-063-011 — LPFDirectCertificate.lean: tailNewHits_le_tailZRayCapacity

**Classification:** Universal exact arithmetic identity

**Statement:** `tailNewHits_le_tailZRayCapacity` — exact source declaration:

```lean
theorem tailNewHits_le_tailZRayCapacity (M z : ℕ) (hM : 3 ≤ M) :
  tailNewHits M z ≤ tailZRayCapacity M z
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Bound each stage-new hit count by the common geometric `ZRayCapacity`; sum over all tail primes.

**Method / project relationship:** A full-carrier counterpart to the midpoint-prefix union bound.

**Source:** S02 — LPFDirectCertificate.lean, source declaration `tailNewHits_le_tailZRayCapacity`

#### PR-063-012 — LPFDirectCertificate.lean: prefixSurvivorReserve

**Classification:** Exact mathematical definition

**Statement:** `prefixSurvivorReserve` — `(finalOddSurvivors M).card + tailNewHits M z`.. Literal source declaration:

```lean
noncomputable def prefixSurvivorReserve (M z : ℕ) : ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S02; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Algebraically represents the exact prefix reserve using the final witness carrier; numerical independence must be supplied by another construction.

**Source:** S02 — LPFDirectCertificate.lean, source declaration `prefixSurvivorReserve`

#### PR-063-013 — LPFDirectCertificate.lean: final_survivors_eq_reserve_sub_tailHits

**Classification:** Universal exact arithmetic identity

**Statement:** `final_survivors_eq_reserve_sub_tailHits` — exact source declaration:

```lean
theorem final_survivors_eq_reserve_sub_tailHits (M z : ℕ) :
  (finalOddSurvivors M).card = prefixSurvivorReserve M z - tailNewHits M z
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Unfold `prefixSurvivorReserve=final.card+tailNewHits`; apply natural-number add/sub cancellation.

**Method / project relationship:** Exact arithmetic identity expressing the selected definition of the reserve.

**Source:** S02 — LPFDirectCertificate.lean, source declaration `final_survivors_eq_reserve_sub_tailHits`

#### PR-063-014 — LPFDirectCertificate.lean: goldbach_verified_of_direct_certificate

**Classification:** Universal exact conditional theorem

**Statement:** `goldbach_verified_of_direct_certificate` — exact source declaration:

```lean
theorem goldbach_verified_of_direct_certificate (M z : ℕ) (hM : 3 ≤ M)
  (h_cert : tailZRayCapacity M z < prefixSurvivorReserve M z) :
  0 < (goldbachSet M).card
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Combine `tailNewHits≤tailZRayCapacity` with `tailZRayCapacity<prefixSurvivorReserve`; rewrite the reserve subtraction and identify final survivors with the canonical Goldbach set.

**Method / project relationship:** Conditional complete-physical-carrier Goldbach extraction.

**Source:** S02 — LPFDirectCertificate.lean, source declaration `goldbach_verified_of_direct_certificate`

#### PR-063-015 — LPFCrtPrefixBound.lean: slidingStageFraction

**Classification:** Exact mathematical definition

**Statement:** `slidingStageFraction` — `1 - localRayCount M p / p` over `ℝ`.. Literal source declaration:

```lean
noncomputable def slidingStageFraction (M p : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S03; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Single-stage CRT fractional reference mass.

**Source:** S03 — LPFCrtPrefixBound.lean, source declaration `slidingStageFraction`

#### PR-063-016 — LPFCrtPrefixBound.lean: slidingContinuousMass

**Classification:** Exact mathematical definition

**Statement:** `slidingContinuousMass` — `L` times the product of `slidingStageFraction` through `z`.. Literal source declaration:

```lean
noncomputable def slidingContinuousMass (M L z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S03; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Raw length-scaled algebraic comparator; physical parity-valid count requires its own normalization.

**Source:** S03 — LPFCrtPrefixBound.lean, source declaration `slidingContinuousMass`

#### PR-063-017 — LPFCrtPrefixBound.lean: slidingBoundaryError

**Classification:** Exact mathematical definition

**Statement:** `slidingBoundaryError` — `slidingContinuousMass - prefixSurvivors.card`.. Literal source declaration:

```lean
noncomputable def slidingBoundaryError (M L z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S03; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Exact signed difference using the observed prefix; useful as a telescope/reference.

**Source:** S03 — LPFCrtPrefixBound.lean, source declaration `slidingBoundaryError`

#### PR-063-018 — LPFCrtPrefixBound.lean: prefix_survivors_eq_mass_sub_error

**Classification:** Universal exact arithmetic identity

**Statement:** `prefix_survivors_eq_mass_sub_error` — exact source declaration:

```lean
theorem prefix_survivors_eq_mass_sub_error (M L z : ℕ) :
  ((prefixSurvivors M L z).card : ℝ) = slidingContinuousMass M L z - slidingBoundaryError M L z
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Unfold `slidingBoundaryError` and apply ring normalization.

**Method / project relationship:** Exact definitional CRT/discrete reconciliation for all parameters.

**Source:** S03 — LPFCrtPrefixBound.lean, source declaration `prefix_survivors_eq_mass_sub_error`

#### PR-063-019 — LPFCrtPrefixBound.lean: goldbach_verified_of_crt_sliding_certificate

**Classification:** Universal exact conditional theorem

**Statement:** `goldbach_verified_of_crt_sliding_certificate` — exact source declaration:

```lean
theorem goldbach_verified_of_crt_sliding_certificate (M L z : ℕ) (hM : 3 ≤ M) (hL : L ≤ M)
  (h_cert : (slidingTailCapacity M L z : ℝ) < slidingContinuousMass M L z - slidingBoundaryError M L z) :
  0 < (goldbachSet M).card
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Replace `continuousMass-boundaryError` with physical prefix cardinality; cast real inequality to naturals and apply the sliding direct certificate.

**Method / project relationship:** Real-valued conditional bridge preserving the same prefix and tail.

**Source:** S03 — LPFCrtPrefixBound.lean, source declaration `goldbach_verified_of_crt_sliding_certificate`

#### PR-063-020 — LPFSlidingPrefixBound.lean: primeSurvivalFraction

**Classification:** Exact mathematical definition

**Statement:** `primeSurvivalFraction` — `1 - localRayCount M p / p` over `ℝ`.. Literal source declaration:

```lean
noncomputable def primeSurvivalFraction (M p : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S04; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Equivalent single-prime fractional reference in the sliding-prefix module.

**Source:** S04 — LPFSlidingPrefixBound.lean, source declaration `primeSurvivalFraction`

#### PR-063-021 — LPFSlidingPrefixBound.lean: continuousWindowMass

**Classification:** Exact mathematical definition

**Statement:** `continuousWindowMass` — `L` times the product of `primeSurvivalFraction` through `z`.. Literal source declaration:

```lean
noncomputable def continuousWindowMass (M L z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S04; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Raw span-scaled continuous reference.

**Source:** S04 — LPFSlidingPrefixBound.lean, source declaration `continuousWindowMass`

#### PR-063-022 — LPFSlidingPrefixBound.lean: prefixBoundaryDefect

**Classification:** Exact mathematical definition

**Statement:** `prefixBoundaryDefect` — `continuousWindowMass - prefixSurvivors.card`.. Literal source declaration:

```lean
noncomputable def prefixBoundaryDefect (M L z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S04; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Exact observed signed physical prefix discrepancy.

**Source:** S04 — LPFSlidingPrefixBound.lean, source declaration `prefixBoundaryDefect`

#### PR-063-023 — LPFSlidingPrefixBound.lean: allowablePrefixDefect

**Classification:** Exact mathematical definition

**Statement:** `allowablePrefixDefect` — `continuousWindowMass - slidingTailCapacity`.. Literal source declaration:

```lean
noncomputable def allowablePrefixDefect (M L z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S04; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Defect threshold that converts a strict inequality to a positive survivor reserve.

**Source:** S04 — LPFSlidingPrefixBound.lean, source declaration `allowablePrefixDefect`

#### PR-063-024 — LPFSlidingPrefixBound.lean: goldbach_verified_of_prefix_defect_bound

**Classification:** Universal exact conditional theorem

**Statement:** `goldbach_verified_of_prefix_defect_bound` — exact source declaration:

```lean
theorem goldbach_verified_of_prefix_defect_bound (M L z : ℕ) (hM : 3 ≤ M) (hL : L ≤ M)
  (h_bound : prefixBoundaryDefect M L z < allowablePrefixDefect M L z) :
  0 < (goldbachSet M).card
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Expand `prefixBoundaryDefect` and `allowablePrefixDefect`; cancel the common continuous mass, cast the inequality and invoke sliding direct certificate.

**Method / project relationship:** Conditional discrepancy-bound Goldbach extraction.

**Source:** S04 — LPFSlidingPrefixBound.lean, source declaration `goldbach_verified_of_prefix_defect_bound`

#### PR-063-025 — LPFGeometricPrefixBound(3).lean: ZRayCapacity

**Classification:** Exact mathematical definition

**Statement:** `ZRayCapacity` — `M/p + ((2M)/p - M/p)` in `ℕ`.. Literal source declaration:

```lean
noncomputable def ZRayCapacity (M p : ℕ) : ℕ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S05; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Full-carrier endpoint-multiple capacity, simplifying to `⌊2M/p⌋`.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `ZRayCapacity`

#### PR-063-026 — LPFGeometricPrefixBound(3).lean: ZRayCapacity_eq

**Classification:** Universal exact arithmetic identity

**Statement:** `ZRayCapacity_eq` — exact source declaration:

```lean
lemma ZRayCapacity_eq (M p : ℕ) : ZRayCapacity M p = (2 * M) / p
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** By monotonicity `M/p≤2M/p`, natural-number addition-subtraction cancels.

**Method / project relationship:** Identifies full-carrier native quotient capacity exactly.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `ZRayCapacity_eq`

#### PR-063-027 — LPFGeometricPrefixBound(3).lean: physicalRawHitsOdd_le_ZRayCapacity

**Classification:** Universal exact arithmetic identity

**Statement:** `physicalRawHitsOdd_le_ZRayCapacity` — exact source declaration:

```lean
lemma physicalRawHitsOdd_le_ZRayCapacity (M p : ℕ) (hM : 3 ≤ M) :
  physicalRawHitsOdd M p ≤ ZRayCapacity M p
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Select the lower endpoint when divisible and otherwise the upper endpoint; distinct physical rays give distinct selected positive multiples, bounded by `2M`.

**Method / project relationship:** Injective raw strike-to-endpoint-multiple capacity for every `M≥3`.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `physicalRawHitsOdd_le_ZRayCapacity`

#### PR-063-028 — LPFGeometricPrefixBound(3).lean: physicalNewHitsOdd_le_ZRayCapacity

**Classification:** Universal exact arithmetic identity

**Statement:** `physicalNewHitsOdd_le_ZRayCapacity` — exact source declaration:

```lean
lemma physicalNewHitsOdd_le_ZRayCapacity (M p : ℕ) (hM : 3 ≤ M) :
  physicalNewHitsOdd M p ≤ ZRayCapacity M p
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** New hits are contained in raw hits; compose with the injective full-carrier capacity.

**Method / project relationship:** Provides first-hit owner capacity to the signed stage telescope.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `physicalNewHitsOdd_le_ZRayCapacity`

#### PR-063-029 — LPFGeometricPrefixBound(3).lean: stageGeometricBound

**Classification:** Exact mathematical definition

**Statement:** `stageGeometricBound` — `p·ZRayCapacity(M,p) - ν_p(M)·S_before` over real numbers.. Literal source declaration:

```lean
noncomputable def stageGeometricBound (M p S_before : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S05; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Per-prime signed prefix capacity retaining the local favorable term.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `stageGeometricBound`

#### PR-063-030 — LPFGeometricPrefixBound(3).lean: stageDiscrepancy_le_stageGeometricBound

**Classification:** Universal exact arithmetic identity

**Statement:** `stageDiscrepancy_le_stageGeometricBound` — exact source declaration:

```lean
lemma stageDiscrepancy_le_stageGeometricBound (M p : ℕ) (hM : 3 ≤ M) :
  (stageDiscrepancy M p (physicalSBeforeOdd M p) (physicalNewHitsOdd M p) : ℝ) ≤
  stageGeometricBound M p (physicalSBeforeOdd M p)
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** From `newHits≤Z`, multiply by nonnegative p and preserve the exact `−ν_p S_before` contribution.

**Method / project relationship:** Native signed discrepancy envelope for prefix stages.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `stageDiscrepancy_le_stageGeometricBound`

#### PR-063-031 — LPFGeometricPrefixBound(3).lean: geometricPrefixBudget

**Classification:** Exact mathematical definition

**Statement:** `geometricPrefixBudget` — Weighted sum of `stageGeometricBound` over odd generators `p≤z`.. Literal source declaration:

```lean
noncomputable def geometricPrefixBudget (M z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S05; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Source-derived prefix discrepancy upper bound using accepted stage weights.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `geometricPrefixBudget`

#### PR-063-032 — LPFGeometricPrefixBound(3).lean: physical_prefix_discrepancy_le_budget

**Classification:** Universal exact arithmetic identity

**Statement:** `physical_prefix_discrepancy_le_budget` — exact source declaration:

```lean
theorem physical_prefix_discrepancy_le_budget (M z : ℕ) (hM : 3 ≤ M) :
  physicalPrefixDiscrepancy M z ≤ geometricPrefixBudget M z
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Multiply each stage inequality by the nonnegative accepted stage weight and sum over `p≤z`.

**Method / project relationship:** A source-derived universal physical prefix budget with explicit carrier and weights.

**Source:** S05 — LPFGeometricPrefixBound(3).lean, source declaration `physical_prefix_discrepancy_le_budget`

#### PR-063-033 — LPFGeometricTailBound(3).lean: stageGeometricTailBound

**Classification:** Exact mathematical definition

**Statement:** `stageGeometricTailBound` — `p·ZRayCapacity(M,p)` over real numbers.. Literal source declaration:

```lean
noncomputable def stageGeometricTailBound (M p : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S06; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Per-prime tail envelope with a positive-only raw-incidence allowance.

**Source:** S06 — LPFGeometricTailBound(3).lean, source declaration `stageGeometricTailBound`

#### PR-063-034 — LPFGeometricTailBound(3).lean: stageDiscrepancy_le_stageGeometricTailBound

**Classification:** Universal exact arithmetic identity

**Statement:** `stageDiscrepancy_le_stageGeometricTailBound` — exact source declaration:

```lean
lemma stageDiscrepancy_le_stageGeometricTailBound (M p : ℕ) (hM : 3 ≤ M) :
  (stageDiscrepancy M p (physicalSBeforeOdd M p) (physicalNewHitsOdd M p) : ℝ) ≤
  stageGeometricTailBound M p
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Bound `pN_p−ν_pS_before` by `pN_p` and then by `pZRayCapacity`; all multiplicities and survivor counts are nonnegative.

**Method / project relationship:** Native signed discrepancy envelope for tail stages.

**Source:** S06 — LPFGeometricTailBound(3).lean, source declaration `stageDiscrepancy_le_stageGeometricTailBound`

#### PR-063-035 — LPFGeometricTailBound(3).lean: geometricTailBudget

**Classification:** Exact mathematical definition

**Statement:** `geometricTailBudget` — Weighted sum of `stageGeometricTailBound` over odd generators `p>z`.. Literal source declaration:

```lean
noncomputable def geometricTailBudget (M z : ℕ) : ℝ
```

**Hypotheses / scope:** Definition over all Lean natural-number/finite-set parameters shown; arithmetic is interpreted with the source imports and default `Nat` truncation rules.

**Arithmetic derivation / reported evidence:** Exact body in source S06; definition evaluated by natural-number quotient, finite-set membership, or finite product/sum as recorded.

**Method / project relationship:** Source-derived tail discrepancy envelope with the same stage weights.

**Source:** S06 — LPFGeometricTailBound(3).lean, source declaration `geometricTailBudget`

#### PR-063-036 — LPFGeometricTailBound(3).lean: physical_tail_discrepancy_le_budget

**Classification:** Universal exact arithmetic identity

**Statement:** `physical_tail_discrepancy_le_budget` — exact source declaration:

```lean
theorem physical_tail_discrepancy_le_budget (M z : ℕ) (hM : 3 ≤ M) :
  physicalTailDiscrepancy M z ≤ geometricTailBudget M z
```

**Hypotheses / scope:** Universally quantified over the displayed Lean parameters and precisely the hypotheses in the signature; mathematical quantification extends to arbitrary admissible naturals and finite carriers.

**Arithmetic derivation / reported evidence:** Multiply the per-prime inequality by its nonnegative stage weight and sum over `p>z`.

**Method / project relationship:** A source-derived universal physical tail budget sharing the prefix stage weights.

**Source:** S06 — LPFGeometricTailBound(3).lean, source declaration `physical_tail_discrepancy_le_budget`

#### PR-063-037 — Physical endpoint mirror

**Classification:** Universal exact arithmetic identity

**Statement:** For `M≥3` and `0≤R≤M−3`, put `L=M−R`, `U=M+R`; then `L+U=2M` and `L·U+R²=M²`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Expand both expressions in integer arithmetic; all endpoints are natural under clipping.

**Method / project relationship:** Physical 5UP Wave/Shear coordinates underlying each staged candidate.

**Source:** S09 — mathematical development

#### PR-063-038 — Physical parity-valid index

**Classification:** Universal exact arithmetic identity

**Statement:** `R` indexes odd candidate endpoints precisely when `R mod 2 ≠ M mod 2`. For `M≥3`, the full physical carrier has `⌊(M−1)/2⌋` positions.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** The odd lower values are `3,5,…,M`; each corresponds to the unique offset `R=M−L`.

**Method / project relationship:** Normalizes physical `A₀` independently of a raw interval span.

**Source:** S09 — mathematical development

#### PR-063-039 — Raw paired residue multiplicity

**Classification:** Universal exact arithmetic identity

**Statement:** For any odd prime `p`, the pair conditions `p|L` and `p|2M−L` describe two residue classes modulo `p`, coinciding precisely when `p|2M`; thus `ν_p(2M)=1` when `p|2M` and `2` otherwise.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Subtract the two congruences; coincidence requires `2M≡0 mod p`.

**Method / project relationship:** Paired CRT wave-mask density and signed local discrepancy.

**Source:** S09 — mathematical development

#### PR-063-040 — Raw versus proper endpoint obstruction

**Classification:** Universal exact arithmetic identity

**Statement:** For an odd prime `p` and odd endpoint `n≥3`, a proper strike has `p|n` and `p<n`; raw divisibility comprises this strike and the endpoint-equality case `n=p`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** A positive prime divisor of a prime endpoint equals the endpoint itself.

**Method / project relationship:** Retains prime endpoints at every sieve stage and governs physical endpoint rescue.

**Source:** S09 — mathematical development

#### PR-063-041 — Distinct LPF first owner

**Classification:** Universal exact arithmetic identity

**Statement:** For every composite `n≥4`, the smallest prime divisor `lpf(n)` is unique, and `n=lpf(n)·Y` with `Y≥lpf(n)` and `lpf(Y)≥lpf(n)`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Every prime factor of `Y` divides `n`; a smaller factor would contradict minimality of `lpf(n)`.

**Method / project relationship:** Maps stage-new composite endpoints to disjoint first-owner cofactor sectors.

**Source:** S09 — mathematical development

#### PR-063-042 — Cube cut yields semiprime cofactor

**Classification:** Universal exact arithmetic identity

**Statement:** If `p³>E` and `n≤E` is composite with least prime factor `p`, then `n=pY` has `Y` prime (including `Y=p`).

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Composite `Y` with `lpf(Y)≥p` would satisfy `Y≥p²`, hence `n≥p³>E`.

**Method / project relationship:** Cube-rough exact species decomposition and semiprime tail-owner restriction.

**Source:** S09 — mathematical development

#### PR-063-043 — Disjoint stage-new hit telescope

**Classification:** Universal exact arithmetic identity

**Statement:** For a specified ordered odd-prime stage list and proper hits, `S_final = S_z − Σ_{{p>z}}N_p` as integer cardinalities.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** The newly removed survivor sets are disjoint by first removal stage. At each stage `S_after=S_before−N_p`; telescope.

**Method / project relationship:** Exact physical owner-first loss partition.

**Source:** S09 — mathematical development

#### PR-063-044 — Direct LPF-tail finite certificate

**Classification:** Universal exact arithmetic identity

**Statement:** If the stage-new hits inject into window-conditioned LPF cofactor slots, `N_p≤Z_p^{LPF}(E,W)` and `S_final≥S_z−Σ_{{p>z}}Z_p^{LPF}(E,W)`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Termwise capacity bound and stage-new identity; strict `S_z>ΣZ_p` gives `S_final≥1`.

**Method / project relationship:** A sharper same-window certificate than the global geometric quotient interval.

**Source:** S09 — mathematical development

#### PR-063-045 — Exact signed local stage delta

**Classification:** Universal exact arithmetic identity

**Statement:** For odd prime p, with `ν=ν_p(E)`, stage survivors `S`, new hits `N`, define `Δ_p=pN−νS`; then `S_after=(1−ν/p)S−Δ_p/p`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Expand right side to `S−N`. Integer equality holds for every allowed stage.

**Method / project relationship:** Retains phase cancellation, proper-endpoint corrections and cofactor ownership.

**Source:** S09 — mathematical development

#### PR-063-046 — Exact signed defect recurrence

**Classification:** Universal exact arithmetic identity

**Statement:** Let `C_after=(1−ν/p)C_before`, `B=C−S`; then `B_after=(1−ν/p)B_before+Δ_p/p`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Subtract the exact survivor recurrence from the fractional mass update.

**Method / project relationship:** Native stage-by-stage signed CRT window discrepancy.

**Source:** S09 — mathematical development

#### PR-063-047 — Defect threshold cancellation

**Classification:** Universal exact arithmetic identity

**Statement:** With `B=C−S` and `H=C−T` in an ordered field, `B<H` if and only if `T<S`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Subtract C from each side, reverse signs and simplify.

**Method / project relationship:** Same-window conditional bridge from exact physical counts to a Goldbach survivor.

**Source:** S09 — mathematical development

#### PR-063-048 — Independent defect envelope induction

**Classification:** Universal exact arithmetic identity

**Statement:** For `f_p=(p−ν_p)/p≥0`, if `B_base≤U_base` and `Δ_p/p≤ε_p` at each later stage, defining `U_after=f_pU_before+ε_p` yields `B_after≤U_after`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Induct using multiplication by nonnegative `f_p` and adding the stage allowance.

**Method / project relationship:** Formal target for certified signed-prefix bounds using independently established stage errors.

**Source:** S09 — mathematical development

#### PR-063-049 — CRT full-period plus clipped remainder

**Classification:** Universal exact arithmetic identity

**Statement:** In a physical parity-valid candidate index modulo a primorial `P`, an interval of length `A₀=kP+r` has exactly `k` complete-period survivor contributions plus the actual phase-dependent `r`-candidate contribution.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Partition the candidate index into k consecutive full periods and an incomplete phase-shifted suffix.

**Method / project relationship:** Corrects raw-span-based period counting for anchored windows.

**Source:** S09 — mathematical development

#### PR-063-050 — Modulo-class translation-average identity

**Classification:** Universal exact arithmetic identity

**Statement:** For residue-class interval count `C_{m,c}(a,L)=#{0≤j<L: a+j≡c(mod m)}`, the sum over `a=0,…,m−1` of `[m C_{m,c}(a,L)−L]` equals zero.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Every one of L positions meets residue c at one of m translations, so `Σ_a C=L`.

**Method / project relationship:** Exact finite basis for signed wave placement analysis; pointwise bounds require additional hypotheses.

**Source:** S09 — mathematical development

#### PR-063-051 — Monotonic direct-tail margin

**Classification:** Universal exact arithmetic identity

**Statement:** Let `m(z)=S_z−Σ_{{p>z}}Z_p`, with new hits N_p at next stage. Then `m(p)-m(prev)=Z_p−N_p≥0` when `N_p≤Z_p`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Substitute `S_after=S_before−N_p` and delete Z_p from the remaining tail.

**Method / project relationship:** Explains terminal margin and the diagnostic value of the earliest strictly positive cutoff.

**Source:** S09 — mathematical development

#### PR-063-052 — Final cutoff exact interpretation

**Classification:** Universal exact arithmetic identity

**Statement:** With `z` including every active prime generator, `Σ_{{p>z}}Z_p=0`, and `m(z)=S_final`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Empty finite sum is zero, and prefix survivors coincide with final survivors at the completed stage.

**Method / project relationship:** Defines the endpoint of cutoff sweeps exactly.

**Source:** S10 — mathematical development

#### PR-063-053 — Window-specific owner value projection

**Classification:** Universal exact arithmetic identity

**Statement:** The eligible cofactor owner values `n=pY` must lie in either endpoint projection of the chosen physical radius window; unioning the sets handles the diagonal as a single value.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** A lower endpoint is ≤M and an upper endpoint is ≥M; equality can occur only at R=0.

**Method / project relationship:** Candidate-specific LPF bound compatible with source preservation and side-incidence accounting.

**Source:** S09 — mathematical development

#### PR-063-054 — Geometric full carrier multiple capacity

**Classification:** Universal exact arithmetic identity

**Statement:** Every raw p-divisible physical radius selects a unique positive p-multiple `n≤2M`, giving raw-hit cardinality `≤⌊2M/p⌋`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Select lower divisible endpoint when available, otherwise upper. The two endpoint branches inhabit opposite sides of M, preserving injectivity.

**Method / project relationship:** Geometric prefix/tail source-capacity theorem, independently of LPF ownership.

**Source:** S05 — mathematical development

#### PR-063-055 — Tail decrement across distinct primes

**Classification:** Universal exact arithmetic identity

**Statement:** For a list of generator primes `p₁<⋯<p_k`, the raw capacity sum `Σ_{i>j}Z_{p_i}` decreases by exactly `Z_{p_{j+1}}` when moving the cutoff from `p_j` to `p_{j+1}`.

**Hypotheses / scope:** Exact for all integer, real, or finite-set parameters explicitly described; conditional hypotheses in statement govern special cases.

**Arithmetic derivation / reported evidence:** Finite-sum partition into next stage and remaining suffix.

**Method / project relationship:** Algebraic equivalence of suffix-weight and direct-cutoff searches.

**Source:** S07 — mathematical development

#### PR-063-056 — Same-window strict LPF source-tail certificate

**Classification:** Universal exact conditional theorem

**Statement:** For a predetermined admissible window W and cutoff z, a proof of `N_p(E,W)≤Z_p^{LPF}(E,W)` for each later p and strict `S_z(E,W)>Σ_{{p>z}}Z_p^{LPF}(E,W)` implies an actual Goldbach pair inside W.

**Hypotheses / scope:** The future prime-source lower bound and tail-owner upper bound must use identical physical window and stage definitions.

**Arithmetic derivation / reported evidence:** Apply the exact disjoint first-owner telescope and nonnegative integer cardinality.

**Method / project relationship:** Track A/BC independently certified prime-source reserve and ray-loss-capacity interface.

**Source:** S09 — section-level conditional theorem

#### PR-063-057 — Physical sliding broad quotient capacity certificate

**Classification:** Universal exact conditional theorem

**Statement:** For `M≥3`, `L≤M`, and `z`, strict `slidingTailCapacity(M,L,z)<card(prefixSurvivors(M,L,z))` implies `card(goldbachSet M)>0`.

**Hypotheses / scope:** `slidingWindow L=[0,L]` is midpoint anchored; `prefixSurvivors` carries the physical parity and proper-prime predicates.

**Arithmetic derivation / reported evidence:** Use per-prime raw quotient interval bound, finite union of remaining hits and witness-carrier cardinality.

**Method / project relationship:** Track B/BC physical reserve-to-overlap bridge.

**Source:** S01 — section-level conditional theorem

#### PR-063-058 — Continuous CRT deficit certificate

**Classification:** Universal exact conditional theorem

**Statement:** For `M≥3`,`L≤M`, a strict inequality `slidingContinuousMass−slidingBoundaryError>slidingTailCapacity` yields a nonempty Goldbach set.

**Hypotheses / scope:** The source boundary-error definition is the exact observed discrepancy; an independent upper bound can replace it once proved.

**Arithmetic derivation / reported evidence:** Real-number substitution restores the exact integer prefix survivor count.

**Method / project relationship:** Track A signed-prefix numerical-bound consumer.

**Source:** S03 — section-level conditional theorem

#### PR-063-059 — Allowable boundary-defect certificate

**Classification:** Universal exact conditional theorem

**Statement:** Under the same physical prefix and stage generator definitions, `prefixBoundaryDefect<allowablePrefixDefect` gives `0<card(goldbachSet M)`.

**Hypotheses / scope:** `allowablePrefixDefect = continuousWindowMass - slidingTailCapacity`; all quantities share L,z.

**Arithmetic derivation / reported evidence:** Cancellation yields `slidingTailCapacity < prefixSurvivors.card`.

**Method / project relationship:** Source-precise theorem consumer for independently obtained defect bounds.

**Source:** S04 — section-level conditional theorem

#### PR-063-060 — Full-carrier geometric direct certificate

**Classification:** Universal exact conditional theorem

**Statement:** For `M≥3` and z, `tailZRayCapacity(M,z)<prefixSurvivorReserve(M,z)` implies `card(goldbachSet M)>0`.

**Hypotheses / scope:** The reserve is defined as final-survivor count plus tail-new hits, and the geometric cap is the sum of p-multiples.

**Arithmetic derivation / reported evidence:** Use the proved `tailNewHits≤tailZRayCapacity` and natural-number subtraction cancellation.

**Method / project relationship:** Provides an algebraic final-positive consumer; direct independent measurement targets a separate reserve construction.

**Source:** S02 — section-level conditional theorem

#### PR-063-061 — Certified weighted-prefix bound

**Classification:** Universal exact conditional theorem

**Statement:** For `M≥3`, the per-stage upper bound and nonnegative weights imply `physicalPrefixDiscrepancy(M,z)≤geometricPrefixBudget(M,z)`.

**Hypotheses / scope:** Full physical carrier with source-defined accepted `stageDiscrepancyWeight`; proper stage counts are used.

**Arithmetic derivation / reported evidence:** Multiply and sum the per-prime bounds over `p≤z`.

**Method / project relationship:** Track A weighted early-prime discrepancy control.

**Source:** S05 — section-level conditional theorem

#### PR-063-062 — Certified weighted-tail bound

**Classification:** Universal exact conditional theorem

**Statement:** For `M≥3`, `physicalTailDiscrepancy(M,z)≤geometricTailBudget(M,z)`.

**Hypotheses / scope:** Full physical carrier with nonnegative stage weights and `p>z`.

**Arithmetic derivation / reported evidence:** Multiply and sum geometric capacity upper bounds over tail primes.

**Method / project relationship:** Track A signed late-prime control.

**Source:** S06 — section-level conditional theorem

#### PR-063-063 — Goldbach extraction from independent signed allowance

**Classification:** Universal exact conditional theorem

**Statement:** If an independent envelope `B_z≤U_z` satisfies `U_z<C_z−T_z^{LPF}` in one predetermined legal window, that window contains a Goldbach pair.

**Hypotheses / scope:** A0 is actual parity-valid candidate count, CRT product and LPF tail apply to the same physical carrier and stage order.

**Arithmetic derivation / reported evidence:** Combine `B_z<C_z−T_z` with `B_z=C_z−S_z`; infer strict direct margin.

**Method / project relationship:** Natural interface between September 21 LPF path and V67 independent mask/capacity inequalities.

**Source:** S09 — section-level conditional theorem

#### PR-063-064 — 8,984-job geometric retest receipt

**Classification:** Source-reported Lean/formal validation

**Statement:** `geometric-bounds-retest.log` ends in `Build completed successfully (8984 jobs)` and reports `Built LPFGeometricPrefixBound` and `Built LPFGeometricTailBound`.

**Hypotheses / scope:** Historical host snapshot at September 21 using pinned dependencies reflected in that log; success applies to that build environment.

**Arithmetic derivation / reported evidence:** Inspect tail lines, module completion markers and preserved theorem-axiom outputs.

**Method / project relationship:** Source-specific compilation evidence for geometric upper bounds.

**Source:** S12

#### PR-063-065 — Accepted geometric prefix module build

**Classification:** Source-reported Lean/formal validation

**Statement:** The historical retest log contains `✔ [8981/8984] Built LPFGeometricPrefixBound (5.8s)`.

**Hypotheses / scope:** The host build checks the module with its imported existing LPFPhysicalDiscrepancy and GeometricBridge dependencies.

**Arithmetic derivation / reported evidence:** Source-reported compiled target; compare its source hash separately.

**Method / project relationship:** Prefix envelope Lean status and trusted source surface.

**Source:** S12

#### PR-063-066 — Accepted geometric tail module build

**Classification:** Source-reported Lean/formal validation

**Statement:** The retest log contains `✔ [8983/8984] Built LPFGeometricTailBound (5.2s)`.

**Hypotheses / scope:** Same historical build environment and imports as S12.

**Arithmetic derivation / reported evidence:** Source-reported compiled target; host axioms below use standard foundations for sampled parents.

**Method / project relationship:** Tail envelope Lean status and inherited prefix capacity.

**Source:** S12

#### PR-063-067 — Geometric retest standard axiom printouts

**Classification:** Source-reported Lean/formal validation

**Statement:** The retest reports `propext`, `choice`, `Quot.sound` for the printed `LPFExactTelescope` and `LPFPhysicalDiscrepancy` declarations.

**Hypotheses / scope:** Applies exactly to theorem prints present in the retest log.

**Arithmetic derivation / reported evidence:** Review the quoted `#print axioms` output adjacent to the theorem declaration names.

**Method / project relationship:** An auditable local accepted source record of the earlier physical telescope.

**Source:** S12

#### PR-063-068 — 9,187-job earlier build attempt

**Classification:** Source-reported Lean/formal validation

**Statement:** `lake-build.log` recorded dependency replay through 9,183 jobs and two failures at geometric prefix/tail imports, followed by `error: build failed`.

**Hypotheses / scope:** This is a distinct, earlier host attempt; the later 8,984-job retest is the recorded successful repair sequence.

**Arithmetic derivation / reported evidence:** Read the final build diagnostics and exact import-collision message.

**Method / project relationship:** Preserves theorem/source chronology for imports and project registration.

**Source:** S11

#### PR-063-069 — Exact import collision diagnostics

**Classification:** Source-reported Lean/formal validation

**Statement:** The earlier log reports `import Topology failed, environment already contains UnitProgression.candidateSpace from UnitProgression` for both geometric modules.

**Hypotheses / scope:** Historical Lean import environment and `.olean` headers recorded by S11.

**Arithmetic derivation / reported evidence:** Name overlap appears in the dependency import closure; the later build completed after environment repair.

**Method / project relationship:** Proof-dependency provenance rather than a statement about arithmetic validity.

**Source:** S11

#### PR-063-070 — Lean source theorem count

**Classification:** Source-reported Lean/formal validation

**Statement:** The six preserved source files contain exactly 17 `lemma`/`theorem` declarations with explicit Lean proof bodies, plus 19 definitions.

**Hypotheses / scope:** Count is per six source files as presently preserved, with duplicated headers/imported theorem references ignored.

**Arithmetic derivation / reported evidence:** Parse top-level `def`, `lemma`, `theorem` declarations and compare individually with this ledger.

**Method / project relationship:** Tells downstream compiler audits which declarations require direct fingerprint and axiom matching.

**Source:** S01–S06

#### PR-063-071 — Parity candidate-count replay

**Classification:** Independently verified finite arithmetic

**Statement:** For `E=4,924,920`, `M=2,462,460`, anchored `a=615,615`, raw window span 615,614: exactly 307,807 physical odd candidate radii.

**Hypotheses / scope:** Exact integer enumeration of the same inclusive half-open radius convention as Python S08.

**Arithmetic derivation / reported evidence:** The parity class of R contains precisely half the 615,614 raw positions.

**Method / project relationship:** Establishes correct `A₀` for CRT baseplate regressions.

**Source:** S08–S09

#### PR-063-072 — Prime-baseplate length decomposition

**Classification:** Independently verified finite arithmetic

**Statement:** `307807=20·15015+7507`, where `15015=3·5·7·11·13`; 20 complete candidate-index cycles and a 7507-position residual.

**Hypotheses / scope:** Same `E,a,L` as preceding record; count in physical odd-candidate index.

**Arithmetic derivation / reported evidence:** `divmod(307807,15015)` executed as exact integer division.

**Method / project relationship:** Corrects the full-period count in the parity-valid window.

**Source:** S09

#### PR-063-073 — Exact baseplate discrepancy at prime 13

**Classification:** Independently verified finite arithmetic

**Statement:** Independent Fraction arithmetic gives `S₁₃=118079`, `C₁₃=118197888/1001` and `B₁₃=809/1001`; the historical zero allowance at this baseplate is exactly 0.

**Hypotheses / scope:** Same large regression and proper-endpoint sieve for stages 3,5,7,11,13.

**Arithmetic derivation / reported evidence:** Filter actual physical odd candidate endpoints for p-proper hits; multiply prime CRT survival factors as exact rationals.

**Method / project relationship:** Exact known baseplate signed residue; motivates certified phase remainder.

**Source:** S08–S09

#### PR-063-074 — Prime-17 local discrepancy regression

**Classification:** Independently verified finite arithmetic

**Statement:** At `p=17`, independent arithmetic obtains `Δ₁₇/17=74/17` and historical ε₁₇=`12/17`; exact `B₁₇=86209/17017`, proposed `U₁₇=12/17`.

**Hypotheses / scope:** Same large regression and specified experimental envelope.

**Arithmetic derivation / reported evidence:** Evaluate stage new hits and exact weighted recurrence with Fraction; compare rational values by cross multiplication.

**Method / project relationship:** Concrete phase-sensitive stress test for any replacement analytic allowance.

**Source:** S08–S09

#### PR-063-075 — Prime-401 aggregate discrepancy regression

**Classification:** Independently verified finite arithmetic

**Statement:** At `p=401`, exact rational arithmetic gives `B₄₀₁≈374.340534028` and the tested analytic envelope `U₄₀₁≈42.912705610`.

**Hypotheses / scope:** Same large-window configuration, odd primes through 401, strict proper endpoint checks.

**Arithmetic derivation / reported evidence:** Recompute every stage with integer delta and exact rational cumulative mass and allowance.

**Method / project relationship:** Quantified historical hypothesis test for signed CRT prefix error.

**Source:** S08–S09

#### PR-063-076 — Physical-window LPF ownership injection sweep

**Classification:** Independently verified finite arithmetic

**Statement:** 5,661 prime-stage checks across 1,196 admissible anchored windows verified `N_p≤Z_p^LPF(W)` and every newly blocked radius has an LPF-p endpoint.

**Hypotheses / scope:** 202 even target values in `6≤E≤10,000`, using dense 6..400 plus 500,1000,2000,10000; at most six anchored window spans per E.

**Arithmetic derivation / reported evidence:** Build independent least-prime-factor sieve; enumerate actual endpoints, owner-value union and fresh stage hits.

**Method / project relationship:** Finite independent validation of the proposed sharper same-window tail injection.

**Source:** S09

#### PR-063-077 — Geometric quotient upper-bound sweep

**Classification:** Independently verified finite arithmetic

**Statement:** 5,661 prime-stage checks confirmed `N_p ≤ card(lower quotient interval)+card(upper quotient interval)`.

**Hypotheses / scope:** Exactly the same 1,196 windows and prime stages; integral quotient endpoints inclusive.

**Arithmetic derivation / reported evidence:** Compute `⌊M/p⌋−⌊(M−L)/p⌋+1` and `⌊(M+L)/p⌋−⌊M/p⌋+1`.

**Method / project relationship:** Direct arithmetic witness of the source Lean geometric capacity.

**Source:** S01

#### PR-063-078 — Exact tail telescope and positive margin sweep

**Classification:** Independently verified finite arithmetic

**Statement:** 5,661 stage/cutoff combinations confirmed `S_final=S_z−Σ_{p>z}N_p` and `max(0,S_z−Σ Z_p^LPF)≤S_final`.

**Hypotheses / scope:** Same windows and full prime-stage list through `⌊√E⌋`.

**Arithmetic derivation / reported evidence:** Integer first-removal-stage accounting and cofactor-value slot injection.

**Method / project relationship:** Finite confirmation of the physical direct certificate formula.

**Source:** S09

#### PR-063-079 — Sample small-target certificate counts

**Classification:** Independently verified finite arithmetic

**Statement:** Full midpoint windows: `E=68` gives two Goldbach pairs and first passing LPF-tail cutoff 3 (margin 1); `E=208` gives seven, cutoff 7 (margin 3); `E=10000` gives 127, cutoff 47 (margin 14).

**Hypotheses / scope:** Enumeration of lower odd x from 3 through E/2 and the window-specific LPF union capacity.

**Arithmetic derivation / reported evidence:** Independent prime sieve; full table and first passing cutoff saved in replay JSON.

**Method / project relationship:** Concrete pointwise certificate instances only at tested targets.

**Source:** S07–S09

#### PR-063-080 — Reported target-4,924,920 cutoff sweep

**Classification:** Source-reported bounded arithmetic

**Statement:** Hideo discussion includes reported full physical survivor count 62,537 and weighted hybrid cutoff examples z=100,500,1000,2000,3137.

**Hypotheses / scope:** Historical run transcript quoted inside `HideoDiscussion.txt`; values include printed rounded real numbers.

**Arithmetic derivation / reported evidence:** For z=3137 the historical tail is empty and margin equals 62,537 by exact terminal identity.

**Method / project relationship:** Preserves original cutoff-selection trajectory and links to source-independent search question.

**Source:** S10

#### PR-063-081 — Reported p=17 and p=401 early analytic-envelope tests

**Classification:** Source-reported bounded arithmetic

**Statement:** The canonical update records historical baseplate `B₁₃=809/1001`, stage `Δ₁₇/17≈4.35294`, and `B₄₀₁≈374.34`, with the earlier proposed allowances smaller.

**Hypotheses / scope:** Historical specified E/window/stage; independently recalculated in Batch063 V records.

**Arithmetic derivation / reported evidence:** Source-prescribed regression targets and exact arithmetic replay.

**Method / project relationship:** Retains informative stress data for refined analytic prefix estimates.

**Source:** S09

#### PR-063-082 — Historical source code maximal target range

**Classification:** Source-reported bounded arithmetic

**Statement:** The direct Python source lists even targets 68,208,10000,…,10000000, and builds one LPF array through 10 million.

**Hypotheses / scope:** As written in `__main__` of source; source code lists a requested experiment rather than executable current host receipt.

**Arithmetic derivation / reported evidence:** Read program input list and LPF sieve scope; independent Batch063 replay covers a smaller explicit range.

**Method / project relationship:** Parameterizes future reruns and resource budgeting.

**Source:** S07

#### PR-063-083 — Source SHA-256 custody — Lean files

**Classification:** Source-provenance and implementation finding

**Statement:** All six Lean source SHA-256 digests are recomputed directly from preserved downloaded bytes; `LPFSlidingTailBound`, `LPFCrtPrefixBound`, `LPFSlidingPrefixBound` match the LedgerLog2 metadata digest list.

**Hypotheses / scope:** Byte hashing of the exact six files in S01–S06; hashes listed in Appendix A.

**Arithmetic derivation / reported evidence:** SHA-256 via hashlib from local source files.

**Method / project relationship:** Source integrity independent of theorem acceptance.

**Source:** S01–S06

#### PR-063-084 — Source SHA-256 custody — Python scripts

**Classification:** Source-provenance and implementation finding

**Statement:** `5UP_Direct_Certificate_Search.py` SHA-256 matches `23952a375f15d31a68abb6e08d461a810a17850e50aba3c60f74e878642d2ff7`; envelope script matches `c8cffa81e6eae6209c2b27558e4c7dd5064f8638ef34b78644a65f3e1a33f446`.

**Hypotheses / scope:** Exact uploaded script bytes and LedgerLog2 root archival index SHA references.

**Arithmetic derivation / reported evidence:** Independent hashlib digest comparison.

**Method / project relationship:** Reproducible computational provenance.

**Source:** S07–S08

#### PR-063-085 — Source definition of midpoint anchored prefix

**Classification:** Source-provenance and implementation finding

**Statement:** `slidingWindow L = Finset.Icc 0 L`; it is a prefix in the radius coordinate.

**Hypotheses / scope:** All Lean source theorems from the sliding-chain modules use this same `slidingWindow`.

**Arithmetic derivation / reported evidence:** Inspect top-level def and all inherited membership proofs.

**Method / project relationship:** Determines available legal-window placement; translated-anchor research is separately parameterized.

**Source:** S01

#### PR-063-086 — Full carrier prefix reserve definition

**Classification:** Source-provenance and implementation finding

**Statement:** `prefixSurvivorReserve M z = (finalOddSurvivors M).card + tailNewHits M z`.

**Hypotheses / scope:** Source exact definition S02.

**Arithmetic derivation / reported evidence:** The name denotes an algebraic reserve incorporating the final witness population.

**Method / project relationship:** Use a separately constructed prefix count for independent Goldbach margin estimates.

**Source:** S02

#### PR-063-087 — Continuous mass normalization

**Classification:** Source-provenance and implementation finding

**Statement:** `slidingContinuousMass` and `continuousWindowMass` start with raw `L`, whereas canonical physical CRT mass uses the actual parity-valid window cardinality `A₀`.

**Hypotheses / scope:** S03/S04 source definitions versus S09 parity coordinate contract.

**Arithmetic derivation / reported evidence:** Direct comparison of source bodies and canonical mathematical definitions.

**Method / project relationship:** Flags the parameter-reconciliation requirement in the source-to-physical prefix comparison.

**Source:** S03–S04; S09

#### PR-063-088 — LPF-restricted versus broad quotient capacity

**Classification:** Source-provenance and implementation finding

**Statement:** `slidingZRayCapacity` counts two complete quotient intervals. S09 defines sharper endpoint-window LPF cofactor owners `Y≥p`, `lpf(Y)≥p`.

**Hypotheses / scope:** Both capacities use the same physical candidate window once source definitions are aligned; they count different populations.

**Arithmetic derivation / reported evidence:** Predicate inclusion: p-LPF owners are divisible endpoint values and satisfy the wider p-multiple quota.

**Method / project relationship:** Guides new formal LPFWindowCofactorTailBound source and exact comparison theorem.

**Source:** S01; S09

#### PR-063-089 — Finite dual-endpoint collision accounting

**Classification:** Source-provenance and implementation finding

**Statement:** A physical radius may have simultaneous lower and upper p-proper strikes; the source sliding tail uses a union of R-labelled hit sets, while the cofactor endpoint method takes an endpoint-value union.

**Hypotheses / scope:** Physical lower L≤M≤U, with diagonal handled separately.

**Arithmetic derivation / reported evidence:** Finset union-counting and first-obstruction ownership selection.

**Method / project relationship:** Links September 21 LPF and October V60A/B side-labelled incidence accounting.

**Source:** S01; S09

#### PR-063-090 — Historical source comments and theorem types

**Classification:** Source-provenance and implementation finding

**Statement:** Lean theorem types are copied literally in the 17 declaration records; source comments can express target goals or examples beyond the proved hypotheses.

**Hypotheses / scope:** Source as of September 21 preservation; host build status tied to specific log receipt.

**Arithmetic derivation / reported evidence:** Compare concrete theorem signatures before any global quantifier interpretation.

**Method / project relationship:** Mathematical documentation integrity.

**Source:** S01–S06

#### PR-063-091 — Window-conditioned LPF first-owner Lean source

**Classification:** Precisely scoped research directive

**Statement:** Formalize `LPFWindowCofactorTailBound` with actual parity-filtered W, cofactor `Y≥p`, `lpf(Y)≥p`, endpoint projection, and deterministic shared-endpoint ownership.

**Hypotheses / scope:** The theorem aims to cover every admissible E,W,z using one consistently defined carrier.

**Arithmetic derivation / reported evidence:** Prove stage-new hit injection into a finite disjoint owner-value union.

**Method / project relationship:** Shifts broad geometric tail to species-aware upper-owner capacity.

**Source:** S09

#### PR-063-092 — Candidate cardinality and raw length normalization

**Classification:** Precisely scoped research directive

**Statement:** Provide an exact lemma connecting raw radius width `L`, actual candidate population `A₀`, and prime endpoints in every parity configuration.

**Hypotheses / scope:** Predetermined clipped physical window with specified inclusive endpoint convention.

**Arithmetic derivation / reported evidence:** Explicit parity count `#(W∩physicalParity)` and phase residual corrections.

**Method / project relationship:** Needed for signed CRT phase mass and source floor.

**Source:** S09

#### PR-063-093 — Canonical baseplate phase residual

**Classification:** Precisely scoped research directive

**Statement:** Prove the complete-period/remainder decomposition for parity-valid candidate indices, preserving starting phase and proper endpoint equality exceptions.

**Hypotheses / scope:** Fixed baseplate primes and valid physical anchor; positive divisor stage set.

**Arithmetic derivation / reported evidence:** Separate complete `P`-cycles from the actual clipped remainder using finite-set disjoint union.

**Method / project relationship:** Improves V67 native Wave/Ray counts in placement-sensitive windows.

**Source:** S09

#### PR-063-094 — Independent stagewise signed error estimate

**Classification:** Precisely scoped research directive

**Statement:** Build an independent `U_z` with `B_base≤U_base` and appropriate signed stage allowance bounds; retain exact overlap cancellation.

**Hypotheses / scope:** For every admissible E and prescribed legal window, p-stage hypotheses must be established uniformly.

**Arithmetic derivation / reported evidence:** Induction on the exact `B_after=f_pB_before+Δ_p/p` recurrence.

**Method / project relationship:** Direct connection to Track A signed-prefix and I66/V67 strict capacity closure.

**Source:** S09

#### PR-063-095 — Predetermined placement family and strict margin

**Classification:** Precisely scoped research directive

**Statement:** Give a computable admissible family of windows and a uniform cutoff selection for which `U_z<C_z−T_z^LPF`; separately verify a finite initial range.

**Hypotheses / scope:** Chosen placements independent of unknown final witnesses.

**Arithmetic derivation / reported evidence:** Combine independent prefix floor and owner-tail cap with the source exact certificate.

**Method / project relationship:** Quantitative Goldbach closure objective across physical windows.

**Source:** S09

#### PR-063-096 — Historical regression fixture

**Classification:** Precisely scoped research directive

**Statement:** Retain the exact p=17 and p=401 counterexamples, plus odd/even midpoint, endpoint-equality, and diagonal tests, as acceptance controls for the analytic envelope.

**Hypotheses / scope:** Use exact rational arithmetic with fully specified E,W,z and generator order.

**Arithmetic derivation / reported evidence:** Automate small end-to-end source/owner recounts and hash-pinned regression receipts.

**Method / project relationship:** Strengthens development and mathematical provenance.

**Source:** S08–S09

## Independent numerical regression — source-consistent parameterization

Use `E=4,924,920`, `M=2,462,460`, physical radius start `a=615,615`, raw span `L=615,614`. The precise parity-valid count is `A₀=307,807`, decomposed as `20·15,015+7,507` in odd-candidate index. The prime-stage experiments use proper divisibility and rational reference mass `C_z=A₀∏_{3≤p≤z}(1−ν_p/p)`.

| Stage prime | Physical prefix survivors `S_z` | Exact signed defect `B_z` | Historical trial allowance `U_z` |
|---:|---:|---:|---:|
| 3 | 205,204 | 2/3 | 0 |
| 5 | 164,163 | 11/15 | 0 |
| 7 | 140,711 | 27/35 | 0 |
| 11 | 127,919 | 61/77 | 0 |
| 13 | 118,079 | 809/1001 | 0 |
| 17 | 104,183 | 86209/17017 | 12/17 |
| 401 | 27,510 | 374.340534028 | 42.912705610 |

**Independent control horizon:** 202 even target values; 1,196 anchored physical-window cases; 5,661 per-stage LPF ownership checks; 5,661 native geometric checks; 5,661 cumulative exact-tail validations.

**Reproducibility files:** `_batch063_replay.py` and `_batch063_replay_results.json` are independent code/results generated with this batch; the execution uses Python integer sieving and `fractions.Fraction` without importing either original September 21 script.

## Lean source custody SHA-256

| File | Recomputed SHA-256 |
|---|---|
| `LPFSlidingTailBound.lean` | `ce177931396ae4ef9b19c79e78c646156bf01f23b7202a2df33aec57c0ec7aef` |
| `LPFDirectCertificate.lean` | `5376a1e7429981fdb50834c322fdbc62ad60699285cadfb82ea4a51eca765b79` |
| `LPFCrtPrefixBound.lean` | `6171b24f6b94c5209fcf050d67bf5942636ec05a46d857150014c62a6390b2ba` |
| `LPFSlidingPrefixBound.lean` | `357b58eb3cc5e565ca9c621c306aee8bbf60142de6fae5ce42d39d0b27d52a13` |
| `LPFGeometricPrefixBound(3).lean` | `60ab525b7e9eee619c6381cf021d93892d1184cf14fce8601214a0619eb52e33` |
| `LPFGeometricTailBound(3).lean` | `32a9ea895f8607a9a7b98d8b77ae9e2ffeec4ec7de4cba618c5478d2e939dd36` |
| `5UP_Direct_Certificate_Search.py` | `23952a375f15d31a68abb6e08d461a810a17850e50aba3c60f74e878642d2ff7` |
| `5UP_Analytic_Prefix_Envelope_REJECTED_2026-09-21.py` | `c8cffa81e6eae6209c2b27558e4c7dd5064f8638ef34b78644a65f3e1a33f446` |

## Track relationships and next proof dependencies

**Track A:** The signed recurrence and baseplate remainder supply an exact source for a separately bounded prefix discrepancy. The same-window LPF tail is a first-owner capacity for the actual physical candidate carrier.

**Track B/C/BC:** Physical Ray/Shear quotient intervals and proper first-owner labels transport to owner-capacity unions and the later V65–V67 source-masked upper-owner q-cells. Endpoint-equality, dual-side collision, and parity guards are explicit.

**Track F:** Cube-cutoff semiprime factor depth, GPF/LPF fibers and signed carried/entrant decomposition provide optional exact species refinements. The September 21 source supplies a compatible predecessor, with distinct carrier conventions preserved.

**Exact quantitative closure dependency:** Formally establish a source-derived bound `B_z(E,W)≤U_z(E,W)` and same-window strict `U_z(E,W)<C_z(E,W)−T_z^LPF(E,W)` for every midpoint beyond a finite audited base and predetermined legal window selection. The conditional Lean certificates then provide positive witness cardinality.

**Next manifest assignment:** LedgerLog2 historical audits and foundational PDF sources can be grouped as Batch064+ after this September 21 LPF intake. This batch covers S01–S12 only.

**Preservation:** Research source files and previous verified-arithmetic batches are read-only. The new Markdown ledger is a separate appended ProjectReview artifact.
