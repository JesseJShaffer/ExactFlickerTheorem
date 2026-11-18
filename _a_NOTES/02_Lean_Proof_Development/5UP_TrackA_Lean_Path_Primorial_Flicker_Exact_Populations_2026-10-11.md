# 5UP / FiberSpace — Track A Lean Path: Primorial Populations, Flicker, and Exact Goldbach Placement

**Date:** 2026-10-11 (America/Phoenix)  
**Document type:** Implementation *path and proof-obligation register*; not executable source  
**Working kernel:** `FiberSpace-Oct10_CMB_ES_EX_A_BC_v3`  
**Latest accepted Track A stage:** `tracka_primorial_flicker_v0_6_0_20261011T081526369384Z` (staged; 19/19 theorems compile/axiom-audit PASS; not installed or merged)  
**Parent stage:** Track A MUR Product Witness v0.5.1 (staged; 14/14 compile/axiom-audit PASS)  
**Scope:** Track A and its read-only native ES/PrimeEX, Wave/Shear, MUR/OMC interfaces. Do not expand Track C/BC ownership.  
**Changes authorized by this document:** None. Proposed modules, tests, installations, uploads, and kernel edits are **not executed** by this document.

## 1. Objective and rigor boundary

Prove **exact**, *target-specific*, geometrically clipped population identities for the Unit Procession, with primorial `W_n = P_n#` as the reference frame. Use the certified identities to seek, **without assuming it**, a strict difference between the admissible paired-source population and the properly owned obstruction population.

The existing final Track A criterion is already available in `TrackA_RestrictedFrame_v0_3_1.lean`:

```lean
FiveUP.TrackA.RestrictedFrameV031.ownerMass_add_pp_eq_prefix
FiveUP.TrackA.RestrictedFrameV031.ownerMass_lt_prefix_iff_pp_pos
FiveUP.TrackA.RestrictedFrameV031.goldbach_pos_of_frame_owner_bound
```

The central numerical obligation is therefore **not** the equality itself, but a noncircular, independently proved inequality on the **same** `t`, cutoff `z`, physical frame `J`, and first-owner conventions:

\[
\operatorname{ownerMass}(t,z,J)
 <\#\operatorname{prefixRows}(t,z,J).
\]

A second existing route is `TrackF_ES12C6_NativeDemandConstruction.lean`, using `es12c6_demand_eq_baseSafe_card`, `es12c6_goldbach_card_lower_bound`, and `es12c6_goldbach_of_native_demand` / `_credit`. To use it for a Track A **window**, first prove that the candidate and obstruction sets really correspond after restriction; a global ES result cannot simply be relabeled as a window theorem.

**Do not claim** a universal witness from a positive complete-period Wave population, a finite example, an identity alone, a fitted density, or a bound that already assumes the existence of the witness.

## 2. Fixed mathematics and vocabulary

For even target `E = 2M >= 6`, a physical MUR pair satisfies

\[
3\le L\le M,\quad L\equiv1\pmod2,\quad U=2M-L,\quad
R=M-L,\quad C=LU=M^2-R^2.
\]

The **inclusive geometric envelope** is

\[
\boxed{6M-9\le C\le M^2}.
\]

- Extremis: `L=3`, `U=2M-3`, `C=6M-9`. It is a *prime pair* only if `2M-3` is prime.
- Midpoint: `R=0`, `C=M²`. It is a *physical odd-pair position* precisely when `M` is odd, and a Goldbach witness when `M` is prime. Retain the square `M²`.
- Role A: `C=L*U` **on a physical constant-sum row**, with `Ω(C)=2`; because `L,U>1`, this is equivalent to both endpoints being prime. An arbitrary semiprime with product in the envelope is not necessarily Role A.
- Role B: a semiprime **endpoint** (e.g. `L=a*b`) entering native ES/owner obstruction and composite-species accounting. It is *not* automatically a Goldbach witness.
- Frame: `W_n=P_n#` (not factorial). Exactly `n` prime generators make up `W_n`. A factorial Wave `A=N!` is allowed only through a separately typed transport `A=ΓW`, retaining quotient/lift coordinates.
- Population types must remain separate: all arithmetic members of a GPF/exponent fiber, numbers of each species **in a finite block**, raw paired-safe residues in a **complete period**, physically **clipped** paired-safe rows, properly owned composite rows, and actual prime-pair witnesses.

### Species counts: correct meaning

Already proved in v0.6.0: for prime `p`, `fixedGPFSemiprimes p = {q*p : q prime, q<=p}` has cardinality `generatorCount p`; it is the *unrestricted finite fixed-GPF semiprime fiber*, **not** the count of members in `[jW,(j+1)W)` or in the target MUR window.

A further **candidate** exact counting identity for fixed `p=P_n`, distinct support `K`, and factor multiplicity `L>=K>=1` is

\[
F(n,K,L)=\binom{n-1}{K-1}\binom{L-1}{K-1}.
\]

This counts distinct products from the **first `n` primes with GPF exactly `P_n`**, with `ω=K` and `Ω=L`, *without a physical size cutoff*. It must be proved with canonical exponent vectors/unique factorization before use; intersecting with `C<=M²` or with a physical block needs a separate exact filter. Do not silently equate `K` with total multiplicity `L`, and do not merge prime powers, mixed repeated species, or all `K`-factor cases.

## 3. Accepted interfaces: reuse before redefining

| Existing accepted source | Relevant interface | Reuse rule |
|---|---|---|
| `TrackA_ExactPrefixOwnerLedger_v0_1_1.lean` | `prefixSet`, `remainingOwnerSet`, disjoint first ownership | Preserve the prefix/cutoff semantics and endpoint exceptions. |
| `TrackA_ExactPlacedPrefix_v0_2_1.lean` | placed rows, canonical physical coordinates | Use the same physical index universe. |
| `TrackA_RestrictedFrame_v0_3_1.lean` | `ownerMass_add_pp_eq_prefix`, `ownerMass_lt_prefix_iff_pp_pos`, `goldbach_pos_of_frame_owner_bound`, species-row partitions | Authoritative *pointwise strictness* gate. |
| `TrackA_SignedTargetAdvance_v0_4_2.lean` | `lost`, `gained`, `retained`, `card_signed_advance`, `nextTarget` | Authoritative signed turnover for `E -> E+2` on a fixed row-index frame. |
| `TrackA_MURProductWitness_v0_5_1.lean` | `physicalProduct_envelope`, `prime_midpoint_goldbach`, `ppRow_prime_product_certificate`, ES species upper-bound transfer | Do not reproving source-3/diagonal/product identities. |
| `TrackA_PrimorialPopulation_v0_6_0.lean` | `primorialPrimes`, `primorialFrame`, `generatorCount`, `fixedGPFSemiprimes_card` | Starting point for generator/species populations. |
| `TrackA_FlickerPhysicalBridge_v0_6_0.lean` | `waveLower`, `waveUpper`, `clippedWaveRows`, raw phase return, reflection, clipped signed turnover | **Raw phase** or geometric clip only; not yet a primality/owner-Flicker identity. |
| `TrackF_ES_BoundedPhysicalCounts.lean`, native ES/PrimeEX modules | `radiusFloorEnvelope`, `refinedCellBound`, native species and support/exponent-depth constructions | Consume native arithmetic; do not create parallel species labels. |
| `TrackF_ES12C6_NativeDemandConstruction.lean` | exact demand, `factorCappedCapacity` comparison and conditional Goldbach theorem | Verify exact domain/cutoff mapping before transferring to Track A frames. |

**Integration state:** v0.5.1 and v0.6.0 are staged and audited, **not installed** in the main Lean source tree. Their existing stage build infrastructure is the appropriate dependency mechanism until installation is separately approved. Do not assume modules are in the umbrella import graph.

## 4. Proposed staged development

Every stage is **additive**, with its own versioned Lean candidate, source-hash manifest, isolated host compilation, and axiom audit. Proposed source names and theorem names below are *interfaces to design*, not compiled declarations.

### Gate 0 — Baseline and type alignment (no new mathematics)

**Read only:** verify the 0.5.1/0.6.0 staged source hashes, the installed v3 dependencies and import paths, `MURHPC.PairedDomain.Target`, `OddRadius`, `ppRows`, native `NamedArithmeticSpecies`/PrimeEX exponents, and ES12C6 cutoff hypotheses.

**Deliverable:** dependency matrix and explicit mapping among `(E,M,R,L,U)`, `(W,j,r)`, row index `J`, prefix cutoff `z`, and ES parameters `(N,D,S)`.

**Gate:** no undefined reuse and no target-specific subset/equality asserted without matching set predicates. Stop if current kernel files differ from pinned sources.

### Gate A1 — Exact primorial prefix/owner populations

**Suggested stage:** `TrackA_PrimorialOwnerPopulation_v0_7_0.lean`  
**Depends on:** `TrackA_PrimorialPopulation_v0_6_0` and canonical native finite masks/ownership.

Define an exact *residue-level* first-dividing-generator partition on `Finset.range W`. Prove:

1. The generator-order first-divisor cells are pairwise disjoint, and their union plus the coprime residues is the entire complete frame.
2. For a genuine primorial frame, `#coprime = φ(W) = ∏_{p|W}(p-1)` and `Σ_i #firstDivisor_i + φ(W)=W`.
3. For each ordered generator `p_i`, the full-period first-divisor count is
   `W/p_i * ∏_{k<i}(1-1/p_k)` **interpreted as an integer counting identity** (prefer a product of integer factors, not Lean natural-number division of a rational-looking expression).
4. Translation from `[0,W)` to every full block `[jW,(j+1)W)` preserves these **raw divisibility** counts.
5. A separate theorem upgrades a divisibility strike to **proper composite ownership** when `p_i < x`; explicitly handle `x=p_i` (particularly when a small first block contains a generator).

**Do not** infer constant per-block prime/semiprime species populations. **Acceptance:** the full-period partition/cardinality and self-prime exception lemmas compile and are axiom-clean.

### Gate A2 — Exact species populations with physical size ceilings

**Suggested stage:** `TrackA_PrimorialSpeciesFibers_v0_7_1.lean`  
**Depends on:** A1, v0.6.0 generator fiber, installed ES/PrimeEX support and exponent functions.

1. Build a bijection between a fixed-GPF prime-product class `(p_n,K,L)` and a canonical finite support set together with strictly positive exponent compositions. Prove the binomial formula above, under all range guards.
2. Define actual block membership `jW <= x < (j+1)W`; prove exact filtered cardinality identities, not an unjustified closed form constant over `j`.
3. Connect **native** ES species (prime, mixed semiprime, prime square, three-factor, square-like/multi-exponent and higher species) to `ω`, `Ω`, LPF/GPF and PrimeEX exponent signatures with two-way equivalence or named partial adapters.
4. Prove the minimum-size frontiers and emptiness tests *for the exact native species and endpoint bounds*; reuse `radiusFloorEnvelope` and `refinedCellBound`.
5. Provide exact filters for `6M-9 <= x <= M²` as a coarse product test, but keep **constant sum and physical placement** as a stricter separate predicate.

**Acceptance:** no product in a species set is counted twice; cross-check that every `Ω=2` physical product really is a prime-prime row, and distinguish Role A from Role B. Numeric fixture data may test theorem statements, not replace proofs.

### Gate A3 — Exact *paired* primorial Wave populations, complete and clipped

**Suggested stage:** `TrackA_PrimorialPairedWaveCount_v0_7_2.lean`  
**Depends on:** A1, `TrackA_FlickerPhysicalBridge_v0_6_0`, accepted MUR physical frame.

For fixed even `E=2M`, define raw paired-safe residues modulo `W`, using both `L mod p` and `(E-L) mod p`. Prove:

1. For every odd generator `p`, local allowed class count is `p-1` when `p | E`, and `p-2` otherwise; the parity prime contributes the unique odd lower-endpoint class.
2. The exact complete-period product
   \[
   H_W(E)=\prod_{\substack{p\mid W\\p>2}}\bigl(p-1\ \text{if }p\mid E;\ p-2\ \text{otherwise}\bigr)
   \]
   for genuine primorial support, using the existing native Wave/Shear and finite residue mechanisms. Do not add CRT-*named* substitute arithmetic in place of native 5iBER operations.
3. For incomplete physical windows `3<=L<=M`, express the exact **clipped** count as disjoint whole-period blocks plus boundary remainders (or an equivalent finite PrefixMask/rank identity), with phase anchored to the **actual** target `E`.
4. Define and count proper paired-safe rows separately from raw zero avoidance; include `x=p` source-equality rescues and the `L=U=M` diagonal.
5. Establish a bijection between physically clipped `L`, MUR `R`, and canonical row indices, preserving the reflected upper endpoint and avoiding duplicate mirrors.

**Acceptance:** complete-period counts and physical clipped counts match independent finite enumeration. **No lemma may infer clipped nonemptiness merely from `H_W(E)>0`.**

### Gate A4 — Exact first-owner prime-population and Flicker transfer

**Suggested stage:** `TrackA_PrimorialOwnerFlicker_v0_7_3.lean`  
**Depends on:** A3, installed owner/PrefixMask APIs, `TrackA_SignedTargetAdvance_v0_4_2`, v0.3.1 first-owner ledger.

Establish a fixed physical candidate set and a *proper* smallest-prime first owner for each blocked row. Prove the actual finite partition:

\[
\#\operatorname{EligibleRows}
 =\sum_q\#\operatorname{FirstOwnerRows}_q
 +\#\operatorname{PrimePairRows}
\]

**only when the obstruction horizon is complete** (all potential proper divisors up to each endpoint's square-root bound). Where v0.3.1 already proves the statement, prove a **domain-preserving equivalence** to its existing sets rather than a duplicate theorem.

Maintain four distinct transitions:

- **Same primorial frame, next block** `j -> j+1` at fixed target: raw phase/owner/realization changes on identified full slots; if clipping changes, record entry and exit.
- **Same target, prime support grows** `W_n -> W_{n+1}`: new generator-stage exclusions; block widths and coordinates change. This is **not** adjacent Flicker.
- **Even target advances** `E -> E+2`: use v0.4.2 row-index gains/losses, recompute reflected endpoints; do not equate it with block translation.
- **Factorial-wave comparison** `A=N! = ΓW`: map *full* slot `(c,r)` to primorial block `(ΓX+c,r)`. Adjacent factorial Flicker corresponds to **lag-Γ** primorial comparisons, not generally lag-1. This is an optional proof bridge, subordinate to the primorial frame.

Canonical realized-state Flicker is `#(S_X △ S_(X+1)) = #loss + #recovery`, while signed drift is `#recovery - #loss`. `q`-periodicity of **raw strikes** cannot be promoted to `q`-periodicity of **first owners** or of prime-pair survivors. The V38 counterexample demonstrates the danger. Distinguish same-cutoff state from a moving square-root frontier and record newly activated `q²` owner layers.

**Acceptance:** signed conservation on exactly matched physical index universes; raw incidence, canonical LPF owner, actual prime survivor and pair survivor count remain distinct fields/theorems.

### Gate A5 — Native ES/PrimeEX bounded-capacity *window* bridge

**Suggested stage:** `TrackA_PrimorialESWindowCapacity_v0_7_4.lean`  
**Depends on:** A2–A4, `TrackF_ES_BoundedPhysicalCounts`, `TrackF_ES12C6_NativeDemandConstruction`, accepted v0.3.1 first-owner/species rows.

For a named, physically valid `J`, prove *exact restriction theorems* connecting the same candidate universe to native ES sources and reflected composite cells. Establish:

1. An explicit map from each actual `J` row to each ES phase/factor cell used by the proposed bound, preserving `E`, `M`, cutoff, parity, diagonal, both endpoints, and Role A/B semantics.
2. Injection/surjection/equality of source/owner sets **as appropriate**; name any overcount and prove its bound. Keep canonical first ownership disjoint and raw overlaps separately accounted.
3. A certified lower bound `L(t,z,J) <= #(prefixRows t z J)` from independently counted admissible positions, including all necessary prime-source rescues.
4. A certified upper bound `(ownerMass t z J) <= U(t,z,J)` from only eligible, physically clipped, actual owner/species cells. Connect ES strict demands/capacities only after their hypotheses (`3<=M`, `2<=N`, `N²<=2M`, `D<=N`, `2M<(N+1)^3`, etc. for the selected theorem) are explicit.
5. Separate raw upper counts from **effective covered rows**; do not add overlapping source counts as if disjoint.

The algebraic consequence `U < L -> 0 < #ppRows` is straightforward via the already proved criterion. **The hard new proof is obtaining independent `L,U` with `U<L` for each target or a certified family of covering windows.**

**Acceptance:** every bound measures the intended native set and its exact physical restriction. Failure of a set equivalence stops the stage; it is not fixed by weakening the target in silence.

### Gate A6 — Noncoverage / existence gate (research obligation, not an accepted result)

**Suggested stage:** `TrackA_PrimorialStrictSurvivor_v0_8_0.lean` **only if A5 supplies genuinely new inequalities.**

Candidate theorem *shape*, not a lemma currently proved:

```lean
-- SCHEMATIC ONLY; names/arguments depend on the certified A5 API.
-- For every admissible midpoint, find a physical frame/cutoff with
-- independently certified strict surplus:
-- ∀ (t : Target), ∃ (z : ℕ) (J : Finset ℕ),
--   FrameValid t J ∧
--   ownerMass t z J < (prefixRows t z J).card
```

The above conclusion is essentially an existence certificate and **must not be asserted without an actual uniform arithmetic proof**. A valid route could be a strict ES capacity estimate, a non-surjective owner map, an exact placement obstruction to total coverage, or a genuinely new conservation/return inequality. A complete-period residual count or a rising species population alone is insufficient.

When a valid strictly positive witness is proved, connect it using `goldbach_pos_of_frame_owner_bound` or ES12C6's existing pointwise Goldbach certificate. Do not construct a new final Goldbach theorem by assuming an equivalent strictness hypothesis.

**Acceptance:** proof for *all* required targets, formal axiom audit without `sorryAx`, plus adversarial finite counterexample testing of every intermediate proposed inequality before claiming the target.

## 5. Suggested implementation order and release gates

| Order | Proposed release | New mathematical deliverable | Required completion before next |
|---:|---|---|---|
| 0 | Audit-only | Source/type/cutoff alignment and known-proved inventory | Pins verified; no ambiguous set mapping |
| 1 | v0.7.0 | Exact complete primorial owner/residue populations and self-prime exceptions | Lean compile + axiom audit |
| 2 | v0.7.1 | Fixed-GPF `ω/Ω` species cardinalities and bounded native filters | Lean compile + axiom audit |
| 3 | v0.7.2 | Paired full-period + physically clipped/proper Wave count | Lean compile + axiom audit; explicit boundary cases |
| 4 | v0.7.3 | Canonical first-owner and adjacent Flicker transfer on matched domains | Lean compile + axiom audit; signed reconciliation |
| 5 | v0.7.4 | Domain-preserving restricted ES/PrimeEX bound interface | Independent lower/upper estimates on the same `J` |
| 6 | v0.8.0 (conditional) | Strict `ownerMass < prefixRows.card` established uniformly | Only after a noncircular strictness proof |

### Kernel/host constraints

- Work from `FiberSpace-Oct10_CMB_ES_EX_A_BC_v3` and the accepted **staged** v0.5.1/v0.6.0 source/hash manifests. Any newer snapshot must be explicitly rechecked before use.
- New modules are **staged only**. Do not merge, alter the umbrella import, change `lakefile.toml`, deploy an API endpoint, upload files, or modify Track C/BC unless approved separately.
- Use Lean 4.35.0-rc3 matching this checkpoint; compile actual targets on the user's host. No `sorry`, `sorryAx`, user axioms, `decide`/`native_decide` for proof acceptance. Allowed axiom dependencies: `propext`, `choice`, `Quot.sound`.
- Pin and log all dependency hashes; report theorem inventory, errors/warnings, axiom audit, output folder, and exact source digest. Do not claim a proposed theorem was compiled before host logs confirm it.
- Limit build CPU affinity to **six** cores; retain the host's separate **12 GB aggregate memory safeguard** (the previous runners did not enforce aggregate RSS themselves).
- Use finite arithmetic or already authorized independent spectrum outputs as **falsification and regression tests**, not as proof replacements. This path requests **no new experiment** by itself.

## 6. First practical decision

**Recommended next stage: Gate 0 then A1 / v0.7.0.** Start by pinning the latest stage and proving the exact complete-period first-owner and coprime partition. These are reusable foundations for paired clipping and Flicker, and prevent later misidentification of raw strikes with composite ownership.

**Do not start by constructing a universal strictness theorem.** The known `ownerMass_lt_prefix_iff_pp_pos` equivalence is already exact. The missing mathematical work is an independent, globally valid mechanism forcing strictness in actual clipped MUR geometry.

## 7. Research-source cross-reference (read-only)

- LedgerLog, [Primorial-Frame Semiprime Witness Spectrum, 2026-10-11](https://drive.google.com/file/d/1rWHSE-cHA01anjjnsB7-I9WjlN4YdaNm/view): primorial reference, exact Role A/B, bands, full-period vs physical clipping, target-specific spectrum; its prior kernel reference is **v2**, not this document's v3.
- LedgerLog, [Segment-to-Segment Flicker Exact Formulations, 2026-10-02](https://drive.google.com/file/d/12oSnec2mkpJekEZb2GyQcB-fQ26Tr0iE/view): exact `C_W`, higher-prime raw strike counts, raw cycle and conservation.
- LedgerLog, [Flicker Milestones 2–4, 2026-10-03](https://drive.google.com/file/d/1Tj8SNwS64_v61XR5TPk_bYKax9orPEGn/view): exact one-sided prefix population, complete-horizon LPF ownership and finite survivor counts; **not** a paired-window positivity proof.
- ForReview, [Prefix Set, Wave Segments, and Flicker Reference, 2026-10-06](https://drive.google.com/file/d/1LQQuj8c1KHqmfz91UgV5OFPcLiFCGXGj/view): reflected paired Wave product, candidate/owner/realization distinctions and MUR physical windows.
- ForReview, [Canonical Flicker Definition, 2026-10-09](https://drive.google.com/file/d/1hTzt-5FUKb7Pv3Vac_9CuJoRzMWi8m-6/view): adjacent realized-state turnover vs raw phase return and square-root frontier.
- ForReview, [Flicker Proof Implications, 2026-10-09](https://drive.google.com/file/d/1MnRxXWLt5KH2jva1j4a9Qy7ch3aeoj3r/view): factorial-to-primorial full-slot/lag-Γ bridge; exactness depends on an **identical** realization predicate.
- ForReview, [Flicker Clarifications V38](https://drive.google.com/file/d/1-wpHevPUlletFoMk22qmvknA_UvLWt0q/view): counterexample to promoting raw `q`-periodicity to LPF owner recurrence; proper owner/prime-square frontier discipline.
- ForReview, [ES-Constrained Bidirectional Semiprime Witness Plan, 2026-10-10](https://drive.google.com/file/d/1G-tHd-wim29E6iOHK-XG5Wg828Rwyz5q/view): Role A/Role B separation, bidirectional radius/product windows and native ES theorem list.
- Local inspected files: actual v0.5.1 and v0.6.0 staged Lean source, installed v0.3.1 source, installed ES bounded-count and ES12C6 source, plus the v3 `lakefile.toml` snapshot.

**Bottom line:** Primorial generators determine exact finite *structural* populations. Flicker explains their phase/ownership transfers. Physical rectangular MUR geometry and complete first-owner accounting identify the *actual* witness set. The strict inequality joining these layers is the open proof frontier.
