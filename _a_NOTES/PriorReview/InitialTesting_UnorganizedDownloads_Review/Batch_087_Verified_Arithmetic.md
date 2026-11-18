# Batch 087 — Recovered Conditional Lean Kernel, Midpoint Residual, and UPRST Parity Audit
**5UP-MUR-Space | Original sources: Unorganized Downloads | Review-only archival report | October 2026**

> **Evidence convention.** `UNIVERSAL` marks a mathematical identity justified directly by elementary arithmetic or the displayed definitions. `CONDITIONAL` preserves all premises. `FINITE-AUDIT` reports the tested domain only. `FINITE-COUNTEREXAMPLE` supplies a concrete falsifier to a stronger historical statement. `SOURCE-*` characterizes the inspected historical text or Lean source, without asserting a new receiving-host build. `V69-HANDOFF` recommends precise integration, not a proved Goldbach closure.

## Executive results
- **Source custody:** 14 original Drive file occurrences, 63 embedded ZIP file entries, 7 cross-entry exact-duplicate hash groups; all original files read-only.
- **Numbered findings:** 50 (`PR-087-001`–`PR-087-050`).
- **Independent numerical checks:** **33,391,332 passed**, zero failures across four separately coded audit passes.
- **Universal results:** canonical LPF/cofactor, exact first-owner and square-shell partitions, signed midpoint transport, exact CRT collision and finite density telescope.
- **Conditional theorem boundary:** `h_pair_bridge` in Goldbach, `h_bridge` in Twins, and `midpointZeroResidual` as an explicit custom axiom in the 2026-09-03 reference.
- **New exact counterexample:** the original UPRST weighted residual at `N=30`, `alpha=1` equals `16/45 > 0`; 18 positive cases occur from even `N=6..5000`. The relevant conditional theorem is retained.

## Audit provenance and ranges
| Audit | Implementation | Domain | Checks | Status |
|---|---|---|---:|---|
| Primary | SPF sieve, exact rational density, half-carrier and shell first owners | `M=2..5000`, shell `k=2..200` | 25,295,860 | PASS |
| Independent secondary | Trial division, signed offsets, CRT mod 3,5,7,11 | `M=2..1900`; CRT `M=2..201` | 6,496,084 | PASS |
| Literal UPRST alpha-one | Separate omega-factor sieve, exact `Fraction` masses | Even `N=6..5000` | 1,568,744 | PASS |
| Independently confirmed parity | On-demand trial factorization | 26 selected targets, all 18 positive cases | 30,644 | PASS |
| **Total** | | | **33,391,332** | **0 arithmetic failures** |

The source-claimed finite and Lean build statuses were not recompiled on the receiving FiberSpace kernel in this batch. Original ZIP, TXT, and PDF source files were not modified.

## New precise UPRST parity certificate
The source defines `lpfOwner(n)=1` when `n` is prime, otherwise `n.minFac`; `parityCharge(n)=(-1)^Omega(n)`, and, for `alpha=1`, each odd lower `a` contributes `parityCharge(a) parityCharge(N-a)/(lpfOwner(a) lpfOwner(N-a))`. This is **not** the same variable or candidate filter as the Batch 084 cube-depth residual.

For `N=30`, the complete odd half-carrier and its exact contributions are:
| Pair | Signed weighted contribution | Prime–prime? |
|---|---:|---|
| 3+27 | `1/3` | No |
| 5+25 | `-1/5` | No |
| 7+23 | `1` | Yes |
| 9+21 | `1/9` | No |
| 11+19 | `1` | Yes |
| 13+17 | `1` | Yes |
| 15+15 | `1/9` | No |

Consequently `L_w(30,1)=151/45`, `G(30)=3`, and `residualMass(30,1)=16/45 > 0`. For `N=48`, the exact residual is `2/45 > 0`. Both certificates were reproduced with a separate trial-factorization implementation. The complete finite positive-exception list is:

30, 48, 210, 274, 536, 630, 706, 718, 1024, 1684, 2606, 3056, 3334, 3866, 4076, 4174, 4184, 4222.

The conditional Lean theorem `exists_goldbach_of_parityBarrierBroken` remains a valid arithmetic implication: `0<L_w` together with `L_w-G≤0` implies `G>0`. These examples locate the invalid *universal empirical premise*, not the conditional implication.

## Lean import graph and numerical-bridge constraints
- The larger corrected ZIP contains separate alternative `UnitProgression` namespace definitions: `candidateSpace` twice, `Z_inv` twice, and `Y_inv` twice. Its existing isolated imports need consolidation before combining all modules within one receiving namespace.
- `goldbach_verified_conditional` carries an explicit pointwise `h_pair_bridge`, the exact physical lower-bound interface; tests through `M=5000` support it only on that finite interval.
- `twin_primes_verified` carries an explicit `h_bridge`. At `N_max=2`, its modeled lower expression is exactly `1/2`, but its candidate count is zero. Tighten the range to `N_max≥3` for any attempt to assert the premise uniformly, then supply an independent proof for every larger parameter.
- The midpoint-residual PDF explicitly introduces `axiom midpointZeroResidual`, although its preceding transport and zero-residual identities are elementary. Existence derived using that axiom must be kept separate from axiom-free source theorems.

## Theorem and finding register
### PR-087-001 — Canonical coordinate handoff
**Classification:** `SOURCE-CUSTODY`. **Source:** S01,S02.
The Step 1 ZIP supplies the canonical `Z_inv = Nat.minFac`, `Y_inv = n/Nat.minFac n` names. The integrated package includes these exact definitions.

### PR-087-002 — Byte-identical Step 1 components
**Classification:** `SOURCE-CUSTODY`. **Source:** S01,S02.
The two ZIPs share byte-identical `UnitProgression.lean`, `Decide.lean`, and `TwinPrime.lean`; hash equality distinguishes duplication from an additional independent result.

### PR-087-003 — Step 1 smoke test revision
**Classification:** `SOURCE-REVISION`. **Source:** S01,S02.
The `Step1CoordinateAudit.lean` files differ in wording of a documentation comment, not in its arithmetic API.

### PR-087-004 — Duplicate definitions in alternative imports
**Classification:** `SOURCE-INTEGRATION`. **Source:** S01.
`UnitProgression.lean` and `Topology.lean` both declare `candidateSpace`; `UnitProgression.lean` and `InverseProcession.lean` both declare `Z_inv` and `Y_inv` in `UnitProgression`. The current separate import chains should not be merged unchanged.

### PR-087-005 — Goldbach module is conditional
**Classification:** `SOURCE-CHECKPOINT`. **Source:** S01.
`goldbach_verified_conditional` accepts `h_pair_bridge : convergentGoldbachLimit k ≤ (goldbachSet k).card` explicitly. The module does not assert this as an independent theorem.

### PR-087-006 — Twin-prime module is conditional
**Classification:** `SOURCE-CHECKPOINT`. **Source:** S01.
`twin_primes_verified` accepts both `h_telescope` and `h_bridge`; an existence conclusion follows for `N_max ≥ 2` when both numerical premises hold.

### PR-087-007 — Finite `decide` scope
**Classification:** `SOURCE-FINITE`. **Source:** S01.
Both historical square-shell `Decide.lean` theorems quantify only `2 ≤ k < 16`, independently of any arbitrary-k assertion.

### PR-087-008 — Least-factor/canonical cofactor identity
**Classification:** `UNIVERSAL`. **Source:** S01,S02.
For `n≥2`, write `p=lpf(n)` and `z=n/p`. Then `n=pz`, `p` is prime, and `z=1 ⇔ n` is prime.

### PR-087-009 — Prime-square owner gateway
**Classification:** `UNIVERSAL`. **Source:** S01,S11.
Every composite `n` obeys `lpf(n)^2 ≤ n`; hence its lowest owner never lies past `⌊√n⌋`.

### PR-087-010 — Inverse truncation
**Classification:** `UNIVERSAL`. **Source:** S01.
If `z=n/lpf(n)≥2`, every prime factor of `z` is at least `lpf(n)`. In particular `lpf(z)≥lpf(n)`.

### PR-087-011 — Unique first-prime owner
**Classification:** `UNIVERSAL`. **Source:** S01.
Each composite `n` belongs to precisely one least-prime-factor fiber, giving disjoint ownership even when several prime-divisibility rays hit the same integer.

### PR-087-012 — Owner fiber floor
**Classification:** `UNIVERSAL`. **Source:** S01.
For a prime `p`, integers `n≤k` with `lpf(n)=p` embed into the multiples `p,2p,…,⌊k/p⌋p`, so their count is at most `⌊k/p⌋`.

### PR-087-013 — Square-shell exact LPF count
**Classification:** `UNIVERSAL`. **Source:** S01.
For `k≥2`, composites in `[k²,(k+1)²)` are counted uniquely by `p≤k` and `z≥p`, with `pz` in the shell and `lpf(z)≥p`.

### PR-087-014 — Square-shell counter independently reproduced
**Classification:** `FINITE-AUDIT`. **Source:** S01.
The primary check compares the source multiplier formula with direct LPF owner counts for all `k=2..200`; the secondary uses independent trial division for `k=2..84`. Both pass.

### PR-087-015 — Finite packing theorem reproduced
**Classification:** `FINITE-AUDIT`. **Source:** S01.
For `k=2..15`, `total_composite_rectangles(k)<2k+1`. This validates the historical `decide` range without extending its quantifier.

### PR-087-016 — Goldbach half-carrier definition
**Classification:** `UNIVERSAL`. **Source:** S01.
`goldbachSet(k)` filters `x∈[2,k]` such that both `x` and `2k−x` have cofactor one. It counts unordered witnesses once, including the diagonal.

### PR-087-017 — Twin affine candidate definition
**Classification:** `UNIVERSAL`. **Source:** S01.
`twinPrimeSet(k)` filters `x∈[2,k]` such that both `x` and `x+2` have cofactor one. It is a bounded prefix count, not an unbounded-existence predicate.

### PR-087-018 — Proper-obstruction prime equivalence
**Classification:** `UNIVERSAL`. **Source:** S01.
An integer `n>1` is prime exactly when no prime `p<n` divides it. This excludes self-divisibility of genuine prime endpoints.

### PR-087-019 — Paired-obstruction equivalence
**Classification:** `UNIVERSAL`. **Source:** S01.
For endpoint functions `L,U` with both endpoints greater than one, no proper prime obstruction on either endpoint is equivalent to both endpoints being prime.

### PR-087-020 — Goldbach obstruction bridge
**Classification:** `UNIVERSAL`. **Source:** S01.
For `R+2≤M`, `M−R∈goldbachSet(M)` exactly when the pair `(M−R,M+R)` has no proper-divisor obstruction.

### PR-087-021 — Twin obstruction bridge
**Classification:** `UNIVERSAL`. **Source:** S01.
For `n≥2`, no proper-divisor obstruction of `n` or `n+2` is equivalent to primality of both.

### PR-087-022 — Finite density telescope
**Classification:** `UNIVERSAL`. **Source:** S01.
For an ordered list of primes, the sum of first-strike weights `(1/p)∏_{q<p}(1−1/q)` is exactly `1−∏_p(1−1/p)`.

### PR-087-023 — Positive Euler survival baseline
**Classification:** `UNIVERSAL`. **Source:** S01.
For each finite generator set, `∏_p (1−1/p)>0`; hence `k(1−sumInverseDensity k)^2>0` for `k>0`.

### PR-087-024 — Goldbach density premise tested
**Classification:** `FINITE-AUDIT`. **Source:** S01.
The hypothesized numerical bound `k[∏_{p≤√(2k)}(1−1/p)]² ≤ |goldbachSet(k)|` has no exceptions in primary `k=2..5000` or independent secondary `k=2..1900` checks.

### PR-087-025 — Twin density premise fails at `k=2`
**Classification:** `FINITE-COUNTEREXAMPLE`. **Source:** S01.
At `k=2`, the source candidate set contains no twin pair (2+2 is composite), but its positive density lower expression is `2(1−1/2)²=1/2`; `h_bridge` fails for that parameter.

### PR-087-026 — Twin density premise tested above boundary
**Classification:** `FINITE-AUDIT`. **Source:** S01.
No further twin-bridge exceptions were observed in primary `k=3..5000` or secondary `k=3..1900`; all such tests remain finite.

### PR-087-027 — Deduplicated telescope handoff
**Classification:** `SOURCE-DEPENDENCY`. **Source:** S01,S02.
The Step 1 twin theorem still carries `h_telescope`, while the integrated Goldbach module proves its corresponding identity using the finite ordered-density lemma. The theorem can be reused by a shared import without assuming its paired-count bound.

### PR-087-028 — Local paired CRT roots
**Classification:** `UNIVERSAL`. **Source:** S01,S13.
For an odd prime `p`, `M±R` are both nonzero modulo `p` in `p−1` classes if `p|M`, or `p−2` classes otherwise. Two residues merge exactly in the collision case.

### PR-087-029 — Four-prime wheel CRT product
**Classification:** `FINITE-AUDIT`. **Source:** S01,S13.
Using moduli 3,5,7,11, every `M=2..201` has full-period count equal to the product of its local survivor counts over the 1,155-period; verified by independent direct congruences.

### PR-087-030 — Signed midpoint residual identity
**Classification:** `UNIVERSAL`. **Source:** S10.
When `N=2M`, upper prime `P₁=M+K` and lower prime satisfies `P₂+L=M`, the signed residual `N−(P₁+P₂)` equals `L−K` exactly.

### PR-087-031 — Neighbor-target transport
**Classification:** `UNIVERSAL`. **Source:** S10.
For every midpoint candidate, `P₁+P₂=N−E` where `E` is the signed residual. The candidate is a prime pair for the neighbor target irrespective of `E`.

### PR-087-032 — Zero residual and equality of offsets
**Classification:** `UNIVERSAL`. **Source:** S10.
Within a midpoint candidate, `E=0 ⇔ K=L ⇔ P₁+P₂=N`. This is a full arithmetic equivalence, not a new prime-pair existence theorem.

### PR-087-033 — Zero residual characterizes Goldbach existentially
**Classification:** `UNIVERSAL`. **Source:** S10.
Every even target with a Goldbach pair admits an oriented midpoint candidate with zero residual, and conversely every zero-residual prime candidate yields a Goldbach pair.

### PR-087-034 — Explicit midpoint universal existence axiom
**Classification:** `SOURCE-AXIOM`. **Source:** S10.
`MidpointResidual_Lean_Reference` declares `axiom midpointZeroResidual : MidpointZeroResidualPostulate` for all even `N≥6`. Its downstream universal pair-existence theorem uses that axiom.

### PR-087-035 — Signed residual tested independently
**Classification:** `FINITE-AUDIT`. **Source:** S10.
Trial-division audit generated oriented prime pairs around selected midpoints, checking `E=L−K`, `P₁−P₂=K+L`, and zero iff target equality.

### PR-087-036 — UPRST owner coordinate is not raw LPF for primes
**Classification:** `SOURCE-SEMANTICS`. **Source:** S07.
The original `lpfOwner` definition returns `1` for a prime and `minFac(n)` otherwise. This differs from the literal LPF coordinate for primes (which equals the prime).

### PR-087-037 — Liouville sign definition
**Classification:** `UNIVERSAL`. **Source:** S07.
`parityCharge(n)=(-1)^Ω(n)` where `Ω` counts prime factors with multiplicity; this is `−1` for primes, `+1` for semiprimes, and alternates with factor count.

### PR-087-038 — UPRST weighted population identity
**Classification:** `UNIVERSAL`. **Source:** S07.
For odd lower candidates `3≤a≤N/2`, the source defines `L_w(N,α)` as the sum of `χ(a)χ(N−a)(owner(a)owner(N−a))^{−α}` and `residualMass=L_w−G`.

### PR-087-039 — UPRST weighted-positivity implication
**Classification:** `CONDITIONAL`. **Source:** S07.
If `L_w(N,α)>0` and `residualMass(N,α)≤0`, then `G(N)>0` by `G=L_w−residualMass`; the source Lean theorem explicitly takes these as hypotheses.

### PR-087-040 — UPRST residual counterexample at `N=30`
**Classification:** `FINITE-COUNTEREXAMPLE`. **Source:** S07,S08.
Under the literal UPRST definition at `α=1`, seven physical candidate terms give `L_w=151/45`, `G=3`, and positive residual `16/45`, contradicting the historical unconditional nonpositivity claim.

### PR-087-041 — UPRST second small counterexample
**Classification:** `FINITE-COUNTEREXAMPLE`. **Source:** S07.
At `N=48`, `α=1`, the exact weighted residual is `2/45>0`; this is a second independent finite falsifier for a universal sign condition.

### PR-087-042 — Full early weighted-residual scan
**Classification:** `FINITE-AUDIT`. **Source:** S07,S08.
An exact-rational audit of even `N=6..5000` finds 18 positive residuals, 2,480 nonpositive cases, and zero arithmetic inconsistencies. Every positive case was rechecked by a separate trial-factorization implementation.

### PR-087-043 — Cube-depth and unsieved signed residual differ
**Classification:** `SOURCE-DISTINCTION`. **Source:** S07.
The UPRST sum ranges over every odd lower candidate; the Batch 084 cube-depth residual ranges only over rough survivors. Their signs need not match: for `N=50`, the full UPRST residual is `−14/25`.

### PR-087-044 — Archived UPRST analytic target
**Classification:** `SOURCE-RESEARCH`. **Source:** S08.
The state vector proposes a universal `α>0` signed residual bound and reports empirical negativity. The new `N=30` and `N=48` certificates show the stated fixed-`α=1` nonpositivity cannot be used universally.

### PR-087-045 — Helfgott’s analytic-to-geometric analogy
**Classification:** `RESEARCH-PROPOSAL`. **Source:** S09.
The PDF maps major/minor arcs and smoothing ideas onto LPF shelves and prime-boundary geometry. This is a research analogy; it contains no derivation of a pointwise binary-Goldbach error bound.

### PR-087-046 — 5UP coordinate rays and prime-square canopy
**Classification:** `UNIVERSAL`. **Source:** S11.
The geometric postulate’s identities `x=lpf(x)·cofactor(x)` and composite LPF square ceiling are elementary. The geometric drawing conventions alone do not supply a two-prime intersection bound.

### PR-087-047 — Archive content and version reconciliation
**Classification:** `SOURCE-CUSTODY`. **Source:** S03,S04,S05,S06.
The legacy ZIPs contain prior sieve attempts, checkpoint duplicates, and alternative PDFs. Member SHA-256s distinguish exact copies from genuinely distinct revisions; ZIP member presence does not constitute independent theorem verification.

### PR-087-048 — Coprime-anchor and CRT preconditions
**Classification:** `SOURCE-HISTORICAL`. **Source:** S12,S13.
Historical reviews propose using a prime anchor beyond the cutoff and positive full-period survivors. The necessary target-preserving affine map and physical-prefix bound must remain explicit; the collision case is not removed by changing the anchor.

### PR-087-049 — Primorial crossing is a numerical comparison
**Classification:** `SOURCE-HISTORICAL`. **Source:** S14.
`GoldbachDeterminism.txt` uses `M(∏_{p≤p_n}(1−1/p))²` versus `√M log M`. Its reported crossing, reviewed in Batch 086, is a comparison of model expressions rather than a proved physical discrepancy ceiling.

### PR-087-050 — Independent physical capacity remains decisive
**Classification:** `V69-HANDOFF`. **Source:** S01,S07,S10.
The source-level Goldbach density bridge, UPRST signed-residual premise, and universal midpoint postulate are different mathematical obligations. Reuse exact LPF owners and compensated physical counts in V69; prove the strict placement-sensitive bound directly.

## Original Drive source custody register
Every source was fetched as a raw read-only file; the SHA-256 below identifies its actual bytes. Embedded ZIP members have their own complete hashes in the machine-readable registry.

| ID | Original file | Bytes | SHA-256 |
|---|---|---:|---|
| S01 | [GoldbachTwinPrimes-Corrected.zip](https://drive.google.com/file/d/15I_7fsIXNDSYMAS3J3Qo0PUX_nbdIiR9/view) | 16,819 | `74e11778d762f3758e2f8f02d82b3c8a3f0f55b0c55313bcf6cfc3fe83ec654c` |
| S02 | [Step1_Coordinate_API.zip](https://drive.google.com/file/d/1n0tN7gHWdIWwpLB9__DyO0uj2IUXNUEK/view) | 5,639 | `589181508b22ccdbd79330e183bd3bbdab33b407ef681700214198cc78808b83` |
| S03 | [PleaseReview.zip](https://drive.google.com/file/d/1QL-bCMIJhgkLWv97htl1ATsyRcIYwoBV/view) | 62,990 | `2f6251734a763534eaabbdd37a5c15ae89ad329152d3ca7cad535b2f26206909` |
| S04 | [Logs.zip](https://drive.google.com/file/d/1DJhEEQjo_NBrgVDKjJL4Fz5wT2lXrY4e/view) | 1,143,858 | `bc04379674612f9c472101292e721a395e719f8d2e0137cebb1df78ced8a3d04` |
| S05 | [Random.zip](https://drive.google.com/file/d/1GM8jmpMoFpm7uU9gvZfCcqKJX9jZN18d/view) | 2,275,826 | `c3678d8f8380df89740bdee2b2755e566f9937e28f6c9c02e41fc5ac2d8b7fbf` |
| S06 | [Quick Ways To Make Money.zip](https://drive.google.com/file/d/1e2wsgmbdZGYYCKAogWT8xXRBaU9u1hyG/view) | 235,629 | `9ca36307b194376650277be68e3cc84059e8a6a22a6d642f9f7d9bcda2ecfd94` |
| S07 | [Unified_Goldbach_UPRST_Lean4.txt](https://drive.google.com/file/d/1JwsSMmoDEij-93GsJo4zjXM8b3Dp8u98/view) | 6,639 | `cc5b28302c08b4fa2f697183232baf5d5df7004fafc7ed4df109d87ef61c0f61` |
| S08 | [UPRST_Analytic_State_Vector.txt](https://drive.google.com/file/d/1GZoWNeGvd025-adSR-BbXQzWVJXIUhA_/view) | 2,639 | `ad1bd42e947ed2eca874cd3ec285894720712a782df1dc7c9a18e4e41be082da` |
| S09 | [Helfgott's Circle Method Innovations.pdf](https://drive.google.com/file/d/1gQYdo7y4gSXMuxpb2ZF_t9aOP9te45Lt/view) | 145,364 | `1bdc0f150989ee1b2bfa21752ae01bbeb4dbfe5951488a99b4aa3cb3975cf3de` |
| S10 | [MidpointResidual_Lean_Reference (1).pdf](https://drive.google.com/file/d/1hp6q8q5GbUULHOxyQAE4cm5SYAt3vZl1/view) | 49,245 | `a42458b4318726e9bc1b5e920f9feb00185def19714060306321e5e987a1a5d3` |
| S11 | [Unit_Procession_Geometry_Postulate (1).pdf](https://drive.google.com/file/d/1EZ6fPzcXxtxFDk3R7YoDYjwoYJxBS-fb/view) | 9,467 | `fbe972e6f8e81303155514f158537d2195eaed1ccf723df0a87e7eefd0ed56bf` |
| S12 | [REview.txt](https://drive.google.com/file/d/1fRsWzANX_30lt260cOiudLypB3-7laTf/view) | 5,902 | `38d9028cbc63fddfa29dc1d8b83d726f0a4862db22dc1d306b0045052505e4d8` |
| S13 | [Gemini-REsponse-WithCRT.txt](https://drive.google.com/file/d/1tMN0pUBFeLqDNcq-2kjRRTzHQTQQq3O2/view) | 3,410 | `87893a04b836a94bce8d690d58f4a7d57e052573be5f9b87d36f8045f14b2619` |
| S14 | [GoldbachDeterminism.txt](https://drive.google.com/file/d/1bZXA22xG4vldivcgjCZ8ABYt0g5l9YYJ/view) | 2,471 | `92fdd468d1ab20ccded458478abba9897db302c28baa152c89cd895067edf1bc` |

### Archive member counts and relationship to previous batches
- `GoldbachTwinPrimes-Corrected.zip`: 16 file members, 34,411 bytes uncompressed. Member names and SHA-256 are recorded in `Batch_087_Source_Registry.json`.
- `Step1_Coordinate_API.zip`: 5 file members, 9,541 bytes uncompressed. Member names and SHA-256 are recorded in `Batch_087_Source_Registry.json`.
- `PleaseReview.zip`: 14 file members, 166,026 bytes uncompressed. Member names and SHA-256 are recorded in `Batch_087_Source_Registry.json`.
- `Logs.zip`: 8 file members, 1,873,239 bytes uncompressed. Member names and SHA-256 are recorded in `Batch_087_Source_Registry.json`.
- `Random.zip`: 19 file members, 17,439,325 bytes uncompressed. Member names and SHA-256 are recorded in `Batch_087_Source_Registry.json`.
- `Quick Ways To Make Money.zip`: 1 file members, 396,928 bytes uncompressed. Member names and SHA-256 are recorded in `Batch_087_Source_Registry.json`.

The `PleaseReview` archive is principally a wrapper of early sieve sources previously reviewed in Batch 083. `Logs` and `Random` similarly contain substantial earlier material. Exact member digests prevent treating repeated files as independent evidence. The integrated Lean checkpoint and September 3 midpoint/UPRST source definitions are the main new theorem-level focus of Batch 087.

## Proposed placement-sensitive V69 handoff
1. Carry canonical cofactor-one and first-owner primitives into the receiving kernel using a single import path, then check the complete Lake build and `#print axioms` on the actual target theorem.
2. Transfer the signed midpoint equivalence and the exact full-endpoint proper-obstruction correspondence as unconditional arithmetic bridges. Avoid importing the custom midpoint existence axiom.
3. Treat Euler individual survival products as a *baseline*, not a direct lower bound on correlated prime pairs. Prove any `h_pair_bridge` from owner overlap, resonance and physical placement, not from full-period positivity alone.
4. Carry the 18 exact UPRST signed-mass exceptions as regression cases for Track F; use separate `PP/PS/SP/SS` compensation rather than unconditional `residualMass≤0`.
5. Compare the resulting bound with the V69 bilateral identity `G+H+B*=|Q*|+J`, retaining all geometric and cutoff endpoint corrections. The all-target strict inequality is the independent mathematical closure obligation.

## Reproducibility and trust
Run `python3 Batch_087_Primary_Audit.py`, `python3 Batch_087_Secondary_Audit.py`, `python3 Batch_087_Parity_Audit.py`, and `python3 Batch_087_Parity_Independent.py` using only the Python standard library. Audit JSON receipts, original source IDs, ZIP member SHA-256, the batch manifest and a copy of this report are in the accompanying archive. The original sources remain read-only and no source ZIP is rewritten.
