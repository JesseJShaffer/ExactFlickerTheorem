# 5UP-MUR-Space — Consolidated Project Status Review

**Ledger date:** 2026-09-22 (America/Phoenix)  
**Project:** 5UP-MUR-Space / 5UP-Mod-Space  
**Record type:** Cross-conversation status synthesis and next-work handoff  
**Status:** RESEARCH REVIEW; reported compilations and finite results are distinguished from independently reproduced runs  
**Preservation:** New, copy-only LedgerLog entry. Do not overwrite earlier research files or treat this review as a replacement for their underlying logs.

## Executive status

The objective remains to establish either an unconditional proof of the even Goldbach conjecture or a certified counterexample, using the Unit Procession, complementary/MUR constructions, modular signatures, and formal verification in Lean. The primary formal accomplishment is an exact physical paired-obstruction ledger and signed-survivor telescope. The remaining mathematical objective is a **noncircular, uniform inequality** showing that at least one parity-valid candidate survives all proper prime obstructions. The project-wide coordination review labels this **G1 (exact interfaces)**; this is different from the implementation milestones named Gates A–G.

The September 22 V4 work is an important integration: an all-integer modular first-zero/first-owner construction of the familiar Unit Procession is connected to the existing *physical* MUR universe. According to the Director's local report, `UnitModularMURAdapter.lean` compiled in a **9,013-job** build, and the displayed terminal theorem depends only on ordinary Lean foundations (`propext`, `choice`, `Quot.sound`). Separately, the independent coordination v2 review reports a **9,212-job**, clean `FiberSpace-Sept21_v5` build on September 21. These are different reported checkpoints, not one monotonic build sequence; neither is independently rebuilt by this review.

**Status in one sentence:** the exact counting architecture has become much more coherent and formally connected, while the universal strict inequality remains open.

## 1. Foundational architecture and conventions

The original shared-X-axis architecture is intact:

| Object | Function |
| --- | --- |
| Unit Procession | `(X,Y,Z)=(N,lpf(N),N/lpf(N))` for `N>=2`, with `lpf(p)=p` for a prime. |
| Inverse Procession | `(N,N/lpf(N),lpf(N))`. |
| Procession of Squares | Lower factor is the largest divisor of `N` at or below `sqrt(N)`; cofactor is its paired upper factor. |
| Modular Procession | Quotient/remainder coordinates and zero-residue divisibility signatures. |
| Complementary Procession / OMC | Partner/complement structure for an even target and its obstruction owners. |
| Union sets | Bind compatible processions to the same cardinal `X` baseline. |
| MUR | Mass summation and comparison over the resulting common space. |

Keep the original distinction: **union sets assemble; MUR mass-sums**. Modular signatures, 5iBER, the factorial/primorial coordinates and the OMC scanner are extensions or typed restrictions, not replacements for the physical Goldbach candidate universe.

For `E=2M`, maintain one explicit parity-valid candidate universe and an exact proper-divisor convention: a stage prime equal to a prime endpoint is not a composite obstruction. Distinguish raw modular divisibility, proper hits, new first-owner hits, prior-hit multiplicity and endpoint corrections. Keep `K_min` (minimum witness radius) separate from `L(P)` (guaranteed coverage span), and isolate the diagonal `E=2P` case as specified in the project discussions.

## 2. September 22 V4 all-integer construction and compiled Gate G

The V4 constructor derives the existing Unit coordinates without taking a precomputed prime list as a constructor input. For `N>=2`, use the detection zero-support set

`Z_N={d : 2<=d<=isqrt(N), N mod d=0}`.

- If `Z_N` is empty, `N` is prime and the Unit lower factor is `N`.
- Otherwise the first zero, `min Z_N`, is the least prime factor of `N`.
- The last zero, `max Z_N`, is the Procession-of-Squares lower factor; the empty-set default there is `1`.

These constructions must be extensionally equal to the existing Unit, Inverse and Squares definitions. Factorial magnitude brackets, factorial divisor pillars, factoradic addresses and vertical exponent fibers remain distinct derived coordinates, not competing definitions of Unit `Y`.

The September 22 Gate G checkpoint reports that earlier Gates A–F established modular selectors, owner stages/layers, finite products, exponent fibers and CRT preflight, and that Gate G connects this backend to the **full parity-reduced physical paired-obstruction universe**. It explicitly preserves composite-left candidate rows; it does not silently redefine the physical population as the strict OMC prime-source subset.

The reported `UnitModularMURAdapter.lean` terminal theorem gives the exact MUR incidence decomposition, for active physical stages `p`:

`sum_p |Raw_p| = |Blocked| + sum_p |Prior_p| + sum_p |End_p|`,

where `Blocked` is the disjoint union of genuinely new first-owner hits. Equivalently, `|Blocked|=sum_p |New_p|`. The gate also transports the physical signed discrepancy and Goldbach cardinality telescope to the V4-derived generator interface.

**Interpretation:** disjoint first ownership avoids duplicate counting of the *union* without claiming modular overlaps have vanished; prior incidences and endpoint corrections remain explicit. The compiled identity is exact accounting, not a strict nonsaturation inequality. Gate G is a reported local build; preserve complete log, toolchain, Mathlib version and source hashes before calling the whole branch independently reproduced.

## 3. Lean FiberSpace v5: state of the terminal theorem

The September 22 coordination v2 review reports `Third Round/FiberSpace-Sept21_v5` built successfully with **9,212 jobs**, no active `sorry`/`admit`/new mathematical axiom in the audited tree, and printed axioms within ordinary Lean foundations for the inspected terminal dependencies. It supersedes an older September 19 checkpoint that showed an unresolved active telescope `sorry` and a build failure. The `sorry` survives only in an archived historical source, according to that review.

The existing exact interfaces include:

- Extraction from a positive `goldbachSet` cardinality to a prime-pair witness.
- Exact survivor/incidence/redundancy and least-prime-factor partitions.
- Odd-stage new-hit/earlier-hit/endpoint ledgers.
- An exact physical telescope identifying final survivors with the Goldbach pair count.
- The strict criterion `G(M)>0 iff D(M)<A(M)`, with `G(M)=|goldbachSet M|`, `A` ideal mass and `D` physical signed discrepancy.

All terminal all-target statements are still **conditional on a quantitative bound or a bridge hypothesis**, or are algebraic reformulations of `G(M)>0`. The finite unconditional `FiniteCertificates` results apply only to their named small cases.

**Direct-certificate correction:** `goldbach_verified_of_direct_certificate` was identified in the v5 review as circular for proof purposes because its reserve is defined using the *final* survivors. It should be deprecated or redefined as a genuine partial-sieve reserve. The separate `LPFSlidingTailBound.prefixSurvivors` construction is noncircular, but its broad `ZRayCapacity` tail counts too many raw intercepts to yield a useful large-target certificate. Do not substitute a sharper Python LPF-restricted tail without a theorem proving its correspondence to the Lean capacity and the same candidate window.

## 4. OMC, 5iBER, modular signatures and experimental state

Keep **two typed populations**:

1. **Physical MUR/FiberSpace:** all parity-valid paired candidates, with a proper obstruction on either endpoint and physical first-owner hits `N_r^phys`.
2. **Strict OMC prime-source subspace:** source primes `s` with complement `c=E-s`, and complement least-prime-factor owner histogram `H_r`.

For the complete strict prime-source inventory, `K=G+sum_r H_r` and `R_t=G+sum_{r>t}H_r` are exact. The identification `N_r^src=H_r` needs matching source, endpoint and cutoff conventions. It is **not** an automatic identification of `N_r^phys` with `H_r`: full physical rows can have composite sources and first ownership on either endpoint.

Recorded finite work includes:

- Primorial phase-transfer audit: `COMPLETE`, 93 targets, 6 mirror pairs, zero mirror failures, five passing unit tests (reported local run).
- September 16 audit: an 11D exhaustive finite run for even `E<=10^7`, plus 51 selected outer-shell stress targets through `E=10^10`; the fifth-order error fraction becomes substantial on the hardest selected examples, so no target-independent fifth-order theorem follows.
- OMC CRT ownership/fingerprint and two holdout investigations. The later masked 540k–640k holdout retained 421 candidates and evaluated 1,716 distinct targets, with average candidate-minus-control survivor fraction about `-0.00015501785555`. This is a small heterogeneous finite diagnostic, not a universal phase inequality.
- V4 scalar/segmented affine checks on the specified 21-target wheel sequence and exact wheel-count `Delta S=154`; this count is a straightforward arithmetic consequence of the stride, not a separately discovered distribution mechanism.

The September 22 integrated research plan prioritizes a **same-target dual-universe bridge** over another outcome-selected large CRT search. The frozen target manifest should include `E=100000`, `345502`, `306818`, `220`, a diagonal `E=2q`, powers of two, and targets with `r|E` at 11, 13, 17. Log both populations, their genuinely new hits and baselines, the `s=r` exception, proper-owner square-root gates, diagonal, and full-vs-bounded status. Assert all telescope and restriction equalities; preserve all failures.

## 5. Retired, corrected and unresolved claims

Do not promote historical claims solely because they appear in a prior PDF, ledger or green build. The later reviews identify the following as rejected or corrected:

| Claim | Recorded issue |
| --- | --- |
| Universal `S >= (10/13)A` | Fails at `E=68`. |
| `A-S <= 2 sqrt(E)` | Thousands of finite violations recorded by the independent review. |
| V4.1 `470/470` negative residuals | Wrong normalization: paired physical `nu/p` baseline was applied to a prime-source universe. Corrected eligible-stage diagnostic was 250 positive and 183 negative on 433 stages, not a sign law. |
| `Delta S=154` as a new distribution law | Exact elementary wheel-state count for the chosen stride. |
| `EXPONENT_ORBIT 97.9%` | Labeling artifact. |
| Old Astra powers-of-ten extrema | Sieve bug omitted a divisibility-by-3 check for one endpoint. |
| Zero-error CRT baseplate and pair-only envelope `B_z<=U_z` | Fails at `p=17` and at `z=401`; preserve these as mandatory regressions. |
| Final-survivor-based direct reserve | Circular as an independent Goldbach proof input. |
| Historical integrated 19UP report | Earlier audit saw incomplete or incompletely synchronized artifacts; require a final manifest before claiming completion. |

The finite failure of a proposed *sufficient bound* is not a Goldbach counterexample. New ledger notes should record these retractions explicitly while preserving original records.

## 6. Primorial/factorial/scale track

For indexed `A_n=prod_{i=1}^n p_i`, targets `E=mA_n+Delta` obey, for every base prime `q|A_n`,

`E-p == Delta-p (mod q)`.

This first-order phase repeats at primorial multiples, while the legal candidate interval, later-prime owners, quotient bands and final Goldbach counts need not repeat. If `q|A_n`, `v_q(mA_n)=1+v_q(m)`. Extra exponent depth in an *existing* base prime does not automatically add a new distinct eliminator for other prime candidates. Factorial common-reset anchors and their valid prime-power moduli may refine placement/ownership analysis, but numerical factorial brackets and actual divisibility resets must not be conflated.

Track B proposes two-sided factorial bracket placement, first-owner separation between base and later primes, adversarial phase designs and bounded huge-anchor checks at indexed primorials 100 and 1000. These are exact-identity and experimental research paths; their proposed tail/Anti-Shield inequality is open. The V4 prime-free constructor is a potential shared implementation interface, not evidence by itself that the tail is small.

## 7. Unified mathematical objective

Choose an admissible, **predetermined** physical candidate window `W` for even `E=2M` and a prime cutoff `z`. Let:

- `S_z(E,W)` be the count of proper-obstruction survivors after the prefix sieve;
- `C_z(E,W)=A0(E,W)*prod_{3<=p<=z}(1-nu_p(E)/p)` be the same-window ideal CRT mass, where `nu_p(E)=1` when `p|E`, otherwise `2`;
- `B_z=C_z-S_z` be the **signed aggregate prefix discrepancy**;
- `T_z^LPF(E,W)` be an independently bounded window-specific LPF-restricted capacity for later genuinely new obstructions.

The finite bridge is exact:

`S_final(E,W) >= S_z(E,W)-T_z^LPF(E,W)`.

A useful unconditional proof route would independently establish a `U_z(E,W)` such that

`B_z <= U_z < C_z-T_z^LPF`.

Then `S_z >= C_z-U_z > T_z^LPF`, giving a final survivor. A uniform argument must provide a legal window/placement and cutoff for every sufficiently large even target, with finite exceptions separately discharged. `U_z` must not use the final survivor count, a post-hoc witness-chosen window, or a full-period CRT average applied to an unmatched short window. Both prefix and tail must use the **same candidate population, parity convention and legal window**.

This is the point of contact for the LPF and MUR first-owner ledger, exact CRT phase/overlap work, OMC diagnostics, modular prime signatures, factorial resets and sliding-window placement. The missing mathematical content is a genuinely independent, parity-sensitive or otherwise effective estimate, not another equivalent cardinality identity.

## 8. Next coordinated handoff

1. **Freeze provenance:** preserve the v5 and Gate G logs, source hashes, `lean-toolchain`, `lake-manifest.json`, theorem statements and `#print axioms`. Keep their separate checkpoint dates and branch names explicit.
2. **Repair/deprecate the circular direct certificate:** use the genuine partial-sieve reserve and prove a same-window LPF-restricted capacity/injection rather than broad raw ray intercepts.
3. **Build the dual-universe bridge:** one frozen target manifest and `E,r` ledger linking physical first owners to restricted OMC complement owners. Zero semantic mismatches is the acceptance gate; do not assume population equality.
4. **Attack the signed prefix/restricted tail:** preserve phase-sensitive incomplete CRT blocks, endpoints, prior-overlap cancellation and actual placement. Falsify any independent proposed `U_z` first against `p=17`, `z=401`, odd/parity boundaries, midpoint/diagonal cases and varied arithmetic classes.
5. **Return to sliding coverage:** keep `K_min` and `L(P)` distinct; prove legal predetermined placement/width rather than selecting an observed witness after the fact.
6. **Keep finite data reproducible:** local scripts, restartable runs, manifests, full failure logs, independent primality tests and a memory budget below 8 GB. Never substitute large finite scans for a uniform theorem.

## 9. Status / provenance note

This is a cross-conversation synthesis prepared from the available project conversation context, uploaded historical discussions and the specific current Drive documents below. The author did **not** independently run the user's local Lean builds or re-evaluate each stored numerical artifact. Statements about compilation, audits and datasets are identified as *reported* where appropriate. Later corrective reviews take precedence over unsupported historical headlines without deleting the history.

### Primary source trail

- [September 22 coordination v2 review and v5 terminal-theorem audit](https://drive.google.com/file/d/12bsk7WrrHgBsaUvY-ayf4qiGRE4poZve/view)
- [September 22 UnitModular MUR Gate G compiled checkpoint](https://drive.google.com/file/d/1FkNK67Dn3nQfD6lGMrtpS75aVMR-ZCS3/view)
- [September 22 5iBER/OMC integrated next research plan](https://drive.google.com/file/d/11zJzEtGSZZf6_jehaUwQtLHGz6bVAHDD/view)
- [September 21 LedgerLog2 canonical research update](https://drive.google.com/file/d/1xC2RVD5uxCiH4hSe4fW492HpBz34YxHE/view)
- [September 21 LedgerLog2 index](https://drive.google.com/file/d/1FeDSRiX3-iFXr5BNEz0ArbiB5vtYnB7A/view)
- [September 22 V4 prime-free Unit Procession proposal](https://drive.google.com/file/d/14G9Jlwmg4IlmFjv_PGlDdKoOgbXHidzl/view)
- [September 22 Track B primorial/factorial bridge](https://drive.google.com/file/d/1aqhMZ5B8fqRysAtzQ5ZpnJqsxZdRQ2tD/view)
- Historical uploaded PDFs: *Mathematics of 5UP Overlap Removal*, *Reviewing 5UP Prime Theory Work*, *Formalizing Prime Sieves in Lean*; historical checkpoint `CheckPoint-Sept09-2338.txt` and conversation exports `Gpt1.txt`/`Gpt2.txt`.
