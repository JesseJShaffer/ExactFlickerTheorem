# Batch 090 — Historical Goldbach Steppers, Finite Certificates, and V69 Witness Integrity

**Review date:** 2026-10-15/16 (archival review checkpoint; source dates retained independently).
**Custody:** Original source objects read-only; original Google Drive IDs retained; no source mutation.
**Dedicated destination:** `ProjectReview/InitialTesting_UnorganizedDownloads_Review` (`1bqSPvxpGa2eGAd-BB3VzwVsfQLLy1KT0`).

## Executive mathematical synthesis

Batch 090 reviews **16 historical Python development files plus one previously preserved 120-block JSONL finite-sweep receipt**. Two independently implemented audits passed **3,567,926 checks with **zero unexpected failures** (primary 564,504, secondary 3,003,422). These checks distinguish original-source definitions, independently reproduced finite results, exact universal arithmetic identities, and conditional global closure needs.

### Most important reusable results

1. **Window count must use ceiling:** for an odd anchor N, width w = floor(N^theta), the number of even targets in (N,N+w] is ceil(w/2), not floor(w/2). This precisely matches the historical one-count misclassification in Batch 079.
2. **Use proven primality, not 12 small MR bases at huge range:** 318665857834031151167461 = 399165290221 × 798330580441 is accepted as prime by four historical high-range Python MR methods.
3. **Certificate `ok` is a spot-recheck status:** a deliberately falsified digest/coverage/count metadata certificate can pass the historical `check_certificate`, because that function authenticates neither receipt hash nor all targets.
4. **Source finite run is internally consistent:** 120 contiguous rows cover 500,049,998 even positions E=6..1,000,100,000, with no source-recorded failures; 1,680 checked witness selections provide independent supporting evidence, without claiming a second full 500-million-target replay.
5. **Both certifier strategies preserve valid prime-pair witnesses:** the original mode and balanced mode were separately compared with independent primality across the 98 even targets 6..200, including 3+3.

## Definition and scope

Let N be an odd anchor, theta=a/b>0 rational in reduced form, and w=floor(N^(a/b)) the largest nonnegative integer with w^b<=N^a. Then

\[\mathcal W(N,w)=\{N+d:\ 1\le d\le w,\ d\equiv1\pmod 2\},\qquad |\mathcal W(N,w)|=\left\lceil\frac w2\right\rceil.\]

An individual target t has a **prime-pair certificate** if (p,q) are integers with p+q=t, p and q proven prime, and p,q>2. A finite interval certificate must enumerate the exact domain with no gaps/duplicates and provide or reconstruct a proven witness for **every** target. Neither a raw SHA-256 root nor successful checks of selected samples are substitutes for that quantified target proof.

## Audit summary

| Audit | Executed checks | Unexpected failures | Scope |
|---|---:|---:|---|
| Primary independent sieve, first-witness, window, MR, archived receipt | 564,504 | 0 | Independent Eratosthenes oracle through 200,000; 49,998 vectorized first witnesses; bounded MR and packed fixtures; 120 block receipts and 480 selected targets |
| Secondary trial-division owner ledger, randomized archived receipts and tamper regressions | 3,003,422 | 0 | 999,000 physical pairs at E<=4000; 1,200 independently selected receipt witnesses; certificate-tamper and float-bound regressions |
| **Combined** | **3,567,926** | **0** | Source-preserving finite verification |

**Important interpretation:** Reproducing a known historical defect is counted as a passing **regression test**, not a passing mathematical theorem. In particular, four pseudoprime acceptances and forged-certificate acceptance are precisely the phenomena the tests were designed to detect.

## Numbered findings


### Source lineage

#### PR-090-001 — Sixteen original scripts and one run receipt
All 16 supplied Python scripts parsed successfully, were hashed byte-for-byte, and are indexed by their original Drive IDs; the 120-block JSONL receipt is indexed separately.
**Classification:** VERIFIED SOURCE CUSTODY  \
**Source pointers:** S01–S17 (see SHA-256 custody table).

#### PR-090-002 — Small-to-large stepping ladder
Source modules explicitly cover in-memory sieves, packed odd sieves, floating/Decimal short windows, high-range Miller–Rabin, and optional gmpy2. This describes a sequence of implementation architectures, not proof to infinity.
**Classification:** SOURCE ARCHITECTURE  \
**Source pointers:** S12–S16 (see SHA-256 custody table).

#### PR-090-003 — Original window exponent
`GBSTEP-BigUlti-Opti.py`, `GBStepCertifier.py`, and the high-range Miller–Rabin stepper use decimal-string theta=0.525.
**Classification:** SOURCE DEFINITION  \
**Source pointers:** S01,S07,S13,S15 (see SHA-256 custody table).

#### PR-090-004 — 0.72 exponent branch
`GBupwaylate.py`, `GB-Gemini-version2.py`, and `GBnewSevenPointTwo.py` specify theta=0.72 and maintain block-level progress files.
**Classification:** SOURCE DEFINITION  \
**Source pointers:** S03–S05 (see SHA-256 custody table).

#### PR-090-005 — Source-claimed runtime range
The low-/mid-range algorithms include complete sieves and packed bits, while the larger ranges use a bounded probe list plus primality tests. Their performance labels are historical source claims rather than new measured benchmarks.
**Classification:** SOURCE CLAIM  \
**Source pointers:** S01,S12–S16 (see SHA-256 custody table).

#### PR-090-006 — No receipt from unexecuted sources
Reviewing or loading source code does not constitute execution of its complete 10^9, 10^18, or unbounded workloads. This batch ran only bounded fixtures and receipt samples.
**Classification:** EVIDENCE SCOPE  \
**Source pointers:** S01–S17 (see SHA-256 custody table).

#### PR-090-007 — Probe ceiling is a separate precondition
The Miller–Rabin first-match implementations scan a finite ordered list of candidate smaller primes, frequently derived from a fixed prime table. Exhausting that list raises an error; it is not a counterexample to Goldbach.
**Classification:** SOURCE BEHAVIOR  \
**Source pointers:** S13,S15,S16 (see SHA-256 custody table).

#### PR-090-008 — Original and balanced witness modes
The latest certifiers expose `original` ascending-prime first-hit search and `balanced` centered-band search; these choose different representatives from the same prime-pair carrier.
**Classification:** SOURCE DEFINITION  \
**Source pointers:** S01,S03,S07 (see SHA-256 custody table).

#### PR-090-009 — First-hit ordering
The ascending-probe search returns the minimum candidate prime p for which t-p is prime, provided the bounded probe list reaches at least one valid p.
**Classification:** MATHEMATICAL CONDITIONAL  \
**Source pointers:** S12,S13 (see SHA-256 custody table).

#### PR-090-010 — Balanced ordering
The centered-mode code searches from the midpoint outward, recording a pair with a smaller midpoint radius rather than necessarily the globally smallest left prime.
**Classification:** SOURCE BEHAVIOR  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-011 — Finite sweep claim schema
The earlier one-to-ten9 tool writes JSONL per-block receipts with lo, hi, count, max_p, failures; no per-target witnesses are stored in that JSONL.
**Classification:** SOURCE FORMAT  \
**Source pointers:** S12,S17 (see SHA-256 custody table).


### Independent primality

#### PR-090-012 — Packed sieve complete comparison
`packed_odd_sieve`/`bit_is_prime` agreed with a separate bytearray Eratosthenes sieve for every integer 0..200000 (200,001 membership checks).
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S14 (see SHA-256 custody table).

#### PR-090-013 — Odd-only sieve complete comparison
The unpacked `build_odd_sieve` matched independent primality on all 100,000 odd entries through 200000.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S12 (see SHA-256 custody table).

#### PR-090-014 — Fractory mask complete comparison
The bounded-set prime mask matched the oracle for all 200,001 indices from 0 to 200000.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S11 (see SHA-256 custody table).

#### PR-090-015 — Vectorized first witnesses
Source `scan_block(6,100001,...)` supplied 49,998 first-prime witnesses identical to the independent enumerated minimum p; no unresolved targets were returned.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S12 (see SHA-256 custody table).

#### PR-090-016 — Bit-packed first witnesses
The bit-packed stepper agreed with the independent minimum-prime witness in 5,498 selected tests.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S14 (see SHA-256 custody table).

#### PR-090-017 — Miller–Rabin first witnesses
For the same 5,498 selected small even targets, the historical stepper's first witness agreed with an independent sieve.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S13 (see SHA-256 custody table).

#### PR-090-018 — Bounded mirrored carrier
Thirty-six independently enumerated `GBStep-Fractory.py` configurations match the code output under the exact `[L,N]` endpoints and both `window` and `absolute` modes.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S11 (see SHA-256 custody table).

#### PR-090-019 — Both block modes preserve the diagonal
`GBupwaylate.block_original(6,202)` and `block_balanced(6,202)` each processed 98 targets with zero unresolved, including the exact 3+3 diagonal for E=6.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-020 — Block mode representative selection
Across 98 even targets E6..200, `original` agrees with ascending first p and `balanced` agrees with nearest-midpoint p.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S03 (see SHA-256 custody table).


### Window geometry

#### PR-090-021 — Rational window exponent definition
For positive N and rational theta=a/b (a,b natural, b>0), the exact integral width floor(N^theta) is `iroot(N^a,b)` (largest w such that w^b <= N^a).
**Classification:** UNIVERSAL INTEGER IDENTITY  \
**Source pointers:** S01,S03,S13–S16 (see SHA-256 custody table).

#### PR-090-022 — Physical odd-anchor target count
For odd N and integral width w, even targets in (N,N+w] are precisely N+1,N+3,...,N+2ceil(w/2)-1; count = ceil(w/2).
**Classification:** UNIVERSAL PARITY IDENTITY  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-023 — Historical 0.72 count truncation
`GBupwaylate.window_targets` and `certify_window` use floor(w/2), undercounting by exactly one when w is odd. This is the source of the duplicate partial-label mismatch independently reconciled in Batch079.
**Classification:** SOURCE COUNTEREXAMPLE AND REPAIR  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-024 — N=101 width witness
At N=101, theta=0.72 has width 27, hence 14 even targets, while `window_targets` reports 13.
**Classification:** EXACT ARITHMETIC COUNTEREXAMPLE  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-025 — Large N width witness
At N=10^18+1, theta=0.72 gives width 9,120,108,393,559, so correct target count is 4,560,054,196,780, one more than the source floor count.
**Classification:** EXACT INTEGER ARITHMETIC  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-026 — Decimal window tests
The Decimal-power source bounds agreed with exact 40th/25th integer-root computations in 621 tested source/anchor combinations through the stated finite range.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S01,S03,S15 (see SHA-256 custody table).

#### PR-090-027 — Finite precision is not an unbounded exactness certificate
The Decimal versions use a chosen finite precision (60 or 80 decimal digits). A universal theorem about floor(N^(a/b)) should use an integer root, independently of that precision.
**Classification:** PROOF-ENGINEERING CONSEQUENCE  \
**Source pointers:** S01,S03,S13,S15,S16 (see SHA-256 custody table).

#### PR-090-028 — Floating 0.525 error at 10^18+1
The historical bit-packed script computes width 2,818,382,975 for N=10^18+1, whereas the exact 40th integer root of N^21 is 2,818,382,931: 44 positions too many.
**Classification:** EXACT ARITHMETIC COUNTEREXAMPLE  \
**Source pointers:** S14 (see SHA-256 custody table).

#### PR-090-029 — Floating 0.525 error at 10^24+1
At N=10^24+1 the floating script reports width 3,981,015,252,991 instead of the exact 3,981,071,705,534, undercounting by 56,452,543 positions.
**Classification:** EXACT ARITHMETIC COUNTEREXAMPLE  \
**Source pointers:** S14 (see SHA-256 custody table).

#### PR-090-030 — No float endpoints in formal certificates
The Lean-receiving finite-target interval must use the exact integer root and precise inclusive/exclusive endpoint normalization; floating windows are suitable only for exploratory approximation.
**Classification:** V69 FORMALIZATION REQUIREMENT  \
**Source pointers:** S13–S16 (see SHA-256 custody table).


### Primality correctness

#### PR-090-031 — Explicit composite regression
The number N=318665857834031151167461 is composite, as proved by the exact factorization 399165290221×798330580441.
**Classification:** EXACT COUNTEREXAMPLE  \
**Source pointers:** S01,S03,S13,S15 (see SHA-256 custody table).

#### PR-090-032 — Four original MR false positives
The 9-to-18 stepper, high-range Python fallback, BigUlti-Opti Python MR, and 0.72 high-range Python MR all returned True for that composite.
**Classification:** EXECUTED SOURCE REGRESSION  \
**Source pointers:** S01,S03,S13,S15 (see SHA-256 custody table).

#### PR-090-033 — 12 small bases are not sufficient for advertised upper range
The historical comments describe the 12-base Miller–Rabin implementation as deterministic below 3.3×10^24. The composite regression below that limit disproves that range assertion.
**Classification:** COUNTEREXAMPLE TO RANGE CLAIM  \
**Source pointers:** S01,S03,S13,S15 (see SHA-256 custody table).

#### PR-090-034 — Search and recheck coincide without gmpy2
In non-gmpy2 execution, the code sets both `is_prime` and `recheck_prime` to wrappers of `_mr_python`, so comparing them does not provide independent primality assurance.
**Classification:** SOURCE DEPENDENCY  \
**Source pointers:** S01,S03 (see SHA-256 custody table).

#### PR-090-035 — Probable-prime backend separate from kernel certificate
An optional `gmpy2.is_prime` branch increases screening confidence, but the source alone does not provide machine-checkable per-number primality proofs for arbitrary integer sizes.
**Classification:** FORMAL CERTIFICATION REQUIREMENT  \
**Source pointers:** S01,S03,S15 (see SHA-256 custody table).

#### PR-090-036 — First-prime witness sufficiency
A verified tuple (t,p,q), with t=p+q and proven primality of p and q, certifies its individual even target. Uniform coverage also requires verified completeness of the target enumeration.
**Classification:** UNIVERSAL FINITE-CERTIFICATE LOGIC  \
**Source pointers:** S12–S17 (see SHA-256 custody table).

#### PR-090-037 — Small-input diagonal preserved
The pair E=6=3+3 and its half-carrier role survive both original and balanced block algorithms; E=4 is a separate 2+2 base case.
**Classification:** FINITE BASE CERTIFICATE  \
**Source pointers:** S03 (see SHA-256 custody table).


### Historical receipts

#### PR-090-038 — Block receipt record count
The 1e9 sweep JSONL contains exactly 120 contiguous block records; each block count matches its half-open even-number interval.
**Classification:** INDEPENDENT STRUCTURAL VERIFICATION  \
**Source pointers:** S17 (see SHA-256 custody table).

#### PR-090-039 — Receipt total
The 120 block counts sum to 500,049,998 target positions, spanning even integers 6 through 1,000,100,000 inclusive.
**Classification:** INDEPENDENT STRUCTURAL VERIFICATION  \
**Source pointers:** S17 (see SHA-256 custody table).

#### PR-090-040 — Recorded success status
Every one of the 120 historical records has an empty `failures` field; this records the producer-run finite computation result, not an independently reconstructed all-target witness array.
**Classification:** HISTORICAL PRODUCER CLAIM  \
**Source pointers:** S17 (see SHA-256 custody table).

#### PR-090-041 — Primary selected witness replay
The primary audit selected 480 block-boundary/interior even targets and constructed independently checked prime-pair witnesses within each recorded `max_p` bound.
**Classification:** INDEPENDENT FINITE RECHECK  \
**Source pointers:** S17 (see SHA-256 custody table).

#### PR-090-042 — Secondary randomized witness replay
The secondary audit independently chose 1,200 randomized target positions, using trial division rather than the Miller–Rabin routines to certify their prime-pair witnesses.
**Classification:** INDEPENDENT FINITE RECHECK  \
**Source pointers:** S17 (see SHA-256 custody table).

#### PR-090-043 — Receipt sample support versus exhaustive scope
The 1,680 audited witness selections and correct partition counts support the historical run; they do not, by themselves, reprove all 500,049,998 source-reported per-target primality assertions.
**Classification:** CERTIFICATE SCOPE  \
**Source pointers:** S17 (see SHA-256 custody table).

#### PR-090-044 — Sample and block recheck behavior
`check_certificate` checks stored samples and a randomly selected subset of blocks; it does not rederive every unrecorded per-target witness.
**Classification:** SOURCE BEHAVIOR  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-045 — Demonstrated digest and count acceptance
A deliberately modified source-format test certificate with invalid digest, `verified=0`, `covered=False`, and incorrect claim label returned `ok=True` because the sample and one selected block were valid.
**Classification:** EXECUTED SOURCE SECURITY TEST  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-046 — Progress file trust boundary
`_load_blocks` keys JSON objects by start offset `a` and accepts forged `count` and `hash` fields without checking provenance or arithmetic. A read-only temporary fabricated block was accepted.
**Classification:** EXECUTED SOURCE SECURITY TEST  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-047 — Resume configuration key collision
The progress filename includes N, mode and exponent but omits c, floor, block size, and prime backend parameters, permitting incompatible block reuse under different settings.
**Classification:** SOURCE DESIGN DEFECT  \
**Source pointers:** S03 (see SHA-256 custody table).

#### PR-090-048 — Hashes are not self-authenticating proofs
The stored per-block SHA-256 summaries cover successful `(target, smaller_prime)` pairs but an ordinary hash alone does not establish primality, exhaustive target coverage, or honest receipt construction.
**Classification:** PROOF STATUS DISTINCTION  \
**Source pointers:** S01,S03 (see SHA-256 custody table).


### V69 transfer

#### PR-090-049 — Universal physical LPF certification horizon
For even E=2M>=6 on the odd half-carrier 3<=a<=M, the upper endpoint satisfies E-a<=E-3, so every composite endpoint has a proper prime divisor <=floor(sqrt(E-3)).
**Classification:** UNIVERSAL MATHEMATICAL THEOREM  \
**Source pointers:** S03,S12 (see SHA-256 custody table).

#### PR-090-050 — Exact first-owner partition
Across 999,000 physical pairs in even targets 6..4000, zero proper obstructions matched prime pairs, and every composite-contaminated pair had the expected least obstruction owner.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S03,S12 (see SHA-256 custody table).

#### PR-090-051 — Exact incidence telescope
The secondary audit verified G+I=A+R in each of 1,998 targets E=6,8,...,4000, totaling 86,851 prime pairs and 912,149 obstructed pairs.
**Classification:** INDEPENDENT FINITE VERIFICATION  \
**Source pointers:** S03,S12 (see SHA-256 custody table).

#### PR-090-052 — Strong finite certificate interface
For each block, construct a total map from every admissible even target to (p,q) and attach independently checkable primality proofs; prove target-range coverage/disjointness and bind every field and file hash to a signed manifest.
**Classification:** PROPOSED LEAN HANDOFF  \
**Source pointers:** S01,S03,S12,S17 (see SHA-256 custody table).

#### PR-090-053 — Witness existence versus quantitative radius
A full `WindowGood` certificate proves one prime pair exists per target, whereas a `BandGood` certificate also requires verified midpoint radius |p-q|/2<=specified bound. Keep these assertions separate from K_min and L(P).
**Classification:** PROPOSED LEAN HANDOFF  \
**Source pointers:** S01,S03,S07 (see SHA-256 custody table).

#### PR-090-054 — Closure implication
The exact identity G=|A|-|Bad| transfers finite witness coverage into the V69 first-owner ledger. To cover all even targets still requires an independently established uniform strict capacity inequality or a separately justified infinite induction.
**Classification:** CONDITIONAL UNIVERSAL REDUCTION  \
**Source pointers:** S01,S03,S12,S17 (see SHA-256 custody table).

#### PR-090-055 — Original files preserved
No original Drive files were altered, and no long source-program computation or Lean kernel compilation was claimed. All tested scripts, extracted receipts, and custody metadata are separately versioned.
**Classification:** DATA INTEGRITY  \
**Source pointers:** S01–S17 (see SHA-256 custody table).

## Exact regression examples

| Case | Original source output | Independent exact value | Interpretation |
|---|---:|---:|---|
| theta=0.72, N=101 target count | 13 | 14 | Odd-width off-by-one |
| theta=0.72, N=10^18+1 target count | 4,560,054,196,779 | 4,560,054,196,780 | Odd-width off-by-one |
| theta=0.525, N=10^18+1 width (float script) | 2,818,382,975 | 2,818,382,931 | 44 excess positions |
| theta=0.525, N=10^24+1 width (float script) | 3,981,015,252,991 | 3,981,071,705,534 | 56,452,543 missing positions |
| 12-base MR, N=318665857834031151167461 | Prime (`True`) in four historical Python routines | Composite (factored) | False primality certificate |

## Physical owner ledger — independent selected targets

| Even E | Odd half-carrier A | True Goldbach pairs G | Properly obstructed pairs | Incidences I | Redundancy R |
|---:|---:|---:|---:|---:|---:|
| 6 | 1 | 1 | 0 | 0 | 0 |
| 8 | 1 | 1 | 0 | 0 | 0 |
| 10 | 2 | 2 | 0 | 0 | 0 |
| 12 | 2 | 1 | 1 | 1 | 0 |
| 50 | 12 | 4 | 8 | 10 | 2 |
| 98 | 24 | 3 | 21 | 28 | 7 |
| 1000 | 249 | 28 | 221 | 471 | 250 |
| 4000 | 999 | 65 | 934 | 2212 | 1278 |

At each audited E, **G+I=A+R** holds. The identity is generally valid under the precise definitions: each zero-hit candidate is counted once as a prime pair; each positive-hit candidate contributes one to A and its extra hits to redundancy R. This is an exact combinatorial telescope. The finite run does not establish a new strict upper bound for composite coverage at all E.

## Historical 1e9 receipt lineage

- Original Drive ID: `1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL`; original display name `goldbach_1e9.jsonl` (staged unchanged at `goldbach_1e9.jsonl.bin`).
- 120 contiguous half-open block records, including the final shorter block.
- First included even target 6; final included even target 1,000,100,000; last exclusive high endpoint 1,000,100,001.
- Every recorded failures list is empty; reported target cardinality is 500,049,998.
- This report independently validates counts, contiguity and 1,680 selected prime-pair witness occurrences. It does not claim full independent producer-run replay.

## V69 formalization handoff

**Recommended Lean interfaces (specifications only; no new on-host Lean build was performed):**

```text
physicalEvenTargets(N,w) := all even t with N < t <= N+w
exactWindowCount(N,w) = ceil(w/2) for odd N
blockWitness(t) := {p,q, hpPrime, hqPrime, hpq : p+q=t}
completeBlockCertificate := every t in physicalEvenTargets has one blockWitness
completeRunCertificate := contiguous nonoverlapping blocks with proved union=target window
goldbachExists(t) follows by reading blockWitness(t)
```

A strong implementation must also check (a) correct provenance, (b) backend-dependent primality validity, (c) hash commitments recomputed from included witness data, (d) resuming only with identical c/floor/block/exponent/backend settings, (e) exhaustive coverage rather than a nonzero sample, and (f) the strict capacity statement separately for the all-target theorem.

### Closure separation

For the physical odd half-carrier A(E), the exact equality G(E)=|A(E)|-|Bad(E)| is universal. A source-report or finite certificate supports the specific E it covers. The V69 objective is to derive an **independently justified strict all-target composite owner-capacity bound** |Bad(E)|<|A(E)|, or another logically complete all-target bridge; merely transporting finite receipts does not supply that bound.

## Read-only source custody index

| Pointer | Original filename | Drive ID | Bytes | SHA-256 |
|---|---|---|---:|---|
| S01 | `GBSTEP-BigUlti-Opti.py` | [`13C8E9eRTIUvL28qRbw4yL-fengl10Xwf`](https://drive.google.com/file/d/13C8E9eRTIUvL28qRbw4yL-fengl10Xwf/view) | 26,103 | `b8831b05030896031fd1cf5bd73a4339c0f276a3016852d2cff1403722573ce8` |
| S02 | `GB-NewTests.py` | [`1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj`](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view) | 25,339 | `03d1a3bcd1bbe362a4ad29d244601ebfa9f86cb356c35daeff3c3c6105083bb6` |
| S03 | `GBupwaylate.py` | [`1hVg2FzZ1WmxmbBKk5jB62VASXPFUbasg`](https://drive.google.com/file/d/1hVg2FzZ1WmxmbBKk5jB62VASXPFUbasg/view) | 29,721 | `338ba53d4a982f79883f3815726b54765da489e2951834a64f1cf84725f6bb20` |
| S04 | `GB-Gemini-version2.py` | [`1iCrLKl8KhgsXWyUDGW0HCE29iDnR5a6h`](https://drive.google.com/file/d/1iCrLKl8KhgsXWyUDGW0HCE29iDnR5a6h/view) | 20,001 | `cff7e0e8af8268f0111e57c6508b9e6b3ee84737ce1e5679f63819234c4d52b7` |
| S05 | `GBnewSevenPointTwo.py` | [`1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p`](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view) | 29,698 | `1bca3ddd0a1f0f15415b18d882b63c9dba5eb5a6f40e36b9e29d0c03bde76e3a` |
| S06 | `PrimeSteppingBignCertifyer.py` | [`1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ`](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view) | 22,270 | `3b4c1097688f530b26177f22d9f5533572588bccb558991ca48e25b636d41295` |
| S07 | `GBStepCertifier.py` | [`11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA`](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view) | 12,507 | `b724eb5f7d5920afdd60238f99515290f7f75f0e91d3faa4efdb1b0331417c7a` |
| S08 | `GBStepperAIUltimateFracckingBigOne.py` | [`1vNRkmu5SwUTfYPo-CobKZjCLwcThdCsv`](https://drive.google.com/file/d/1vNRkmu5SwUTfYPo-CobKZjCLwcThdCsv/view) | 18,665 | `37837af90c28697fe39275a2308a8ba719765f131a9b79fa971eb7801e66f857` |
| S09 | `GBStepperAIUltimateFracking.py` | [`1o8dZbBY2zHp1lp8Bl1EETATHuGn3BkKV`](https://drive.google.com/file/d/1o8dZbBY2zHp1lp8Bl1EETATHuGn3BkKV/view) | 14,803 | `511ed6e8c7331d7c971891a0c1e7c47f58ce3e81e0831b91b5ea5e800bf60ac1` |
| S10 | `GBSweaper-frac.py` | [`10y_gJF0lAML-qbzgV2nacBB4IW9XGf3N`](https://drive.google.com/file/d/10y_gJF0lAML-qbzgV2nacBB4IW9XGf3N/view) | 6,239 | `7267e6513900dfb059897025e4635972fe95fc4a9b737f8762a81dede479b722` |
| S11 | `GBStep-Fractory.py` | [`1gLVrMMXvdOiOqCN35VT-PS6MZAibU0m5`](https://drive.google.com/file/d/1gLVrMMXvdOiOqCN35VT-PS6MZAibU0m5/view) | 3,718 | `4b0beb572349b6bb725a85a7a34bad9ed93cf3d96b1db2c70af16e21e7138e7e` |
| S12 | `GBStep-one-to-ten9.py` | [`12AyoH_lu0sJdo0VkGYwadEphO3MVNc4h`](https://drive.google.com/file/d/12AyoH_lu0sJdo0VkGYwadEphO3MVNc4h/view) | 6,363 | `e7afb80b4c334f5a51c1aaef1e54131426403c5b2cd2f87d48fa064d4abc7d58` |
| S13 | `GBStep-Miller–Rabin-ten-9to18.py` | [`1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu`](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view) | 7,861 | `7a0d62d94f9aad66904e29f25a27c81d71daedc6dae8cc89458be189b8e4015b` |
| S14 | `GBStep-BitPacked-ten-7to9.py` | [`1hlsIKulXk_amBMKQ39qXcKl_R1LWELIn`](https://drive.google.com/file/d/1hlsIKulXk_amBMKQ39qXcKl_R1LWELIn/view) | 7,346 | `5430e35faeefd7605a1e86fd035716baf6314e7ca41442f2deccbb4aaee8c1b3` |
| S15 | `GBStep-Miller–Rabin + gmpy2-ten-18toGoldbach.py` | [`1zxReAz5tXU6OhPlwDIWmyjgk0gV1T21R`](https://drive.google.com/file/d/1zxReAz5tXU6OhPlwDIWmyjgk0gV1T21R/view) | 8,533 | `50ef8b63e98d3ba8e094edd33e9da78bf3344fa7b738398ccb06535cab8f8c66` |
| S16 | `GoldbachStepper1.py` | [`1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f`](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view) | 2,563 | `c9f315ba82092d7b6a050280bd899f86eb06ab63ae73e0c233aa91b3429ea300` |
| S17 | `goldbach_1e9.jsonl` | [`1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL`](https://drive.google.com/file/d/1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL/view) | 10,028 | `dd46fdfab5d87a2999110926578c9b00ed67bf42efd52397d1d2d1edc869436c` |

## Reproducibility / integrity

- Re-run `audits/Batch_090_Primary_Audit.py` and `audits/Batch_090_Secondary_Audit.py` after the 16 original scripts and source receipt are staged read-only in `/mnt/data`. The scripts record detailed category counts and regression outputs as JSON.
- Peak audit memory remained bounded by modest sieve arrays (around 200,000 entries) and selected source tables; full historical 1e9 scans were not invoked.
- Archive contains this report, independent audit code/results, source registry, findings JSON, and an output manifest. Source copies are referenced by hash rather than republished inside the audit archive.
- Related prior detailed treatments: Batch 077 owner overlap, Batch 079 certificate endpoint correction, Batch 082 nested-triple repair, Batch 086 obstruction horizon, Batch 089 pseudoprime and floating-window regressions.

## Next batch — 091

Prioritize remaining early `GB-*` scripts and historical original development/test zip archives, then reconcile their parameter choices and recorded finite witness ranges against the fully indexed receipts. Carry any new exact first-owner/coset physical placement bounds toward V69 Track C/BC/F. Keep all historical Drive originals immutable.
