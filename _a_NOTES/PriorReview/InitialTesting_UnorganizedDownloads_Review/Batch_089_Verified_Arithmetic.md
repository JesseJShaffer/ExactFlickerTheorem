# Batch 089 — Early Prime-Array, Shadow-Tensor, and Historical Log Verification

> **Date:** 2026-10-15. **Source folder:** `Initial Testing` and `Initial Testing/chatlogs2`. **Destination:** `ProjectReview/InitialTesting_UnorganizedDownloads_Review`. Originals read-only.

## Executive audit status

- **Original Drive source objects:** 9; **selected embedded review members:** 12; **archived members indexed:** 128.
- **Numbered findings:** 55.
- **Primary/secondary audit:** 148,863 + 5,556,139 = **5,705,002** successful checks, **zero unexpected failures**.
- **Proof levels:** Exact universal set/index/CRT identities are separated from finite verified arithmetic, historical source statements, and conditional Goldbach closure proposals.
- **Safety:** Original Python scripts were never edited or run as unbounded programs; function bodies were imported by AST, and numerical runs remained memory-bounded.

## 1. Original Drive source custody

| Key | Original object | Bytes | SHA-256 | Source location |
|---|---|---:|---|---|
| S01 | [Other1.py](https://drive.google.com/file/d/1RZaYsHVMya71TJdTL1-aN-txfh5nxN5w/view) | 3,692 | `9bf001d81fe2ba262bfeb7c8fe2749179a77a89fca53a38c432beae5c09df8dd` | Initial Testing |
| S02 | [Other2.py](https://drive.google.com/file/d/1edMfehXU66fbSfncZoL4Ni6ynvlnSgaC/view) | 2,446 | `b011aa6d65d866acd949d52a57674148d6ce1be905c732d2d091d9b568d71a6e` | Initial Testing |
| S03 | [PrimeSetTestOpusVersion.py](https://drive.google.com/file/d/1GDRz-ZHo-Cdicafog6aIwVbv8jqSpOEr/view) | 2,235 | `042dc4bb0679870b2eef6255088db3e357ada5c4b8a9a7ca63859aa022bbaf97` | Initial Testing |
| S04 | [NewPrimeSetTest.py](https://drive.google.com/file/d/1Q3Xir0D4AFc3r5d6Vpe-LD5L6bhKpgii/view) | 3,705 | `995afc588f7a310bf8d2426c8e9880ba87d887c9baeeabc1778358c986274b0f` | Initial Testing |
| S05 | [Advs-FeedBack.txt](https://drive.google.com/file/d/1HrfRljWzKgcImtP1cLrvWV2382b_9pXD/view) | 8,897 | `3899f6c4b8cf7accc5ad90aadcae62606d94916e3932213c8a083fb6ece3b1e2` | Initial Testing/chatlogs2 |
| S06 | [Advs-FeedBack-2.txt](https://drive.google.com/file/d/1HSl18Qh8UVPFUFrtQt4h7YkByF8dmg2t/view) | 21,385 | `d2a1d351da48c97f10c4cb48c4a19ff71da641be4b44341dc752bc59aaae1a92` | Initial Testing/chatlogs2 |
| S07 | [Chat Logs.zip](https://drive.google.com/file/d/17F8yInfPifNMoCyTD6JVCTNaqHc9K94K/view) | 1,053,946 | `39efb1b5ccc2e98b843b2d8814981e5169011243a06a05cd7454bfcfcb58fbb7` | Initial Testing |
| S08 | [Chat Logs_zip.txt](https://drive.google.com/file/d/1H6ZUdjUEG4DVXN1CRPJbCM2YvsiLflL5/view) | 1,053,946 | `39efb1b5ccc2e98b843b2d8814981e5169011243a06a05cd7454bfcfcb58fbb7` | Initial Testing |
| S09 | [chatlogs2.zip](https://drive.google.com/file/d/1d_LQmTUKrDjBGH9C0RMtNamVHwFPFL8r/view) | 461,993 | `9afa17f83a340991b77f60c709f4c9dd82ae4586c76a2886d6af68ed9663a957` | Initial Testing |

The `Chat Logs_zip.txt` file is a second byte-identical copy of `Chat Logs.zip`. Both aliases are retained because the original Drive locations are distinct. The ZIPs have been read and indexed without modifying their members.

### Selected embedded member custody

| Ref | Original ZIP path | Bytes | SHA-256 |
|---|---|---:|---|
| Z01 | `Chat Logs/2/2/Code review for redundant calculations.md` | 5,211 | `ea6ec56e0b9852fceebc7358a9a623f3a393f4ef27b0f5f80e60ab8f1798c6f6` |
| Z02 | `Chat Logs/2/2/Code review for redundant calculations (1).md` | 5,186 | `85fca3ffadc421df79cf9dd47b0a0b5d5c5a8b6c8cbdc27d471f3aab154372f2` |
| Z03 | `Chat Logs/2/2/Code review for redundant calculations (6).md` | 7,027 | `626fb7cd03b143ed502ab11cafbf4bc5d6b1c16e83f0fa97999a34e52a6f67c2` |
| Z04 | `Chat Logs/2/2/Code review for redundant calculations (10).md` | 16,497 | `be6b9a4417aa7a3f576bb8e8bd8c6117c571019733b2d8aadbc40c5587c3da3c` |
| Z05 | `Chat Logs/2/2/Code review for redundant calculations (12).md` | 8,480 | `a3293d88f781c31b688b35c9d7133f2125b19d43d545d50e7a9c40f0cf5f4619` |
| Z06 | `Chat Logs/2/2/Code review for redundant calculations (17).md` | 5,411 | `d8713f505cdecdc7a860487e49f056315ff495ecb9f176e0883e72369538eb4c` |
| Z07 | `Chat Logs/2/2/Code review for redundant calculations (20).md` | 10,373 | `fb9a4d2d219936f52381edd58c126b50152eec4af637012a440d874daa6aeb90` |
| Z08 | `Chat Logs/2/2/Code review for redundant calculations (23).md` | 21,593 | `c39bb960c3d15366b7b72de0361b7c90b81336ff1fd0b987d714101609bac213` |
| Z09 | `Chat Logs/2/2/Code review for redundant calculations (27).md` | 7,196 | `b927a280416203dda596c9b4dd6c3232e9062c59493f0a35f07a8b00122b8f8d` |
| Z10 | `Chat Logs/2/2/Code review for redundant calculations (30).md` | 4,239 | `622f19bc26abf0e4e2c63850ea0d4e7799c5403db0938d530318726a992c82cf` |
| Z11 | `Chat Logs/2/2/Code review for redundant calculations (35).md` | 10,426 | `7e29b248095f3f74817ccf93a169d8a4fd95f65eb68e59de9cf6e66fb03ce9d0` |
| Z12 | `Chat Logs/2/2/Code review for redundant calculations (36).md` | 39,353 | `49bd960283ed36d8e79cc194bac1b63d56afd2316d8bb85fdb83dbb9ab7fa06b` |

## 2. Audit results and reproducible numerical certificates

| Evaluation | Primary audit | Independent secondary |
|---|---:|---:|
| Source semantics, exact arithmetic and primality checks | 148,863 | 5,556,139 |

**Finite rough-sieve and actual-prime-pair split (source cutoff `floor((E/2)^(1/3))`):**

| Even target E | Cubic cutoff z | Rough survivors S | Genuine Goldbach G | Retained prime pairs J | Composite-contaminated C | Excluded prime pairs X |
|---:|---:|---:|---:|---:|---:|---:|
| 100,000 | 36 | 2,078 | 810 | 808 | 1,270 | 2 |
| 1,000,000 | 79 | 13,722 | 5,402 | 5,399 | 8,323 | 3 |
| 10,000,000 | 170 | 103,262 | 38,807 | 38,804 | 64,458 | 3 |

**Exact partition (all admissible integers, given these definitions):**

\[|G|=|S|-|C|+|X|.\]

For E=1,000,000 this is **13,722 − 8,323 + 3 = 5,402**. In particular, a small-prime raw sieve *can remove a true prime pair* when a generator equals an endpoint. Prime self-divisors must be excluded from composite obstructions or restored by the explicit X term.

**Exact pseudoprime regression:**

\[318665857834031151167461=399165290221\times798330580441.\]

The original `Other2.is_prime` accepts this composite despite its declared 12-base deterministic range. It also returns `False` for 2 and `True` for 4. The finite audit confirmed agreement on **every integer from 5 through 50,000**; this does not extend the supported proof range.

**Integer window boundary:** `0.525=21/40`, so exact integer cutoff is `N + integer_nthroot(N**21, 40)[0]`.
At `N=10**18+1`, the historical floating cutoff is **44 larger** than the integer-exact endpoint.

### Universal parity contradiction for the old shadow-diffusion bound

For even `E=4m`, `M=E/2` is even. The historical raw paired sieve always includes the prime generator 2, which eliminates every even radius. Thus at most half of the `M` radius slots can survive:

\[ S(E)\le M/2,\qquad M-S(E)\ge E/4.\]

With the source-defined `expected(E)=C₂ E/(log E)^2` and `C₂=0.66016`, the original *shadow-density* quantity obeys

\[\frac{M-S(E)}{\mathrm{expected}(E)}\ge \frac{(\log E)^2}{4C_2}>E^{-2}\qquad(E\equiv0\pmod4,\ E\ge4).\]

This is an elementary infinite-family refutation of the proposed **shadow-density** versus `E^-2` inequality, not merely a finite simulation. The later *relative-error* quantity is defined differently and is separately refuted by the computed examples.

## 3. Numbered mathematical and engineering records

### Source custody and historical lineage

#### PR-089-001 — Nine preserved Drive source objects

**Classification:** Custody. **Source refs:** S01–S09.

**Statement:** Four independent legacy programs, two adversarial reviews, and three archive objects were inspected read-only.

**Verification or boundary:** Every source has a stored Drive ID, byte size and SHA-256.

#### PR-089-002 — Full historical log ZIP integrity

**Classification:** Custody. **Source refs:** S07.

**Statement:** Chat Logs.zip contains 120 non-directory members totaling 1,996,765 uncompressed bytes.

**Verification or boundary:** Python ZIP CRC verification passes, and all 120 members have hashes.

#### PR-089-003 — Renamed ZIP is byte-identical

**Classification:** Custody. **Source refs:** S07,S08.

**Statement:** Chat Logs_zip.txt is an exact binary copy of Chat Logs.zip, not a plain-text conversation transcript.

**Verification or boundary:** Byte-for-byte comparison passes.

#### PR-089-004 — Second historical ZIP custody

**Classification:** Custody. **Source refs:** S09.

**Statement:** chatlogs2.zip has eight members and 783,189 uncompressed bytes.

**Verification or boundary:** ZIP CRC and member lengths verified.

#### PR-089-005 — Internal historical duplicates tracked

**Classification:** Custody. **Source refs:** S07.

**Statement:** The 120-member Chat Logs.zip has 117 distinct SHA-256 content hashes; three duplicate-content groups are retained as separate member locations.

**Verification or boundary:** Embedded member registry lists duplicate groups.

#### PR-089-006 — All original files immutable

**Classification:** Integrity. **Source refs:** S01–S09.

**Statement:** No original Drive source was modified; audit scripts and fixed interpretations reside in a separate batch package.

**Verification or boundary:** Analysis loads sources without rewriting any of them.

#### PR-089-007 — Embedded review lineage recoverable

**Classification:** Custody. **Source refs:** Z01–Z12.

**Statement:** Twelve historically distinct review checkpoints are identified by exact archive paths and member hashes.

**Verification or boundary:** Source register includes per-member digests.

### Mirrored prime arrays and physical pair semantics

#### PR-089-008 — Original index-reversed mirror cancels itself

**Classification:** Universal identity. **Source refs:** S01,S04,Z01.

**Statement:** If S[u]=U[N+1−u] and u=N+1−w, then S[u]=U[w]. The original matcher tests a tautology at every retained nonzero entry.

**Verification or boundary:** Pure index substitution, verified for 1,998 even targets.

#### PR-089-009 — Incorrect Goldbach interpretation of original matches

**Classification:** Counterexample. **Source refs:** S01,S04.

**Statement:** At N=11, target 12, the original matcher returns every retained prime in [1,11], including 3, 5, 7 and 11; most are not Goldbach lower endpoints for 12.

**Verification or boundary:** Actual 12=5+7 is one unordered odd-prime representation.

#### PR-089-010 — Old matcher fails to measure pair counts throughout test carrier

**Classification:** Finite verification. **Source refs:** S01,S04.

**Statement:** For all 1,998 even E=6..4000, the original matching length differs from the true unordered prime-pair count.

**Verification or boundary:** Primary audit finds 1,998 discrepancies and zero unexpected discrepancies.

#### PR-089-011 — Legacy implementation equivalence

**Classification:** Finite verification. **Source refs:** S01,S04.

**Statement:** Other1.py and NewPrimeSetTest.py return the same original, index-reversed prime-match list for each tested N.

**Verification or boundary:** 2,000-ish matched test inputs exhaust the tested target range.

#### PR-089-012 — Index-sum identity is not primality condition

**Classification:** Universal identity. **Source refs:** S01,S04.

**Statement:** The condition w+u=N+1 fixes only index reflection; it imposes no primality condition on N+1−w.

**Verification or boundary:** The N=11 witness list demonstrates the distinction.

#### PR-089-013 — Original display refers to absent S_n key

**Classification:** Source defect. **Source refs:** S01.

**Statement:** Other1.display_results accesses result["S_n"] although calculate_unit_sets returns a key named S'_n.

**Verification or boundary:** Executing the display under controlled import raises KeyError: S_n.

#### PR-089-014 — Optimized matching uses same-position reflection

**Classification:** Exact algorithm. **Source refs:** S03,Z02.

**Statement:** PrimeSetTestOpusVersion.py compares U[w] with the reversed array S[w], so it tests primality of w and N+1−w simultaneously.

**Verification or boundary:** Independent primality oracle agrees for E=6..4000.

#### PR-089-015 — Odd-prime bitwise intersection is sound in this domain

**Classification:** Exact algorithm. **Source refs:** S03.

**Statement:** Because every retained nonzero prime is odd, the bitwise AND of two retained entries is nonzero; if either entry is zero, the AND is zero.

**Verification or boundary:** Thus U & S is an exact Boolean intersection for this deliberately odd-prime masked domain.

#### PR-089-016 — Half-domain duplicate removal

**Classification:** Exact algorithm. **Source refs:** S03.

**Statement:** The optimized matcher keeps w≤(N+1)//2, retaining one orientation per symmetric unordered pair and the diagonal once.

**Verification or boundary:** Direct independent enumeration confirmed all tested pairs.

#### PR-089-017 — Source example size is not required for proof

**Classification:** Engineering. **Source refs:** S03.

**Statement:** The original optimized script executes an N=1,202,133 example at module import; the independent audit loads functions without triggering the expensive example.

**Verification or boundary:** The read-only AST loader excludes top-level invocation.

#### PR-089-018 — Physical candidate range

**Classification:** Universal identity. **Source refs:** S03.

**Statement:** For even E≥6, the odd half-carrier consists of a odd with 3≤a≤E/2; its cardinality is floor((E/2−1)/2).

**Verification or boundary:** Both optimized and independent test oracle use this identical carrier.

#### PR-089-019 — Mirrored-pair correction belongs in MUR interface

**Classification:** V69 handoff. **Source refs:** S01,S03,Z01,Z02.

**Statement:** Use S[w]=U[N+1−w] while testing U[w] and S[w], not U[w] and S[N+1−w].

**Verification or boundary:** The corrected physical carrier supports exact unordered Goldbach witness cardinality.

### Primality, precise windows, and certificate safety

#### PR-089-020 — Source twelve-base primality claim exceeds its valid range

**Classification:** Source defect. **Source refs:** S02,Z03.

**Statement:** Other2.py states its bases {2,3,5,7,11,13,17,19,23,29,31,37} deterministically certify every n<3.3×10^24. A concrete composite below that bound passes.

**Verification or boundary:** Known composite reproduced by original function and independently factored.

#### PR-089-021 — Concrete composite accepted as prime

**Classification:** Counterexample. **Source refs:** S02.

**Statement:** 318665857834031151167461 = 399165290221 × 798330580441 passes Other2.is_prime().

**Verification or boundary:** Two-factor product is exact; sympy.isprime independently returns false.

#### PR-089-022 — Source prefilter misses large-factor pseudoprime

**Classification:** Source defect. **Source refs:** S02.

**Statement:** The 60-small-prime presieve does not remove the above composite; its factors exceed every prefilter prime.

**Verification or boundary:** Each factor is >281; original function returns True.

#### PR-089-023 — Primality function misclassifies n=2

**Classification:** Source edge case. **Source refs:** S02.

**Statement:** Other2.is_prime(2) returns false; the proposed Goldbach application deliberately restricts to odd primes >2.

**Verification or boundary:** A separately recorded general-primality API defect.

#### PR-089-024 — Primality function misclassifies n=4

**Classification:** Source edge case. **Source refs:** S02.

**Statement:** Other2.is_prime(4) returns true, due to the exceptional even composite slipping through its MR path.

**Verification or boundary:** Independent sympy oracle and original method disagree at n=4.

#### PR-089-025 — Primality agreement for integers 5 to 50,000

**Classification:** Finite verification. **Source refs:** S02.

**Statement:** On every integer n from 5 through 50,000, the original test agrees with independent sympy.isprime.

**Verification or boundary:** 49,996 separate primality-oracle checks.

#### PR-089-026 — High-range witness certification cannot rely on declared threshold

**Classification:** Methodology. **Source refs:** S02.

**Statement:** Certificates must be validated by an exact primality procedure in the supported range, or a certifying primality proof, rather than the unsupported 12-base range statement.

**Verification or boundary:** Pseudoprime regression included in archive.

#### PR-089-027 — Exact window width rational power

**Classification:** Universal identity. **Source refs:** S02.

**Statement:** For exponent 0.525=21/40 and positive integer N, the exact integer width is floor(N^(21/40)), computable as integer_nthroot(N^21,40)[0].

**Verification or boundary:** Exact integer arithmetic with no floating exponent.

#### PR-089-028 — Floating window cutoff differs at 10^18+1

**Classification:** Counterexample. **Source refs:** S02.

**Statement:** For N=1,000,000,000,000,000,001, the float path yields 1,000,000,002,818,382,976, while the integer-exact endpoint is 1,000,000,002,818,382,932.

**Verification or boundary:** Difference: +44; independently checked with arbitrary-precision integers.

#### PR-089-029 — Floating cutoff agrees on four smaller sampled anchors

**Classification:** Finite verification. **Source refs:** S02.

**Statement:** The tested anchors 10^9+1, 10^12+1, 10^15+1 and 10^16+1 happened to agree with the exact integer cutoff.

**Verification or boundary:** This coincidence does not certify the floating formula generally.

#### PR-089-030 — Source first_match probe list finite

**Classification:** Implementation limit. **Source refs:** S02.

**Statement:** Other2.py probes only primes≤100,000; if a larger first witness is required, its source raises RuntimeError instead of proving no pair exists.

**Verification or boundary:** Direct source inspection; search exhaustion is distinct from a Goldbach counterexample.

#### PR-089-031 — Source sweep tests an odd-anchor grid

**Classification:** Implementation. **Source refs:** S02.

**Statement:** sweep_large forces odd N and iterates even targets N+1..floor(N+N^0.525) with step two; the upper endpoint is computed by float.

**Verification or boundary:** Arithmetic reproduced by exact vs floating endpoint comparison.

### Tensor experiment, cubic roughness, and exact correction

#### PR-089-032 — Missing explicit correct primality for endpoint two

**Classification:** V69 handoff. **Source refs:** S02.

**Statement:** For E≥6 the odd Goldbach half-carrier excludes p=2, so this edge case does not affect that precise odd-prime search, but generic primality API calls must handle 2 correctly.

**Verification or boundary:** Domain restriction recorded rather than silently ignored.

#### PR-089-033 — Historical E^-2 shadow-density hypothesis

**Classification:** Historical proposal. **Source refs:** S05,S06.

**Statement:** Advs-FeedBack.txt preserves shadow_density=(M−S)/(C₂E/log²E) and diffusion E^−2, with C₂=0.66016 in its test script.

**Verification or boundary:** Source definition independently reconstructed.

#### PR-089-034 — Original tensor survivor set is a paired rough sieve

**Classification:** Source semantics. **Source refs:** S05,S06.

**Statement:** For midpoint M=E/2 and primes p≤floor(M^(1/3)), the source marks residues R if either M−R or M+R is divisible by p.

**Verification or boundary:** The source uses raw divisibility and removes R=0.

#### PR-089-035 — Tensor full survivor count at E=10^5

**Classification:** Finite verification. **Source refs:** S05,S06.

**Statement:** For E=100,000, the source sieve leaves 2,078 offsets, of which 808 are retained prime-prime pairs and 1,270 have at least one composite endpoint; two real prime pairs are excluded.

**Verification or boundary:** Independent NumPy and bytearray implementations agree.

#### PR-089-036 — Tensor full survivor count at E=10^6

**Classification:** Finite verification. **Source refs:** S06.

**Statement:** For E=1,000,000, the source sieve leaves 13,722 offsets; 5,399 are retained prime-prime and 8,323 are composite-contaminated.

**Verification or boundary:** Two independent implementations exactly reproduce the reported 13,722.

#### PR-089-037 — Excluded E=10^6 self-divisor prime pairs

**Classification:** Finite verification. **Source refs:** S06.

**Statement:** Exactly three genuine Goldbach prime-pair offsets at E=1,000,000 are removed by raw small-prime self-divisor strikes; total Goldbach pairs = 5,402.

**Verification or boundary:** Independent full primality sieve confirms 5,402, with 5,399 retained.

#### PR-089-038 — E=10^6 fracture identity numerical certificate

**Classification:** Finite identity. **Source refs:** S06.

**Statement:** 13,722 − 8,323 + 3 = 5,402.

**Verification or boundary:** This is source-cutoff rough population minus contaminated population plus excluded prime pairs.

#### PR-089-039 — Tensor full survivor count at E=10^7

**Classification:** Finite verification. **Source refs:** S06.

**Statement:** For E=10,000,000, the sieve leaves 103,262 offsets, including 38,804 retained prime pairs and 64,458 composite-contaminated survivors; three additional true pairs were excluded.

**Verification or boundary:** Independent methods agree and yield 38,807 total true pairs.

#### PR-089-040 — Finite relative error at E=10^6

**Classification:** Finite verification. **Source refs:** S06.

**Statement:** The source computes |S−C₂E/log²E|/(C₂E/log²E)=2.967364353..., much larger than 10^−12.

**Verification or boundary:** Original source reported 2.967364; independently reproduced.

#### PR-089-041 — Finite relative error at E=10^7

**Classification:** Finite verification. **Source refs:** S06.

**Statement:** The source computes relative error 3.063673281..., much larger than 10^−14.

**Verification or boundary:** Original source reported 3.063673; independently reproduced.

#### PR-089-042 — Additional relative-error counterexample at E=10^5

**Classification:** Finite verification. **Source refs:** S05,S06.

**Statement:** E=100,000 gives relative error 3.172225018..., whereas E^−2=10^−10.

**Verification or boundary:** Fresh independently computed example.

#### PR-089-043 — Raw sieve removes prime self divisors

**Classification:** Exact correction. **Source refs:** S05,S06.

**Statement:** A lower endpoint a=p that is itself prime is removed if the sieve includes generator p; this must not be counted as composite obstruction.

**Verification or boundary:** Three excluded prime pairs at both E=10^6 and E=10^7, and two at E=10^5.

#### PR-089-044 — Universal cutoff-fracture identity

**Classification:** Universal identity. **Source refs:** S05,S06.

**Statement:** Let S be rough survivors, J their retained prime-prime subset, C=S\J the remaining composite-contaminated offsets, X the genuine prime-pair offsets excluded by the raw sieve, and G all physical Goldbach offsets. Then |G|=|S|−|C|+|X|.

**Verification or boundary:** Exact finite set partition; no density assumption.

#### PR-089-045 — Universal parity lower bound refutes source shadow diffusion

**Classification:** Universal theorem. **Source refs:** S05.

**Statement:** For every E=4m≥4, the p=2 strike removes at least half of M=E/2 offset indices, so |S|≤M/2. Consequently (M−|S|)/(C₂E/log²E)≥(log E)²/(4C₂), which exceeds E^−2 for E≥4.

**Verification or boundary:** Elementary parity counting and monotonicity, independent of prime-distribution assumptions.

#### PR-089-046 — Relative-error and shadow-density quantities must not be conflated

**Classification:** Definitions. **Source refs:** S05,S06.

**Statement:** The first reviewer defines shadow_density=(M−S)/expected, while the later reviewer uses relative_error=|S−expected|/expected. These are distinct physical statistics.

**Verification or boundary:** Both definitions preserved verbatim as formulas; no silent replacement.

### Archived research handoff and V69 integration

#### PR-089-047 — Source high-scale receipts are not reconstructed beyond 10^7

**Classification:** Scope. **Source refs:** S06.

**Statement:** The archived reviewer quotes experimental runs at E=10^8 and 10^9, but this batch independently recomputes E≤10^7.

**Verification or boundary:** Larger observations are labeled historical receipts, not newly verified runs.

#### PR-089-048 — Rough and actual prime-pair counts use different populations

**Classification:** V69 handoff. **Source refs:** S05,S06.

**Statement:** The continuous approximation, cubic rough survivor count, and true physical Goldbach count cannot be compared as interchangeable cardinalities.

**Verification or boundary:** The E=10^6 fracture accounts exactly for the population difference.

#### PR-089-049 — Archive recognizes original tautology defect

**Classification:** Source lineage. **Source refs:** Z01,Z02.

**Statement:** The earliest embedded code-review checkpoints specifically discuss how reversed-array lookups at mirrored indices collapse to the original position.

**Verification or boundary:** Their discussion matches the independent index proof.

#### PR-089-050 — Archive records independent-window motivation

**Classification:** Historical context. **Source refs:** Z03,Z04,Z05.

**Statement:** Original review versions discuss stepper implementations and short-window certification distinct from the Goldbach universal existence goal.

**Verification or boundary:** Source note revisions retained individually in the archive registry.

#### PR-089-051 — Archive records certificate recheck concerns

**Classification:** Historical context. **Source refs:** Z08,Z09.

**Statement:** Embedded certificate discussions separate direct witness checking, re-blocked checking, and historical run claims.

**Verification or boundary:** No unverified historical whole-range certificate promoted to a new proof.

#### PR-089-052 — Archive records truncation and performance pitfalls

**Classification:** Historical context. **Source refs:** Z06,Z10,Z11,Z12.

**Statement:** Later code-review revisions discuss truncated reflection windows, changed exponent runtime/cap tradeoffs, and configuration-specific scripts.

**Verification or boundary:** Preserved as engineering constraints for future certificate-generation scripts.

#### PR-089-053 — Corrected typed V69 carrier bridge

**Classification:** V69 handoff. **Source refs:** S01,S03,S05,S06.

**Statement:** Define admissible lower offsets once and map to mirrored upper endpoint, then count true prime-prime, retained rough false positives, and self-divisor losses as distinct finite sets.

**Verification or boundary:** The exact |G|=|S|−|C|+|X| identity is ready for Lean translation.

#### PR-089-054 — Suggested independent Python regression fixtures

**Classification:** Engineering. **Source refs:** S01–S06.

**Statement:** Keep E=12 mirror sample, pseudoprime 318665857834031151167461, n=2/4 primality edge cases, N=10^18+1 window, E=10^5/10^6/10^7 tensor populations.

**Verification or boundary:** All included in read-only audit scripts and result JSONs.

#### PR-089-055 — Batch089 audit scope and results

**Classification:** Audit. **Source refs:** S01–S09.

**Statement:** Primary audit checks 148,863 assertions; secondary audit checks 5,556,139 assertions; combined 5,705,002 checks, zero unexpected failures.

**Verification or boundary:** Two independent code implementations, the source registry, and ZIP CRC verification.

## 4. Connection to current V69 Tracks

| Track | Recoverable interface | Status and next task |
|---|---|---|
| A / MUR | Reversal across **same physical index**, `a+(E-a)=E` | Exact arithmetic; replace historical reversed-mirrored double lookup |
| B | Explicit rough survivor cardinality and physical restriction | Preserve self-divisor exception X and composite C on the same carrier |
| C / BC | First-owner and proper-prime obstruction population | Never mistake raw modulo hits or cubic survivors for composite-only first-owner fibers |
| F | Signed/tensor mass versus pointwise physical capacity | Retire old `E^-2` shadow-density axiom; retain finite tests only as regression data |
| Lean kernel | Finset `S`, `J`, `C`, `X`, and `G` | Prove `card_G = card_S - card_C + card_X` by disjoint finite partitions, then connect with a genuinely independent strict capacity inequality |

### Next research objective

Derive or import an independently proved **placement-sensitive** upper bound for the actual composite-capacity correction on the **same** physically admissible mirrored carrier. The exact count identities, finite checks, and old tensor-density measurements do not themselves imply positive Goldbach cardinality for every even target.

## 5. Reproduction and integrity

Package members include this report, original Drive source registry, complete embedded ZIP member registry, both independent Python audit programs, their JSON results, and a manifest with SHA-256 checksums. No source modification, Drive overwrite, GPU operation, high-memory allocation, or long-running HPC job was involved.

## 6. Scope constraints

- Goldbach odd-prime witnesses below E=10^7 were tested on the chosen small list of targets, not exhaustively across every E up to 10^7.
- The historical logs contain other high-scale and analytical claims that remain original source receipts, not newly checked executions.
- Current kernel compilation is not claimed: Lean file semantics discussed here are research handoff statements, not a fresh FiberSpace installation or all-target theorem.
- The early window scanner uses 12 Miller–Rabin prime bases that are insufficient for the claimed entire bound; source corrections are proposed but not applied to original files.

