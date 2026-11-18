# Batch 100 — Filtered CRT Multiplier Anchors and Adaptive Triple-Capacity Envelopes
**2026-10-16 | 5UP-MUR-Space / Tracks C, BC, F | independent read-only source review**

## Executive findings
The previous raw CRT triple ceiling was too loose because congruent positions could contain small-prime cofactors. Batch 100 derives an **exact multiplier-anchor formula** `d=mqr` for every endpoint with two distinct proper tail-prime hits, including those not yet removed by the small sieve. This leads to a monotone partially filtered triple bound `F_c`, which remains computable without looking up Goldbach pair outputs.

On the inherited **11,705-target** selection, only primes 3 and 5 were required to make the third-order lower bound positive. **That is not a universal rule:** a separate 61-target extension finds **four independently reconfirmed prime-5 counterexamples** between 17.9 and 19.1 million. Prime 7 restores the finite certificate on the tested extension. These are failures of the sufficient inequality, **not counterexamples to Goldbach**.

## Exact mathematical definitions and derivation
For even `E≥6`, let `z=⌈E^(1/3)⌉`, `H=⌊√(E−3)⌋`, `Q={q prime:z<q≤H}`, and `A(E)={odd a:z<a≤E/2}` with `b=E−a`. An endpoint-tail hit `(side,q)` requires `q∈Q`, `q|endpoint`, **and q<endpoint**. Each endpoint has at most two distinct tail hits. The fully filtered survivor set `S_z` contains the points of `A(E)` with no prime `p≤z` dividing either endpoint.

For `0≤c≤z` define the partially filtered `S_c` using all primes `p≤c`. Write `h_L(a)` and `h_R(a)` for the tail hit counts and `F_c(E)=Σ_(a∈S_c) binom(h_L(a)+h_R(a),3)`. The carrier inclusions imply `I₃=F_z≤F_c` and the monotonicity `F₀≥F₂≥F₃≥F₅≥⋯≥F_z`.

**Multiplier-anchor lemma.** If an endpoint `d` has two distinct tail divisors `q<r`, then `d=mqr` with `1≤m<z`. Indeed `m=d/(qr)<E/z²≤z`. Every prime factor of `m` is small (`≤z`). Conversely, such an endpoint is double-tail provided `q,r∈Q`, the endpoint is physically placed, and the divisibility hits are proper. No third distinct tail divisor can exist. The `q,r,m` triple is unique for the endpoint.

By Vandermonde’s identity with `h_L,h_R≤2`, `binom(h_L+h_R,3)=binom(h_L,2)h_R+h_L binom(h_R,2)`. Consequently `F_c` is the **exact weighted count of oriented** `d=mqr` endpoints and their complementary partners, when neither endpoint has a small-prime divisor `p≤c`. The weight of each admitted orientation is `h_tail(E−mqr)`. The midpoint diagonal counts two endpoint orientations. A fully filtered anchor has necessarily `m=1`, whereas partial filters retain `m>1` and must not drop it.

Let `T=|S_z|`, `I_j=Σ_(a∈S_z) binom(h_L+h_R,j)` and `L₂=T−I₁+I₂` (signed integer arithmetic). The exact depth-four identity gives `G=L₂−I₃+I₄`. Since `I₄≥0` and `F_c≥I₃`, **for every even E and 0≤c≤z:**

\[\boxed{G(E)\ge L_2(E)-F_c(E),\qquad L_2(E)>F_c(E)\implies G(E)>0.}\]

This is a **universal sufficient implication**, not a proved universal inequality. The lower-order moments `T,I₁,I₂` themselves are evaluated on the complete small-sieve carrier by modular divisibility, not by inserting the already known `G` into a theorem.

## Finite target results
| Partial triple ceiling | Positive margins | First positive at this depth |
|---|---:|---:|
| Proper raw `F₀` | 6,644 / 11,705 | 6,644 |
| Through prime 3 `F₃` | 10,697 / 11,705 | 4,053 |
| Through prime 5 `F₅` | 11,705 / 11,705 | 1,008 |
| Fully sieved `F_z=I₃` | 11,705 / 11,705 | not applicable |

Selected exact source-reconciled populations (L₂ computed as T−I₁+I₂):
| E | L₂ | F₀ | F₃ | F₅ | F_z | F₃ margin |
|---:|---:|---:|---:|---:|---:|---:|
| 962 | 16 | 17 | 4 | 0 | 0 | +12 |
| 10,006 | 102 | 94 | 33 | 23 | 10 | +69 |
| 99,330 | 2,467 | 1,093 | 747 | 594 | 322 | +1,720 |
| 100,000 | 913 | 1,100 | 372 | 300 | 111 | +541 |
| 200,000 | 1,624 | 2,624 | 894 | 691 | 218 | +730 |
| 500,000 | 3,496 | 6,584 | 2,249 | 1,787 | 470 | +1,247 |
| 1,000,000 | 6,328 | 15,036 | 5,107 | 4,026 | 974 | +1,221 |
| 1,500,000 | 17,492 | 19,928 | 13,589 | 10,788 | 2,449 | +3,903 |

At E=100,000, the preceding raw tagged CRT count R₃ was 1,101; properly removing one self-divisor event makes the new raw proper count F₀=1,100. Filtering through prime 3 reduces it to F₃=372; complete filtering gives I₃=111. The exact lower-order margin is L₂=913.

## Independently verified fixed-cutoff counterexamples
The extension comprises 61 targets `E=2,000,002+300,000k` through 20,000,002. It is **not** a continuous sweep. Fifty-seven of those targets have `L₂>F₅`; the remaining four fail the prime-5 bound, while all 61 satisfy `L₂>F₇`.

| E | T | G | L₂ | F₅ | L₂−F₅ | F₇ | L₂−F₇ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 17,900,002 | 119,484 | 48,183 | 55,561 | 56,710 | -1,149 | 39,922 | +15,639 |
| 18,200,002 | 120,525 | 49,156 | 56,594 | 58,553 | -1,959 | 40,991 | +15,603 |
| 18,500,002 | 122,696 | 49,838 | 57,571 | 58,442 | -871 | 40,562 | +17,009 |
| 19,100,002 | 126,481 | 50,923 | 58,684 | 60,586 | -1,902 | 42,184 | +16,500 |

**Interpretation:** each `L₂−F₅≤0` is a genuine failure of this *sufficient capacity certificate* even though the exact number of prime pairs is large and positive. This defeats the proposed universal **constant prime-5 filtration** route, while leaving adaptive filtration and other capacity arguments open.

## Independent audit and integrity accounting
| Validation path | Outcome |
|---|---|
| Primary C++ multiplier-anchor enumeration | 11,705 source targets; 33,106,373 relevant oriented anchors; 231,967,006 local checks; zero unexpected failures |
| Independent NumPy Boolean-prime-mask census | 601 targets; 3,568,520 raw physical pairs; 15,025 checks; zero unexpected failures |
| Independent conventional-SPF full-pair census | 4 large counterexamples; 18,424,474 physical pairs; 48 cross-implementation field matches |
| **Total separately instrumented checks** | **231,982,031** (primary and NumPy; raw candidate visits not added again) |

The counted primary checks are repeated elementary local invariants (seven per admitted orientation plus nineteen per target), **not** independent formal proof obligations. The independent full-pair checker also performs a conventional SPF sieve rather than using the multiplier construction. No original source file was modified, no Lean module was compiled, and no inference to the infinite Goldbach conjecture is made from these finite scans.

## V69/Lean handoff
1. Define `partialSurvivors E c`, `tailEndpointEvents E a`, and the oriented `mqrAnchor` structure. Prove `1≤m∧m<z` and uniqueness for double-hit endpoints. Model the left and right diagonal orientations distinctly.
2. Establish `tripleMoment_eq_anchorWeight E c` and the monotonicity `tripleEnvelope E (c+1)≤tripleEnvelope E c`, treating primes through cutoff via an explicit `Finset` prime filter.
3. Prove `fullTripleMoment_le_partialEnvelope E c` and the signed-capacity implication `0<L2(E)−F_c(E) → 0<G(E)` without asserting any fixed cutoff.
4. Track `c_min(E)` as a measured **finite** certificate depth, not a constant theorem. Develop a placement bound on the multiplier `m` and complementary congruences `E−mqr≡0 (mod t)` that makes `F_c` provably less than `L₂` for a suitably controlled adaptive cutoff.
5. Maintain the distinction between a finite all-source agreement and the genuine all-target analytic inequality. The strict depth-three positivity is stronger than Goldbach because `L₂−I₃=G−I₄`.

## Numbered findings and source links
#### PR-100-001 · C — Source-custody continuity
The seven original Drive CSVs match every SHA-256 digest in Batch 099’s source registry; none was modified.

#### PR-100-002 · C — Carried-forward target set
The inherited Batch 099 census contains 11,705 distinct even targets through 1,500,000; coverage above 12,000 is sampled, not exhaustive.

#### PR-100-003 · M — Unique interior carrier
At each E≥6 the half-carrier consists of odd z<a≤E/2 with partner b=E−a, z=⌈E^(1/3)⌉.

#### PR-100-004 · M — Small-prime survivor definition
S_z(E) contains carrier pairs for which no prime p≤z divides either endpoint; this is stricter than simply requiring both endpoints be odd.

#### PR-100-005 · M — Tail-prime horizon
A tail obstruction generator q is prime with z<q≤H=⌊√(E−3)⌋ and q<the endpoint it divides; the strict inequality removes prime self-strikes.

#### PR-100-006 · M — Endpoint depth bound
Three distinct tail primes dividing one endpoint would have product >z³≥E, impossible when the endpoint<E. Each endpoint has at most two distinct tail generators.

#### PR-100-007 · M — Third incidence moment decomposition
For h_L,h_R≤2, binom(h_L+h_R,3)=binom(h_L,2)h_R+h_L binom(h_R,2).

#### PR-100-008 · M — Two-hit endpoint factorization
If an endpoint d has exactly two distinct tail generators q<r, then d=mqr for an integer multiplier m≥1.

#### PR-100-009 · M — Multiplier bound
Since d<E and qr>z², 1≤m< E/z²≤z. Thus every prime factor of m is at most z.

#### PR-100-010 · M — Unique multiplier anchor
Each endpoint with two distinct tail hits determines its q, r, and m uniquely by integer factorization; the third-order census can be indexed by these anchors.

#### PR-100-011 · M — Orientation labels matter
Both a=mqr and b=mqr orientations are counted separately; at the diagonal a=b the two endpoint tags remain distinct.

#### PR-100-012 · M — Opposite-endpoint hit weight
An oriented double-tail endpoint contributes h_tail(E−mqr) to I₃ because it forms one triple with each proper tail hit on its partner.

#### PR-100-013 · M — Exact anchor-weight formula
Summing that weight over all admissible small-sieve survivor anchors equals I₃(E), including the four units contributed by a two-plus-two pair.

#### PR-100-014 · M — Partial cutoff carrier
For 0≤c≤z, S_c consists of odd physical candidates whose endpoints avoid all prime divisors p≤c. The cutoffs form nested carriers.

#### PR-100-015 · M — Partially filtered triple ceiling
F_c(E)=Σ_{a∈S_c}binom(h_L+h_R,3). Since S_z⊆S_c, I₃=F_z≤F_c.

#### PR-100-016 · M — Anchor formula survives partial filtering
For any c, F_c equals the weighted mqr anchor sum with p≤c excluded from both mqr and E−mqr. It requires no prime-pair answer as input.

#### PR-100-017 · M — Full small sieve forces m=1
An anchor satisfying all small-prime filters has m=1, because every prime factor of 1<m<z would have been removed.

#### PR-100-018 · M — Semiprime-only shortcut invalid before full sieve
A partial carrier may retain m>1, so a bound that counts only qr endpoints underestimates F_c and is not a safe upper bound.

#### PR-100-019 · F — Proper-endpoint correction
Self-divisor strikes must be excluded even before any small-prime filtering; at E=100,000 the raw CRT congruence count 1,101 decreases to the proper-event F₀=1,100.

#### PR-100-020 · M — Monotone capacity envelope
F₀≥F₂≥F₃≥F₅≥⋯≥F_z=I₃. This is a universal set-inclusion statement, not a probabilistic cancellation assumption.

#### PR-100-021 · M — Fixed lower-order modular margin
Let L₂=T−I₁+I₂ on fully filtered S_z, computed from exact modular incidences. This expression does not require the measured Goldbach count.

#### PR-100-022 · M — Universal partial-envelope certificate
G=L₂−I₃+I₄≥L₂−F_c for every c≤z. Thus L₂>F_c implies a Goldbach pair for that target.

#### PR-100-023 · M — The partial certificate remains stronger than Goldbach
At c=z, L₂−F_z=G−I₄; positivity of the third-order lower bound requires G>I₄ rather than merely G>0.

#### PR-100-024 · F — Prime 2 cutoff is redundant here
The half-carrier already contains only odd endpoints; F₂=F₀ for all audited targets.

#### PR-100-025 · F — All inherited targets reconcile
The multiplier algorithm reconstructed F_z=I₃ and L₂−I₃=G−I₄ on all 11,705 historical targets.

#### PR-100-026 · F — Full unfiltered triple ceiling succeeds in 6,644 cases
There are 6,644 inherited targets for which the stronger inequality L₂>F₀ is true.

#### PR-100-027 · F — Prime 3 fixes 4,053 more cases
Among the inherited targets, 4,053 first gain a positive partial-envelope certificate after filtering multiples of 3.

#### PR-100-028 · F — Prime 5 fixes the remaining 1,008 cases
All 1,008 remaining inherited targets first gain positivity after filtering multiples of 5.

#### PR-100-029 · F — 11,705 selected targets certified through 5
The combined result is L₂>F₅ on all 11,705 inherited targets. This is a verified finite fact, not an all-target inequality.

#### PR-100-030 · F — E=100,000 demonstrates the envelope improvement
At E=100,000 the source-derived L₂ is 913; proper F₀=1,100, F₃=372, F₅=300, and F_z=111. The prime-3 certificate margin is +541.

#### PR-100-031 · F — E=1,000,000 comparison
At E=1,000,000, L₂=6,328, F₀=15,036, F₃=5,107, F₅=4,026, F_z=974; the prime-3 margin is +1,221.

#### PR-100-032 · F — Physical prefix filtering has a large effect
At E=1,000,000, the raw proper triple count exceeds the exact I₃ by 14,062; this is the contribution excluded by the full small-prime placement constraints.

#### PR-100-033 · F — Rare high-end prime-5 misses in extended sample
Of 61 newly tested even targets between 2,000,002 and 20,000,002, 57 pass through prime 5 and four do not.

#### PR-100-034 · F — First extended prime-5 counterexample
At E=17,900,002, L₂=55,561 but F₅=56,710, so L₂−F₅=−1,149.

#### PR-100-035 · F — Second extended prime-5 counterexample
At E=18,200,002, L₂=56,594 and F₅=58,553, so the margin is −1,959.

#### PR-100-036 · F — Third extended prime-5 counterexample
At E=18,500,002, L₂=57,571 and F₅=58,442, so the margin is −871.

#### PR-100-037 · F — Fourth extended prime-5 counterexample
At E=19,100,002, L₂=58,684 and F₅=60,586, so the margin is −1,902.

#### PR-100-038 · F — Goldbach is not contradicted by those failures
The independent full physical sieve finds 48,183 actual Goldbach pairs at E=17,900,002. Negative partial-certificate margins reflect overcounting of composite triple intersections.

#### PR-100-039 · F — Prime 7 restores four failed certificates
All 61 extended targets satisfy L₂>F₇; at E=17,900,002 the verified margin is +15,639.

#### PR-100-040 · M — No fixed-cutoff theorem follows
Finite success at cutoff 5 cannot support a universal theorem; the four independently checked failures directly refute that candidate all-target statement.

#### PR-100-041 · M — Adaptive-cutoff statement
The exact envelope permits choosing c=c(E)≤z separately for each target, but to close Goldbach one still needs an independent theorem that some such c has L₂>F_c for every E.

#### PR-100-042 · C — Distinct verifier algorithm
The secondary audit uses a Boolean prime sieve and vectorized endpoint congruence tests, not the primary C++ SPF/multiplier enumeration.

#### PR-100-043 · C — Secondary sample coverage
The secondary verifier independently reconstructed 601 inherited targets and examined 3,568,520 raw physical odd candidate pairs.

#### PR-100-044 · C — Secondary matched fields
It passed 15,025 assertions, including 12,020 direct field comparisons against the multiplier census.

#### PR-100-045 · C — Independent large-target algorithm
A separate conventional SPF program enumerated complete physical half-carriers at the four high-range counterexamples; it did not use multiplier anchors.

#### PR-100-046 · C — Large independent source agreement
That independent program matched 12 recorded fields on each of four extension targets, including all moments and the failed cutoff margin.

#### PR-100-047 · C — Primary instrumentation
The multiplier census evaluated 33,106,373 nonzero oriented anchors and recorded 231,967,006 explicit elementary validation checks across 11,705 targets.

#### PR-100-048 · C — No full-range conclusion from extended sampling
The 61 high-range targets form a finite arithmetic progression plus selected counterexamples, not exhaustive verification of the interval from 2 million to 20 million.

#### PR-100-049 · H — Lean theorem targets
Formalize multiplier decomposition, endpoint-tag double-hit uniqueness, partial-filter nesting, I₃≤F_c, and the sufficient inequality L₂>F_c ⇒ G>0 before attempting any analytic upper bound.

#### PR-100-050 · H — Open placement-sensitive theorem
What remains unproved is a universal, independently justified cutoff and quantitative bound for F_c relative to L₂ on the same finite physical carrier.

#### PR-100-051 · C — Kernel verification boundary
No new Lean build or project module installation was performed; mathematical statements in the report are proofs on paper plus finite checks where specified.

### Source integrity registry
| Ref | Drive original or checkpoint | Bytes | SHA-256 |
|---|---|---:|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` |
| derived | Batch_099_Verified_Arithmetic.md | 20,365 | `d1b2fe7b34108ab75f4bb3d4073b580de87fb3a217a8ef7be2a4fbeae17074b9` |
| derived | Batch_099_Pattern_Census.csv | 942,142 | `d95173cb935d3815fbde9406ad577ca2e404cfcdd9914766a3c41857949f2850` |
| derived | Batch_098_Certificate_Samples.csv | 1,608,060 | `17ea5d8a42baccbe9238d0fdeb52a8fdc086c8879d38a182a737689d452ff218` |

**Reproducibility:** run the two separate source-preserving executables and Python audits in the archive. The included CSVs contain the full 11,705-target envelope census, the 61-target extension, and the four large full-physical-pair cross-checks. A 432 MB mixed-owner source not available through the current connector was not used or asserted reviewed.
