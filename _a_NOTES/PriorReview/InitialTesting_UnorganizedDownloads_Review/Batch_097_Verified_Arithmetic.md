# Batch 097 — Second-Moment CRT Phase Capacity and Physical-Prefix Run Limits
**2026-10-15 | 5UP-MUR-Space / V69 Tracks B–C–BC–F | Source-preserving research checkpoint**

**Scope:** seven custody-verified source originals carried forward from Batch 096, independent 99,998-target fresh census of even E=6..200,000, 49,998 original interior rows (149,994 cells) reconciled, 369 scalar/rational independently checked targets, 53 numbered findings. Neither the sources nor the receiving FiberSpace kernel were modified. **No Lean build or unconditional Goldbach theorem is claimed.**

## Executive result — a variance certificate survives a wider finite census
Batch 096 provided a universally valid sufficient inequality using the L1 physical phase error. Batch 097 derives a **second-moment (L2) sufficient inequality** from that bound and shows it holds at every even target through E=200,000. Its central research value is a precise *uniform quadratic-residue-correlation* theorem target, not an assertion that the inequality is proved for arbitrary E.

For even E≥6 set z=⌈E^(1/3)⌉, H=⌊√(E−3)⌋, Q={q prime:z<q≤H}, and let S_z(E) be the interior odd pairs (a,E−a), z<a≤E/2, with neither endpoint divisible by a prime ≤z. Put T=|S_z|. All tail incidences use **proper** divisibility q|x and q<x. For q∈Q let B_q count hits on both endpoints, B=ΣB_q, D count pairs of distinct tail prime factors on the same endpoint, SS the pairs composite at both endpoints, and G the prime-pair population.

$$\boxed{G=T-B+D+SS,\qquad e_q=B_q-\frac{2T}{q},\quad A=T\left(1-2\sum_{q\in Q}\frac1q\right).}$$

Set $V=\sum_{q\in Q}e_q^2$ and $m=|Q|$. The triangle and Cauchy–Schwarz inequalities give the **universal implication**
$$\boxed{\qquad A+D>\sqrt{mV}\quad\Longrightarrow\quad G>0.\qquad}$$
In Lean this can be stated entirely over rational numbers as $(A+D)>0$ and $(A+D)^2>mV$. The inequality can be checked by modular counts alone; establishing it for *all* even E is the independent remaining task. This step does not assume signed cancellation among q phases.

## New theorem 1 — exact two-residue proper-incidence formula
For each q∈Q define $R_{q,0}=\#\{a\in S_z:a\equiv0\pmod q\}$ and $R_{q,E}=\#\{a\in S_z:a\equiv E\pmod q\}$. As $q\mid(E-a)$ exactly when $a\equiv E\pmod q$, these are the two endpoint raw divisibility classes. When q|E, the two classes coincide but carry multiplicity **two**, as required by endpoint incidence. Since q≤H<E/2, the right endpoint cannot equal q; only the left endpoint could equal the generator. Therefore:
$$\boxed{B_q=R_{q,0}+R_{q,E}-\mathbf1_{\{q\in S_z(E)\}}.}$$
This identity is universally valid on the stated interior carrier. At E=28, z=4 and q=5, the admissible prime pair 5+23 produces a raw q=5 hit, but it is a **self-divisor**; the correction subtracts one and recovers B₅=0. The independent Python audit verified the exact root formula for every q at all 369 selected targets.

## New theorem 2 — quadratic phase-moment certificate
The precise variance is $V=\sum_{q\in Q}(B_q-2T/q)^2$. Expanding into all-rational quantities,
$$\boxed{V=\sum_q B_q^2-4T\sum_q\frac{B_q}{q}+4T^2\sum_q\frac1{q^2}.}$$
By Cauchy–Schwarz $\left(\sum_q|e_q|\right)^2\le mV$. Combining $G\ge A+D-\sum_q|e_q|$ with $A+D>\sqrt{mV}$ proves G>0. For m=0, V=0 and the condition simply reduces to T+D>0. No arithmetic Goldbach witness is inserted into A, D, B_q, or V; all are modular incidence and same-endpoint intersection counts. This is a **sufficient certificate**, not a proof that its strict hypothesis always holds.

## New theorem 3 — survivor runs yield a universal but too-loose error bound
Write the physical odd a positions as a=a₀+2j. The small-sieve survivor word f(j) is a 0–1 string; let R be its number of maximal consecutive runs of ones. As 2 is invertible modulo every tail q, each of the two raw roots occurs either ⌊L/q⌋ or ⌈L/q⌉ times in any run of length L. Thus the combined raw discrepancy is bounded by 2R, and the single possible self-divisor correction gives
$$\boxed{|e_q|\le2R+1,\quad\sum_{q\in Q}|e_q|\le m(2R+1).}$$
The bound is an unconditional elementary lemma, **but numerically weak**: $A+D>m(2R+1)$ holds at just 11 of the 99,998 finite targets. In many cases, each small-sieve survivor is isolated, making R=T. This rules out the crude run-count certificate as the next promising all-target inequality, though the run lemma is useful for testing the periodic-prefix interface.

## Exact full qW CRT balance versus incomplete physical periods
Let $W=\prod_{3\le p\le z,\ p\text{ prime}}p$, the odd small-prime wheel (parity is already fixed). The small-sieve word in $j$ is periodic modulo W. For each tail prime q>z, gcd(q,W)=1. In any qW consecutive *odd-index positions*, each admissible residue j mod W sees all q classes modulo q exactly once. Consequently, full qW blocks have raw incidence $B_q^{\mathrm{raw}}=2T/q$ **exactly**; a physical proper-divisor self-hit can subtract one globally. The remainder of a short physical carrier is not controlled by this full-period balance. Since qW is generally much longer than the physical interval, these identities alone do not prove the required bound.

## New exhaustive finite census — all even targets E=6..200,000
| Finite measurement | Independent C++ SPF census |
|---|---:|
| Even targets checked | 99,998 |
| Compensated L1 certificates positive | 99,998 |
| Second-moment Cauchy certificates positive | 99,998 |
| Uncompensated L1 certificates positive | 99,997 |
| Crude run-bound certificates positive | 11 |
| Tail prime-phase terms evaluated | 4,733,700 |
| Cumulative small-sieve survivors T | 194,990,092 |
| Cumulative incidences B | 160,599,157 |
| Cumulative same-endpoint duplicates D | 34,156,125 |
| Cumulative two-composite species SS | 19,921,969 |
| Cumulative prime-pair species G | 88,469,029 |

- The only uncompensated L1 noncertificate is E=182; its exact compensated margin is 19/11>0. A noncertificate is not a Goldbach counterexample.
- The least absolute L1 compensated margin is 0.4000000000 at E=28. The least Cauchy margin is 0.3324604315 at E=176.
- The largest observed normalized L1 budget is 0.4089244089 at E=182.
- C++ used a new linear smallest-prime-factor sieve to factor survivor endpoints, count distinct tail factors, and evaluate per-prime phases, with no reading of the Goldbach source counts. All 99,998 rows were checked against the exact incidence formula.

### Selected finite certificates
| E | T | B | D | SS | G | Ideal A | L1 | A+D−L1 | A+D−√(mV) | Run count |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 28 | 2 | 0 | 0 | 0 | 2 | 1.200 | 0.800 | 0.400 | 0.400 | 2 |
| 50 | 4 | 2 | 0 | 1 | 3 | 2.400 | 0.400 | 2.000 | 2.000 | 4 |
| 176 | 9 | 3 | 0 | 0 | 6 | 3.408 | 2.592 | 0.815 | 0.332 | 9 |
| 182 | 9 | 8 | 2 | 2 | 5 | 3.408 | 3.680 | 1.727 | 1.513 | 9 |
| 286 | 11 | 4 | 2 | 1 | 10 | 7.308 | 0.308 | 9.000 | 8.873 | 11 |
| 10,006 | 195 | 145 | 31 | 11 | 92 | 59.538 | 21.271 | 69.266 | 64.105 | 195 |
| 99,330 | 4,627 | 3,698 | 822 | 415 | 2,166 | 1,287.448 | 358.448 | 1,751.000 | 1,709.622 | 4,058 |
| 100,000 | 1,714 | 1,363 | 310 | 147 | 808 | 476.915 | 144.150 | 642.765 | 618.607 | 1,714 |
| 100,002 | 3,068 | 2,480 | 547 | 284 | 1,419 | 853.662 | 269.055 | 1,131.606 | 1,092.647 | 2,791 |
| 200,000 | 3,177 | 2,634 | 536 | 338 | 1,417 | 761.346 | 233.767 | 1,063.579 | 1,018.712 | 3,177 |

At E=99,330 the q=61 phase is +15.295... and all 50 q phases are positive. This is a specific counterexample to a hypothetical universal per-prime bound |e_q|≤10 and to any requirement that some q phases must be negative. It does not rule out a more sophisticated averaged or second-moment estimate.

## Independence, scope and reproducibility
| Audit component | Reconciled data | Result |
|---|---:|---|
| Exhaustive C++ SPF/CRT census | 99,998 even targets, 4,733,700 q-phase evaluations | All algebraic identities and L1/L2 certificates pass |
| Original source row-level comparison | 49,998 interior rows × 3 fields = 149,994 cells | No mismatches |
| Independent Python modular/rational audit | 369 selected targets, 4,797 field/identity checks | No mismatches |
| Original source custody | 7/7 SHA-256 matched | No mutation |
| Lean kernel compilation | 0 | Not performed; schematic handoff only |

The fast C++ census computes endpoint primes from a linear SPF table; independent Python constructs a prime mask and counts proper q-residue hits directly, using `fractions.Fraction` for the exact inequalities. The original source is *not* consulted by either algorithm while constructing the results. The source comparison is a separate subsequent pass. The 49,998 source rows confirm only T, G, SS, not independently the remaining extended C++ fields. Samples beyond E=100,000 have an independent Python check, but the **entire** 100,002..200,000 extension was not rerun with the Python oracle. All finite checks are distinct from a theorem to infinity.

## Lean handoff for Sol — mathematical types, schematic only
```lean
-- Intended types: finite candidate carrier Finset ℕ, prime tail Q : Finset ℕ.
-- Work in ℚ for mainTerm, phaseVariance, and normalized errors.
-- These are signatures, not an independently compiled Lean file.
def properTailHit (E q a : ℕ) : Prop := Nat.Prime q ∧ q ∣ a ∧ q < a
def residueHit (E q a : ℕ) : Prop := q ∣ a ∨ a % q = E % q

theorem tail_hits_as_two_roots (E q : ℕ) (hE : Even E)
    (hq : Nat.Prime q) (hz : cubeCeil E < q) (hH : q ≤ Nat.sqrt (E-3)) :
    endpointIncidence E q = rootZeroCount E q + rootECount E q - selfHit E q := by
  ...

theorem phase_variance_certificate (E : ℕ) (hE : Even E)
    (hpos : 0 < mainTerm E + secondOverlap E)
    (hsq : (tailPrimes E).card * phaseVariance E <
       (mainTerm E + secondOverlap E)^2) :
    0 < goldbachPairCount E := by
  -- use Cauchy-Schwarz, exact T-B+D+SS and cast to ℚ
  ...
```
The two-root *count* must retain multiplicity when q|E; the Boolean predicate `residueHit` is only a set membership illustration and **cannot** replace two endpoint incidences. In actual Lean, build count expressions with signed integer or rational subtraction (not truncated natural subtraction). The `...` placeholders explicitly mean the lemma is unimplemented and uncompiled.

### Uniform all-target task isolated by this batch
For **every** even E≥6 prove $A(E)+D(E)>0$ and $|Q(E)|V(E)<[A(E)+D(E)]^2$. Neither statement follows merely from 99,998 positive computations or prime-reciprocal asymptotics. The more promising route is a quadratic-correlation estimate for the physically truncated q-by-q residue indicators, potentially including source-specific phase transfers and same-endpoint owner overlap as a compensating term. A bound on the full primorial period cannot replace a bound on this physical prefix. A failure of the *sufficient* inequality would not disprove Goldbach.

## Source registry — originals remain read-only
| Ref | Drive original | Bytes | SHA-256 | Use in Batch 097 |
|---|---|---:|---|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | custody hash / lineage only; not newly row-audited |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | custody hash / lineage only; not newly row-audited |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | independent cell-level comparison |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | custody hash / lineage only; not newly row-audited |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` | custody hash / lineage only; not newly row-audited |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` | custody hash / lineage only; not newly row-audited |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | custody hash / lineage only; not newly row-audited |

Contextual handoff: [Batch 096 report](https://drive.google.com/file/d/1NMETHGlfqzKQbkCdG1OFDoiS1glnpjSv/view). This is not an eighth original source and is not included among the seven source hashes.

## Numbered findings and evidence classifications
**Evidence:** S=direct original source/custody; M=derived universal arithmetic lemma; F=finite numerical verification; R=research/formalization recommendation, not established fact.
#### PR-097-001 · S
The seven carried-forward source originals retain the byte sizes and SHA-256 hashes recorded in Batch 096. **Basis:** S01–S07, SHA registry.

#### PR-097-002 · S
Only S03 was newly compared row-by-row; S01/S02/S04–S07 are custody/lineage checks. **Basis:** S03; audit manifest.

#### PR-097-003 · S
The source cube-depth table includes both total and interior carriers; only interior rows are used in the new comparisons. **Basis:** S03, domain column.

#### PR-097-004 · M
The interior odd half-carrier is a=z+1 or the next odd value through floor(E/2), with b=E−a. **Basis:** Physical-carrier definition.

#### PR-097-005 · M
The integer cutoff z is the least integer with z³≥E, avoiding floating cube-root rounding. **Basis:** Integer-cubeceil definition.

#### PR-097-006 · M
The tail horizon H=floor(sqrt(E−3)) is sufficient for proper composite endpoints b≤E−3. **Basis:** Least-prime-factor bound.

#### PR-097-007 · M
Small-prime sieving uses primes ≤z and preserves pairs only when neither endpoint is divisible by such primes. **Basis:** S_z definition.

#### PR-097-008 · M
On this interior carrier both endpoints exceed z, so a small-prime divisor is automatically proper. **Basis:** a>z; b≥a.

#### PR-097-009 · M
For a tail q>z, paired divisibility conditions reduce to the two residue classes a≡0 and a≡E (mod q). **Basis:** b=E−a.

#### PR-097-010 · M
If q|E, the two roots coincide and must be counted with multiplicity two for endpoint incidence. **Basis:** CRT root collapse.

#### PR-097-011 · M
For any q≤H, q itself cannot be the right endpoint b≥E/2; possible self-divisor exclusion occurs only on the left. **Basis:** H<E/2 for E≥6.

#### PR-097-012 · M
The exact proper-hit correction is B_q=R_{q,0}+R_{q,E}−1_{q∈S_z}. **Basis:** Two-root counting identity.

#### PR-097-013 · F
At E=28, q=5 produces a raw self-hit on 5+23 that is correctly removed by the left self-divisor correction. **Basis:** Direct modulus; E28.

#### PR-097-014 · M
Endpoint incidence B=Σ_q B_q can be computed by modular residues without consulting measured prime-pair G. **Basis:** Tail census definition.

#### PR-097-015 · M
After small-prime sieving, each composite endpoint has at least one tail prime divisor q≤H. **Basis:** LPF bound.

#### PR-097-016 · M
After small-prime sieving, each composite endpoint has at most two distinct tail-prime factors. **Basis:** (z+1)^3>E.

#### PR-097-017 · M
D counts unordered pairs of distinct tail-prime hits on the same endpoint, with no third-order distinct-hit term. **Basis:** Depth-two LPF structure.

#### PR-097-018 · M
SS counts pairs with at least one tail-prime proper hit on both endpoints. **Basis:** Bilateral species definition.

#### PR-097-019 · M
The exact species-incidence identity is G=T−B+D+SS. **Basis:** Inclusion-exclusion, depth two.

#### PR-097-020 · M
The raw lower bound G≥T−B+D follows from nonnegative SS. **Basis:** Exact incidence identity.

#### PR-097-021 · M
For each q, e_q=B_q−2T/q measures physical residue frequency discrepancy relative to its uniform q average. **Basis:** Rational phase definition.

#### PR-097-022 · M
The main term A=T−2TΣ_{q∈Q}1/q and signed discrepancy satisfy T−B=A−Σ_q e_q. **Basis:** Algebra.

#### PR-097-023 · M
The compensated L1 lower bound G≥A+D−Σ_q|e_q| is universally valid for the defined carrier. **Basis:** Triangle inequality.

#### PR-097-024 · M
The phase variance V=Σ_q e_q² is nonnegative and can be expanded exactly into B_q² and reciprocal terms. **Basis:** Finite sum expansion.

#### PR-097-025 · M
Cauchy–Schwarz gives Σ_q|e_q|≤sqrt(|Q| V). **Basis:** Cauchy–Schwarz.

#### PR-097-026 · M
The second-moment sufficient certificate A+D>sqrt(|Q| V) implies G>0. **Basis:** Cauchy bound and G lower bound.

#### PR-097-027 · M
An exact squared certificate is A+D>0 and (A+D)²>|Q|V; it avoids a square root in Lean. **Basis:** Nonnegative rational comparison.

#### PR-097-028 · M
The variance V is constructed from modular tail incidences and need not use G in its definition. **Basis:** Residue/variance definitions.

#### PR-097-029 · M
For each maximal consecutive odd-index survivor run, each fixed q residue count differs from run length/q by less than one. **Basis:** Division algorithm.

#### PR-097-030 · M
If R is the number of survivor runs, |e_q|≤2R+1; the +1 handles the proper self-divisor correction. **Basis:** Two residue roots, run partition.

#### PR-097-031 · M
The summed run-bound is L1≤|Q|(2R+1), valid but not guaranteed to be useful. **Basis:** Triangle inequality over q.

#### PR-097-032 · M
For odd wheel W=∏_{3≤p≤z}p, the small-sieve mask is periodic in the odd-index variable modulo W. **Basis:** CRT and 2 invertible mod odd primes.

#### PR-097-033 · M
For q>z, gcd(q,W)=1, so any complete qW block has exactly uniform raw q-root hit density 2/q. **Basis:** CRT period transfer.

#### PR-097-034 · M
Proper self-divisor corrections can modify the raw full-period q equality by at most one on this physical carrier. **Basis:** Tail endpoint q uniqueness.

#### PR-097-035 · M
Full qW period balance does not control a truncated physical prefix when the wheel is larger than the carrier. **Basis:** Interval decomposition; no uniform bound inferred.

#### PR-097-036 · F
Exhaustive fresh SPF audit examined every even E from 6 through 200000, exactly 99998 targets. **Basis:** Primary C++ audit.

#### PR-097-037 · F
The compensated L1 phase certificate is positive on all 99998 finite targets. **Basis:** Primary C++ audit.

#### PR-097-038 · F
The Cauchy second-moment phase certificate is positive on all 99998 finite targets. **Basis:** Primary C++ audit.

#### PR-097-039 · F
The uncompensated A>L1 inequality fails only at E=182 in the tested range. **Basis:** Primary C++ audit.

#### PR-097-040 · F
The crude run-bound certificate succeeds on just 11/99998 tested targets. **Basis:** Primary C++ audit.

#### PR-097-041 · F
The least positive compensated L1 margin over the tested range is 0.4 at E=28. **Basis:** Primary C++ audit extrema.

#### PR-097-042 · F
The least positive second-moment Cauchy margin is approximately 0.3324604315 at E=176. **Basis:** Primary C++ audit extrema.

#### PR-097-043 · F
The maximum observed normalized L1 error L1/T is about 0.4089244089 at E=182. **Basis:** Primary C++ audit extrema.

#### PR-097-044 · F
At E=99330 all 50 nonzero tail q-phase errors have positive sign; sign cancellation cannot be universally assumed. **Basis:** New modular profile / B096.

#### PR-097-045 · F
At E=99330 the q=61 phase error is about +15.295, refuting a blanket per-prime error ceiling of 10. **Basis:** Direct independent residue census.

#### PR-097-046 · F
All 49998 interior source targets through E=100000 match the fresh T, G and SS populations, for 149994 matched cells. **Basis:** S03 versus primary ledger.

#### PR-097-047 · F
An independent Python residue counter validated 369 selected targets and 4797 scalar field/identity checks. **Basis:** Independent Python audit.

#### PR-097-048 · F
The independent Python audit used exact Fraction arithmetic for L1, variance and sufficient inequalities. **Basis:** Independent Python audit.

#### PR-097-049 · F
The full source ledger through E=100000 and the fresh E=100002..200000 extension are not asserted to be a Lean proof. **Basis:** Audit scopes.

#### PR-097-050 · R
To promote this finite result, prove a universal bound |Q|V<(A+D)² with A+D>0, independently of a prime-pair count. **Basis:** V69 BC/F theorem target.

#### PR-097-051 · R
A candidate strategy is to bound quadratic correlations of the two q-residue indicator functions on the z-wheel-truncated physical prefix. **Basis:** CRT/Fourier development proposal.

#### PR-097-052 · R
Use the explicit self-prime correction and q|E collapsed-root multiplicity as Lean regression lemmas. **Basis:** Lean regression handoff.

#### PR-097-053 · R
Keep full-period cancellation and observed finite second moments separate from a uniform physical-prefix theorem. **Basis:** All-target scope boundary.
