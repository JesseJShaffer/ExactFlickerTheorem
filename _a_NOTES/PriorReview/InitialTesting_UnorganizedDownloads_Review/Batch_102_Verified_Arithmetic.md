# Batch 102 — Multiplier-Anchor Occupancy, CRT Physical Prefixes, and Weighted Excess

**Project:** 5UP-MUR-Space / V69 Goldbach capacity. **Date:** 2026-10-16. **Status:** Completed exact finite analysis and mathematical decomposition; **no unconditional all-even closure proved**. All source Drive objects remain unchanged. Derived files are new and versioned.

## Executive findings

Batch 101 proved that the compensated high-hit envelope `C_c=F3_c−F4_c` provides `G≥L2−C_c`, but fixed cutoff 5 eventually ceases to be a successful sufficient certificate in the stress sample. Batch 102 isolates where the excess `C_c−C_z` originates, derives a **physical-prefix modular placement rule for anchor multipliers**, and separates exceptional target-resonant hits from ordinary one-time external-tail CRT crossings.

The central new mechanism is **not an asserted asymptotic density theorem**. For each anchor `d=mqr`, every external tail prime `s>z` has at most one potential multiplier `m<z`; a fourth-order collision between two external tails requires their actual residues to agree at that one small integer. These exact facts may allow tighter CRT occupancy estimates than full-period averages, but by themselves do not establish a universal positive margin.

## Definitions and exact theorems

Fix even `E≥6`, `z=⌈E^(1/3)⌉`, `H=⌊√(E−3)⌋`, `Q={q prime:z<q≤H}` and `A={a odd:z<a≤E/2}`. Set `b=E−a`. For endpoint `d`, count only **distinct proper** tail-prime incidences `q∈Q`, `q|d`, `q<d`, and let `u(a),v(a)≤2` be the two endpoint depths. For `0≤c≤z`, `S_c` keeps candidates with both endpoints free of primes `p≤c`. On full `S_z`, set `T=|S_z|`, `I_j=Σ choose(u+v,j)`, `L2=T−I1+I2`, and define `G` as prime/prime pairs **within this restricted carrier**.

For `u,v≤2`, Vandermonde yields

\[
\binom{u+v}{3}=\binom{u}{2}v+u\binom{v}{2},\qquad
\binom{u+v}{4}=\binom{u}{2}\binom{v}{2}.
\]

Consequently, **on every partially filtered carrier**,

\[
\boxed{C_c=\sum_{a\in S_c}\left[\binom{u}{2}v+u\binom{v}{2}-\binom{u}{2}\binom{v}{2}\right]}
\]

and since `h=u+v≤4`, `C_c=N3(S_c)+3N4(S_c)`. The exact full-carrier identity and excess are

\[
\boxed{G=L2-C_z,\qquad L2-C_c=G-(C_c-C_z)},\qquad
\boxed{C_c-C_z=N3(S_c\setminus S_z)+3N4(S_c\setminus S_z)}.
\]

Here `G>0` guarantees a Goldbach partition. Its converse is **not** being claimed for all Goldbach representations: the carrier excludes pairs whose smaller prime lies at or below `z`. The existential statement `∃c≤z, L2>C_c` is equivalent to `G>0` on this carrier and cannot be used as the independent universal proof.

### Exact multiplier-anchor and CRT residue rules

Every endpoint with two distinct tail primes is uniquely `d=mqr`, `z<q<r≤H`, `1≤m<z`. The multiplier is automatically **odd** on the physical odd/odd carrier. For each cutoff prime `p≤c`, because `p∤qr` the pair `(d,t)` with `t=E−mqr` survives if and only if

\[
\boxed{m\not\equiv0\pmod p,\quad m\not\equiv E(qr)^{-1}\pmod p.}
\]

When `p|E` the two residues coincide (exactly `p−1` allowed); otherwise they differ (`p−2` allowed). Over an entire period `W_c=∏_{p≤c}p`, the permitted residue count is the product of these local numbers, but the actual range `m<z` is a **short physical prefix** and cannot be replaced by its full-wheel average without a rigorously bounded discrepancy.

For an opposite tail prime `s∈Q\{q,r}`,

\[
\boxed{s\mid(E-mqr)\quad\Longleftrightarrow\quad m\equiv E(qr)^{-1}\pmod s.}
\]

Because `1≤m<z<s`, a fixed external `s` can strike the ordered anchor family `(q,r)` **at most once**. For `s=q` or `s=r`, divisibility instead reduces to `s|E` and may persist through all allowed multipliers. Every hit must additionally pass the properness guard `s<t=E−mqr`.

For two distinct **external** tail primes `s,t`, simultaneous hits on one multiplier exist only if their least nonnegative residues are equal to the *same integer* `m<z`. The three possibilities for an opposite two-hit endpoint are therefore external/external coincidence, forced/external coincidence, and forced/forced resonance. These are algebraically disjoint by the number of tail primes shared across the endpoints.

The oriented `d=mqr` summation weighted by the opposite endpoint tail depth yields `F3_c`. The same oriented summation weighted by `1_{opposite-depth=2}` equals `2F4_c`, **including the diagonal twice**. Thus fourth-order compensation arises from exact two-sided anchor incidence, not an inferred density correction.

### Disjoint contamination partitions

A three-hit extra pair in `S_c\S_z` has a unique double-tail endpoint, with multiplier `m<z`, and a one-tail opposite endpoint. It is excluded at cutoff `z` because `(A)` the anchor multiplier is nonunit (`m>1`), `(B)` the opposite endpoint has a small prime divisor `≤z`, or `(AB)` both. These three disjoint bins are tabulated for every target/cutoff. A four-hit extra pair has double-tail multipliers on **both** endpoints; its three disjoint bins are lower nonunit only, upper nonunit only, and both. A four-hit candidate with two full-sieve surviving endpoints has both multipliers equal to one.

For any cutoffs `c≤d≤z`, the exact gain from increasing the cutoff is

\[
\boxed{C_c-C_d=N3(S_c\setminus S_d)+3N4(S_c\setminus S_d)\ge0.}
\]

Thus the margin increases by precisely `C_c−C_d`, regardless of unknown all-target prime statistics. Because both endpoints are odd, cutoff 2 is exactly redundant with cutoff 0.

## Reproducible numerical study

The new C++ direct physical-carrier scanner independently computes `T,I1,I2,I3,I4,L2` without reading the prime-pair count `G` into the formula. `G` is separately counted using SPF primality and checked against `L2−Cz`. It also counts weighted-excess bins, third-hit resonant/external categories and fourth-hit common-prime classes. C++ and independent Python CRT-phase code use different implementations. `b102_ledger_audit.py` reconciles results with the actual copied Batch 101 datasets and 24 independent phase/cutoff cases.

| Audit item | Result |
|---|---:|
| Selected even targets | 27 |
| Target/cutoff rows | 270 |
| Physical half-carrier visits | 271,795,948 |
| C++ local arithmetic check increments | 1,087,183,792 |
| Independent tail-prime phase checks | 164,805 |
| Independent small-prime phase checks | 20,916 |
| Python ledger comparison assertions | 3,029 |
| Unexpected audit failures | 0 |

**Validation scale qualification:** arithmetic check increments include repeated elementary checks and are *not* 1 billion separate formal proofs. Peak RSS and elapsed time are from the local C++ run log (~347 MB; ~26 s), not a guaranteed hardware performance forecast. No Lean compilation was performed.

### Historical stress targets, exact weighted excess

| E | G | L2 | Cz | X5=C5−Cz | M5=L2−C5 | X7=C7−Cz | M7=L2−C7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 20,000,002 | 59,008 | 67,682 | 8,674 | 46,362 | 12,646 | 29,834 | 29,174 |
| 23,000,002 | 59,918 | 68,959 | 9,041 | 53,174 | 6,744 | 34,783 | 25,135 |
| 26,000,002 | 81,784 | 94,005 | 12,221 | 60,057 | 21,727 | 48,507 | 33,277 |
| 29,000,002 | 73,311 | 84,249 | 10,938 | 70,860 | 2,451 | 46,594 | 26,717 |
| 32,000,002 | 81,538 | 93,607 | 12,069 | 77,260 | 4,278 | 50,671 | 30,867 |
| 35,000,002 | 90,575 | 104,251 | 13,676 | 86,845 | 3,730 | 56,944 | 33,631 |
| 38,000,002 | 97,685 | 112,416 | 14,731 | 93,725 | 3,960 | 61,669 | 36,016 |
| 41,000,002 | 99,732 | 115,288 | 15,556 | 105,834 | -6,102 | 69,625 | 30,107 |
| 44,000,002 | 105,922 | 121,641 | 15,719 | 108,945 | -3,023 | 71,996 | 33,926 |
| 47,000,002 | 144,064 | 165,458 | 21,394 | 113,021 | 31,043 | 92,137 | 51,927 |
| 50,000,002 | 134,112 | 154,134 | 20,022 | 124,534 | 9,578 | 81,707 | 52,405 |
| 53,000,002 | 138,883 | 159,453 | 20,570 | 132,456 | 6,427 | 86,940 | 51,943 |
| 56,000,002 | 131,460 | 150,480 | 19,020 | 141,701 | -10,241 | 94,105 | 37,355 |
| 59,000,002 | 137,685 | 157,988 | 20,303 | 147,269 | -9,584 | 97,713 | 39,972 |
| 62,000,002 | 152,285 | 174,768 | 22,483 | 157,439 | -5,154 | 104,124 | 48,161 |
| 65,000,002 | 149,510 | 171,256 | 21,746 | 163,142 | -13,632 | 108,223 | 41,287 |
| 68,000,002 | 187,151 | 214,341 | 27,190 | 166,687 | 20,464 | 136,556 | 50,595 |
| 71,000,002 | 161,841 | 185,385 | 23,544 | 182,616 | -20,775 | 121,443 | 40,398 |
| 74,000,002 | 168,348 | 193,054 | 24,706 | 188,919 | -20,571 | 125,879 | 42,469 |
| 77,000,002 | 173,698 | 199,079 | 25,381 | 197,680 | -23,982 | 131,464 | 42,234 |
| 80,000,002 | 183,142 | 209,958 | 26,816 | 205,019 | -21,877 | 136,587 | 46,555 |

All 21 have positive cutoff-7 margins. Ten have nonpositive cutoff-5 margins. They are **selected arithmetic progressions**, not a contiguous all-even-range theorem.

### Direct profiles at the decisive failures

- **E=41,000,002**: full-carrier `G=99,732`, `L2=115,288`, `Cz=15,556`. At cutoff 5, `extra_h3=66,309` and `extra_h4=13,175`, yielding weighted excess `105,834` and margin `-6,102`. After filtering prime 7, margin `+30,107`. The three h3 contamination bins are `22,332/13,291/30,686` (anchor-only / opposite-only / both).
- **E=77,000,002**: full-carrier `G=173,698`, `L2=199,079`, `Cz=25,381`. At cutoff 5, `extra_h3=125,227` and `extra_h4=24,151`, yielding weighted excess `197,680` and margin `-23,982`. After filtering prime 7, margin `+42,234`. The three h3 contamination bins are `42,039/23,689/59,499` (anchor-only / opposite-only / both).
- **E=80,000,002**: full-carrier `G=183,142`, `L2=209,958`, `Cz=26,816`. At cutoff 5, `extra_h3=129,425` and `extra_h4=25,198`, yielding weighted excess `205,019` and margin `-21,877`. After filtering prime 7, margin `+46,555`. The three h3 contamination bins are `43,816/24,100/61,509` (anchor-only / opposite-only / both).

**Cross-check correction:** the user-pasted Batch 101 message listed the cutoff-7 margin at E=77,000,002 as +42,469, while both the original archived Batch 101 stress/anchor CSVs and the independent new direct scan give **+42,234**. The original source is retained; this is a reporting clarification, not a source edit.

### Aggregated resonance vs external placement (21 stress targets)

| Cutoff | All h3: resonant / external | All h4: shared 0 / 1 / 2 | Extra h3 | Extra h4 | Weighted excess |
|---:|---:|---:|---:|---:|---:|
| 5 | 4,541 / 2,001,313 | 332,941 / 1,555 / 1 | 1,656,588 | 322,319 | 2,623,545 |
| 7 | 3,249 / 1,462,649 | 234,720 / 1,080 / 1 | 1,116,632 | 223,623 | 1,787,501 |

For cutoff 5, the extra h3 bins sum to `542,744+315,631+798,213=1,656,588`, and the extra h4 bins sum to `20,357+161,404+140,558=322,319`. Hence the weighted excess is exactly `1,656,588+3·322,319=2,623,545`. These observations demonstrate that **opposite-endpoint contamination must remain in any uniform estimate**; bounding only the anchor multiplier m>1 would miss genuine false-positive capacity.

## What is and is not closed

The mathematics of the anchor splitting, small-modulus phase, unique external-root placement, fourth-order coincidence, and weighted-excess classification is exact for all admissible E. The accompanying numerical surveys are finite and independently validated. **No unconditional analytic inequality `L2(E)>C_{c(E)}(E)` was proved for every sufficiently large E**; nor did this batch produce a finite-complement certificate to infinity. The target must now be an independent bound on the *physically placed* CRT occupancy, not a statement that a good cutoff exists or an inference from the 21 positive cutoff-7 stress results.

## 50 numbered findings — mathematical, finite, custody, and handoff

#### PR-102-001 · P — Source provenance
Batch 101 mathematical report and the 28-member reproducibility archive were retrieved read-only from their original Drive objects; this batch carries a byte-exact local copy of the archive.

#### PR-102-002 · P — Historical custody distinction
The seven source-dataset sizes and SHA-256 values are inherited from the Batch 101 registry, not revalidated against the seven original large Drive objects during Batch 102.

#### PR-102-003 · M — Same physical carrier
For even E≥6 use z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and odd z<a≤E/2 with b=E−a; all Batch 102 carrier counts use these bounds.

#### PR-102-004 · M — Tail generators
Q is the set of primes z<q≤H; a tagged proper tail hit of endpoint d additionally requires q|d and q<d.

#### PR-102-005 · M — Per-endpoint depth
Each endpoint d<E admits at most two distinct proper tail prime factors, because any three would multiply to >z³≥E.

#### PR-102-006 · M — Joint depth
With u and v the two endpoint tail depths, 0≤u,v≤2 and total h=u+v≤4.

#### PR-102-007 · M — Compensated coefficient
For h=0,1,2,3,4 the weight choose(h,3)−choose(h,4) is 0,0,0,1,3.

#### PR-102-008 · M — Full-carrier exact identity
On S_z, G=L2−Cz, with L2=T−I1+I2 and Cz=I3−I4=N3(Sz)+3N4(Sz).

#### PR-102-009 · M — Weighted excess
For 0≤c≤z, Cc−Cz=N3(Sc\Sz)+3N4(Sc\Sz), an exact nonnegative partial-filter surplus.

#### PR-102-010 · M — Third-hit pattern
An h=3 candidate has tail depths (u,v)=(2,1) or (1,2), uniquely identifying its two-tail anchor endpoint.

#### PR-102-011 · M — Fourth-hit pattern
An h=4 candidate has tail depths (u,v)=(2,2), including diagonal endpoints when a=b.

#### PR-102-012 · M — Vandermonde decomposition
For u,v≤2, choose(u+v,3)=choose(u,2)v+u choose(v,2).

#### PR-102-013 · M — Fourth-order decomposition
For u,v≤2, choose(u+v,4)=choose(u,2)choose(v,2); the fourth moment is the exact overlap correction to oriented triple hits.

#### PR-102-014 · M — Two-tail anchor uniqueness
Every endpoint with two distinct tail factors has a unique ordered factorization d=mqr with z<q<r≤H and integral m≥1.

#### PR-102-015 · M — Physical multiplier prefix
For a two-tail anchor m<z, because mqr=d<E and qr>z² while E≤z³.

#### PR-102-016 · M — Full-filter residual multiplier
If d=mqr survives all primes ≤z then m=1; conversely at a partial cutoff c<z, residual m>1 may survive.

#### PR-102-017 · M — Partial multiplier roughness
For d=mqr and p≤c≤z, p does not divide qr; survival of the anchor endpoint against p is equivalent to p∤m.

#### PR-102-018 · M — Two-source h3 contamination
An extra h=3 candidate is excluded at full cutoff because the anchor multiplier m>1, or the opposite endpoint has a prime divisor ≤z, or both; these alternatives form a disjoint three-way partition.

#### PR-102-019 · M — Two-multiplier h4 contamination
An extra h=4 candidate has at least one endpoint multiplier >1; lower only, upper only, and both yield a disjoint three-way partition.

#### PR-102-020 · M — Shared tail implies target resonance
If a tail prime divides both a and b=E−a then it divides E; therefore every shared-tail h3/h4 incidence is a target-divisor resonance.

#### PR-102-021 · M — Oriented triple weight
Summing the opposite endpoint tail depth over all oriented double-tail anchors equals F3_c exactly, including two orientations at a four-hit diagonal.

#### PR-102-022 · M — Fourth correction is half-oriented
The number of oriented double-tail anchors whose opposite endpoint has depth two is 2F4_c, so Cc equals the oriented triple count minus half that oriented fourth count.

#### PR-102-023 · M — Small-prime anchor CRT phase
For p≤c≤z, filtering both d=mqr and E−d is exactly m≠0 and m≠E(qr)^(-1) modulo p.

#### PR-102-024 · M — Resonant small-prime merger
If p|E, the two forbidden small-prime residues coincide, leaving p−1 allowed residues; otherwise p−2 are allowed.

#### PR-102-025 · M — Finite wheel residue cardinality
For Wc=product of primes p≤c, the small-sieve permitted residue count per full period is the product of (p−1 if p|E else p−2).

#### PR-102-026 · M — Physical-prefix warning
The full-period CRT fraction does not determine the number of allowed multipliers in any particular m<z interval; exact residue placement is needed.

#### PR-102-027 · M — External tail congruence
For external tail s∈Q\{q,r}, s|E−mqr exactly when m≡E(qr)^(-1) modulo s.

#### PR-102-028 · M — One-crossing principle
Since 1≤m<z<s, each external tail s can be struck at most once within a fixed ordered anchor (q,r) multiplier prefix.

#### PR-102-029 · M — Forced-tail resonance
For s=q or s=r, s|E−mqr is independent of m and equivalent to s|E; this differs from the single-placement external case.

#### PR-102-030 · M — Proper-incidence boundary
Every modular tail collision must still satisfy s<E−mqr to count; divisibility alone can count an endpoint equal to the prime.

#### PR-102-031 · M — Fourth-order external collision
Two distinct external tails s,t simultaneously divide the opposite endpoint only when their residues E(qr)^(-1) mod s and mod t coincide as the same integer m in [1,z).

#### PR-102-032 · M — Mixed fourth-hit case
One forced tail and one external tail yield opposite depth two when the external residue places m in the physical and small-sieve-allowed prefix.

#### PR-102-033 · M — Double-forced fourth-hit case
If both anchor primes q and r divide E and the opposite endpoint exceeds both, their tail hits persist for all admissible multiplier positions.

#### PR-102-034 · M — Placement-sensitive exact anchor ledger
F3_c and the twice-oriented F4_c can be reconstructed by summing admissible physical multipliers m for each q<r and evaluating the forced/external residue mechanisms, without testing prime-pair witnesses.

#### PR-102-035 · M — Monotone cutoff gain
For c≤d≤z, Cc−Cd=N3(Sc\Sd)+3N4(Sc\Sd)≥0; the certificate margin increases by exactly this gain.

#### PR-102-036 · M — Parity redundant cutoff
On the odd/odd carrier for even E, S0=S2 and hence C0=C2: filtering the prime 2 again changes nothing.

#### PR-102-037 · M — Sufficient certificate and caveat
L2>Cc guarantees G>0 and hence a Goldbach pair; merely selecting an existential successful cutoff, which is equivalent to G>0 on this restricted carrier, does not provide an all-target theorem.

#### PR-102-038 · F — New physical audit size
The C++ physical census scanned 27 selected targets, 270 cutoff rows, and 271,795,948 half-carrier candidates; audit had zero unexpected failures.

#### PR-102-039 · F — Bounded runtime and memory
The final instrumented C++ run took approximately 26 seconds on the execution environment and peaked below 350 MB RSS; no high-memory stress work was required.

#### PR-102-040 · F — Stress cutoff failure pattern
Among all 21 inherited 20–80-million selected stress targets, cutoff 5 is nonpositive for 10 while cutoff 7 is positive for all 21.

#### PR-102-041 · F — First tested cutoff distribution
Among the 27 chosen regression/stress targets, the first positive tested cutoff is 0 for 2, 3 for 2, 5 for 13, and 7 for 10.

#### PR-102-042 · F — 41-million weighted-excess breach
At E=41,000,002, L2=115,288, Cz=15,556, excess5=105,834, G=99,732, margin5=−6,102 and margin7=+30,107.

#### PR-102-043 · F — 77-million weighted-excess breach
At E=77,000,002, excess5=197,680, G=173,698, margin5=−23,982; the archived primary dataset confirms margin7=+42,234 (not +42,469 in the supplied summary).

#### PR-102-044 · F — 80-million weighted-excess breach
At E=80,000,002, excess5=205,019, G=183,142, margin5=−21,877, margin7=+46,555.

#### PR-102-045 · F — Aggregate false-positive weight
Across the 21 stress targets, weighted excess totals 2,623,545 at cutoff 5 and 1,787,501 at cutoff 7.

#### PR-102-046 · F — Fourth-hit false positives
The same stress sample contains 322,319 excess four-hit candidates at cutoff 5, reduced to 223,623 at cutoff 7; their weight is three each.

#### PR-102-047 · F — Three-way h3 contamination audit
At cutoff 5 on the 21 stress targets, extra h3 counts partition exactly into anchor-only 542,744, opposite-only 315,631, and both 798,213.

#### PR-102-048 · F — Resonance is exceptional in this sample
At cutoff 5 the 21 targets have 332,941 four-hit candidates with zero shared tail primes, 1,555 with one, and one with two; these are observed counts, not population limits.

#### PR-102-049 · F — Independent CRT phase and ledger audits
A separate scalar Python modular method passed 164,805 tail-divisibility tests and 20,916 small-sieve phase tests; 3,029 ledger comparison assertions reconciled inherited source fields.

#### PR-102-050 · H — Remaining uniform closure task
Prove a stated cutoff construction c(E), bounded physical-prefix CRT envelope U(E,c(E))≥C_{c(E)}(E), and L2(E)>U(E,c(E)) for all large even E, then independently certify every smaller even target. Batch 102 does not claim this theorem is already proved.

## Sources, limitations, and exact next task

- **Primary checkpoint:** [Batch 101 verified arithmetic report](https://drive.google.com/file/d/1WuzAXmjv5aIGk4RRwslEdUpLgmozwM_u/view) and [Batch 101 reproducibility archive](https://drive.google.com/file/d/1J3tgthJJs74GmGHU9Y7EQ22mRIv0s4FP/view). Source registry copied verbatim in the archive.
- **Source distinction:** historical stress data are independently re-evaluated from input target integers; the seven large original source files are *not* re-downloaded and rehashed by this batch. The retrieved Batch 101 archive is self-contained for local reconciliation.
- **Reproduction:** extract the Batch 102 audit archive, `unzip Batch_101_Audits_and_Source_Registry.zip -d B101`, compile `b102_direct.cpp` with C++17 `-O3`, run using `Batch_102_Targets.txt`, then run `b102_crt_phase_oracle.py` and `b102_ledger_audit.py`. Versioned output paths preserve source files.
- **Batch 103 / V69 next:** prove a capacity ceiling from small-multiplier CRT physical-prefix occupancy with special treatment of s|E resonances and equality of external modular roots. Derive a constructive c(E) and an all-target strict inequality, then verify finite exceptions and translate to Lean. The upper/lower-envelope inequality must be logically independent of any assertion that Goldbach representations exist.
