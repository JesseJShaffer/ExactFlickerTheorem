# Batch 101 — Compensated Fourth-Order CRT Capacity and Adaptive Cutoff Limits

**Project:** 5UP-MUR-Space / V69 Goldbach capacity. **Status:** Completed finite audit; exact mathematical identities derived; all-target strict inequality not established. **Source integrity:** originals read-only. **Date:** 2026-10-16.

## Executive conclusion

The Batch 100 triple-capacity ceiling omitted the positive fourth-order correction. The new **combined partially filtered capacity envelope** `C_c=F3_c−F4_c` is nonnegative, monotone under tighter small-prime filtering, and exact at the full small-sieve horizon. It supports the universally correct implication `L2(E)>C_c(E) ⇒ G(E)>0` and, unlike the old third-order bound, does **not** require the strictly stronger claim `G>I4` at the full cutoff.

Finite gains: first-cutoff depth decreases for **1,241 of 11,705** inherited targets. All 61 previously tested 2–20-million targets pass compensated cutoff 5, including four that failed the uncorrected prime-5 test. **Adversarial extension:** compensated cutoff 5 fails at **10 of 21 selected even targets between 20 and 80 million**. Cutoff 7 passes those 21 selected targets. Thus a universal fixed cutoff of 5 is false as a *sufficient certificate*, and no fixed cutoff of 7 has been proved.

## Mathematical definitions and exact proof

Fix an even `E≥6`. Set `z=⌈E^(1/3)⌉`, `H=⌊√(E−3)⌋`, and `Q={q prime:z<q≤H}`. On the physical half-carrier `A_E={a odd:z<a≤E/2}` set `b=E−a`. Each endpoint `d` is struck by a tagged tail event `(side,q)` exactly when `q∈Q`, `q|d`, and `q<d` (proper composite incidence). For a cutoff `0≤c≤z`, `S_c(E)` retains pairs without any endpoint divisible by a prime `p≤c`; the complete small-sieved carrier is `S_z(E)`. Let `h_E(a)` be the total number of tagged tail events at `(a,b)`.

Three distinct tail primes on one endpoint would have product greater than `z³≥E`, contradicting `d<E`. Hence each endpoint has at most two distinct tail primes and **`0≤h≤4`**, including on all partially filtered carriers. Put

\[ F_{j,c}(E)=\sum_{a\in S_c(E)}\binom{h_E(a)}{j}, \quad j=3,4, \quad C_c(E)=F_{3,c}(E)-F_{4,c}(E).\]

For `h=0,1,2,3,4`, the difference `binom(h,3)−binom(h,4)` is exactly `0,0,0,1,3`. So `C_c` is a nonnegative **weighted occupancy**, and `S_z⊆S_d⊆S_c` for `c≤d≤z` implies

\[C_z(E)\le C_d(E)\le C_c(E).\]

Compute `T=|S_z|`, `I_j=Σ_(a∈S_z) binom(h_E(a),j)` and the **signed** second-order quantity `L₂=T−I₁+I₂`. Finite binomial inclusion–exclusion gives

\[ G=T-I_1+I_2-I_3+I_4=L_2-(I_3-I_4)=L_2-C_z.\]

Therefore for every admissible even target and `0≤c≤z`,

\[\boxed{G(E)\ge L_2(E)-C_c(E),\qquad L_2(E)>C_c(E)\implies G(E)>0.}\]

This is **universal mathematics**, not an assumption about prime density. On the complete carrier `c=z`, the bound is equality `G=L₂−C_z`; hence

\[\exists c\le z:\ L_2(E)>C_c(E)\quad\Longleftrightarrow\quad G(E)>0.\]

The equivalence shows why merely proposing to choose an adaptive cutoff does not resolve Goldbach: one must prove a *specific independently bounded choice* of cutoff gives a positive margin. More precisely, if `N3(X)` and `N4(X)` count candidates in `X` with three and four tail hits, then

\[C_c-C_z=N_3(S_c\setminus S_z)+3N_4(S_c\setminus S_z),\]

which identifies the weighted **partial-filter false-positive capacity** needing independent CRT control.

## Multiplier-anchor implementation

An endpoint with two distinct tail-prime divisors has the unique form `d=mqr` with `z<q<r≤H`, `1≤m<z`. Each admissible endpoint orientation contributes `h_E(E−d)` to `F3_c`; the fourth moment is the **number of four-hit pairs**, obtained as half the oriented double-hit-opposite contributions. Both orientations of a diagonal (e.g. `77+77`) must be retained. Small-prime filtering is tested on both endpoints. At `c=z` the anchor multiplier must be `m=1`; at `c<z`, discarding `m>1` is incorrect.

The C++ multiplier enumeration and a separate direct SPF enumeration were both executed. A third Python implementation used scalar trial division for small fixtures, with a separate Python ledger consistency audit. No Lean compilation was performed.

## Historical cutoff transition: all 11,705 inherited targets

| First successful cutoff | Uncorrected Batch 100 | Compensated Batch 101 |
|---|---:|---:|
| 0 | 6,644 | 6,933 |
| 3 | 4,053 | 4,716 |
| 5 | 1,008 | 56 |

The exact transition matrix is: `0→0:6,644`; `3→0:289`; `3→3:3,764`; `5→3:952`; `5→5:56`. Therefore **1,241 targets certify at a strictly earlier cutoff**, and none regress. This inherited dataset includes all even targets 6 through 12,000 and a larger selected-target sample through 1.5 million; it does not cover every larger even target.

## Numerical examples

| E | G | L₂ | F3₅ | F4₅ | Compensated margin L₂−F3₅+F4₅ |
|---:|---:|---:|---:|---:|---:|
| 154 | 6 | 9 | 4 | 1 | +6 |
| 182 | 5 | 8 | 4 | 1 | +5 |
| 100,000 | 808 | 913 | 300 | 27 | +640 |
| 1,000,000 | 5,398 | 6,328 | 4,026 | 387 | +2,689 |
| 17,900,002 | 48,183 | 55,561 | 56,710 | 5,697 | +4,548 |
| 18,200,002 | 49,156 | 56,594 | 58,553 | 5,959 | +4,000 |

For `E=100,000`, the unfiltered compensated margin is `913−(1100−86)=−101`; cutoff 3 succeeds with `913−(372−33)=+574`. Those numerical margins use **partial envelopes**: a positive value is a sufficient certificate, not necessarily the exact Goldbach count.

### New falsification of fixed cutoff 5

The *new* independent physical-pair census checked 21 selected targets `E=20,000,002+3,000,000k` for `k=0,...,20`, a **sample**, not a contiguous verification to 80 million. All 21 passed compensated cutoff 7; 10 had non-positive compensated prime-5 margins. Selected regressions:

| E | L₂ | F3₅ | F4₅ | Margin at 5 | Margin at 7 |
|---:|---:|---:|---:|---:|---:|
| 29,000,002 | 84,249 | 90,803 | 9,005 | +2,451 | +26,717 |
| 41,000,002 | 115,288 | 135,154 | 13,764 | **−6,102** | +30,107 |
| 56,000,002 | 150,480 | 178,564 | 17,843 | **−10,241** | +37,355 |
| 65,000,002 | 171,256 | 205,485 | 20,597 | **−13,632** | +41,287 |
| 71,000,002 | 185,385 | 229,233 | 23,073 | **−20,775** | +40,398 |
| 77,000,002 | 199,079 | 247,953 | 24,892 | **−23,982** | +42,469 |
| 80,000,002 | 209,958 | 257,861 | 26,026 | **−21,877** | +46,555 |

The direct implementation enumerated **262,496,204 physical candidate pairs** in this 21-target stress sample. A distinct multiplier-anchor method matched 77 detailed fields on seven selected large targets, including the negative fixtures. No Goldbach counterexample was found: those margins disprove the **fixed-5 sufficient inequality only**.

## Audit accounting and reproducibility

| Executed validation | Scope | Instrumented checks |
|---|---|---:|
| Primary multiplier census | 11,705 historical targets, 33,106,373 orientations | 232,844,881 |
| Extended multiplier census | 61 targets through 20 million | 58,102,974 |
| Independent direct SPF scan | 61 targets, 167,743,458 pairs | 370,278,124 |
| Independent 20–80M direct scan | 21 targets, 262,496,204 pairs | 570,720,482 |
| Independent large-target anchor crosscheck | 7 targets | 37,341,997 |
| Python ledger reconciliation | all three datasets and crosschecks | 984,847 |
| **Total explicitly instrumented checks** | mixed elementary assertions, not unique independent proofs | **1,270,273,305** |

An additional pure Python trial-division oracle checked 25,292 small fixture candidates and 80 exact cross-implementation fields; those are not added to the instrumented total. Every executed audit above reported **zero unexpected failures**. Maximum memory measured during the 80-million SPF stress run was approximately 347 MB; original source datasets were never written or modified.

## Lean / Track BC–F theorem handoff

Suggested interfaces (schematic names, no compilation claim): `partialCarrier E c`, `tailHitCount E a`, `thirdMoment E c`, `fourthMoment E c`, `combinedEnvelope E c`, `combinedEnvelope_nonneg`, `combinedEnvelope_antitone`, `combinedEnvelope_at_full`, `goldbach_ge_compensated`, and `compensated_positive_implies_witness`. The core theorem is the signed identity and monotone occupancy in the same carrier, not any empirical cutoff constant.

Adversarial fixtures must include the four-hit diagonal `E=154`, the early boundary `E=182`, and the false prime-5 bound `E=41,000,002`. The next independent mathematical goal is a **uniform physically placed** bound `C_{c(E)}(E)<L₂(E)` for a *specified* cutoff `c(E)`, with an independently verified finite complement if the bound is only asymptotic. The identity `C_c−C_z=N3(extra)+3N4(extra)` suggests targeting multiplier `mqr` occupancy after small-prime CRT phase removal; raw-period densities alone do not bound physical prefixes.

## Source custody — original Drive objects (unchanged)

| Ref | Original file | Size | SHA-256 | Original Drive link |
|---|---|---:|---|---|
| S01 | `crt_owner_proxy_by_owner.csv` | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | [view](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) |
| S02 | `crt_owner_proxy_targets.csv` | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | [view](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) |
| S03 | `cube_depth_capacity_targets.csv` | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | [view](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) |
| S04 | `cube_depth_summary.csv` | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | [view](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) |
| S05 | `cube_depth_owner_capacity.csv` | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` | [view](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) |
| S06 | `cube_depth_exclusive_coverage.csv` | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` | [view](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) |
| S07 | `cube_depth_capacity_extrema.csv` | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | [view](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) |

**Derived inputs:** `Batch_100_Multiplier_Envelope_Census.csv` and `Batch_100_Extension_2m_to_20m.csv` (preserved as copies in the archive). The new results are separate outputs; no inherited source was modified. The 432 MB mixed-owner source remains outside this batch's retrieval scope and is not implicitly used.

## Numbered, source-supported findings

#### PR-101-001 · P — Original source custody
All seven carried-forward raw Drive datasets match their recorded SHA-256 hashes and byte lengths; originals were read-only.

#### PR-101-002 · P — Source-vs-derivative distinction
The 11,705-target Batch 100 census is a derived historical checkpoint, not a primary raw mathematical source; its fields were reconciled separately.

#### PR-101-003 · M — Physical half-carrier
For even E≥6, use odd a with z<a≤E/2, where z=ceil(E^(1/3)), and b=E−a.

#### PR-101-004 · M — Proper tail obstruction
For a prime q in Q={q prime:z<q≤floor(sqrt(E−3))}, an incidence at endpoint d requires q|d and q<d.

#### PR-101-005 · M — Endpoint depth two
No endpoint below E has three distinct prime factors greater than z, since their product exceeds z³≥E.

#### PR-101-006 · M — Joint endpoint depth four
The total tagged tail-hit multiplicity h(a) lies in {0,1,2,3,4} on both the partial and full small-sieve carriers.

#### PR-101-007 · M — Fourth-order exact identity
On the complete small-sieved carrier G=T−I1+I2−I3+I4, with Ij=sum binomial(h(a),j).

#### PR-101-008 · M — Second-order base
L2=T−I1+I2 is computed using modular tail events on fully small-sieved candidates; it does not need G as an input.

#### PR-101-009 · M — Partial third incidence
F3_c=sum over S_c of binomial(h,3), and F3_z=I3. No prime-pair witnesses are needed to define F3_c.

#### PR-101-010 · M — Partial fourth incidence
F4_c=sum over S_c of binomial(h,4), and F4_z=I4. Fourth-order occupancy is retained on the partially filtered carrier.

#### PR-101-011 · M — Combined capacity envelope
C_c=F3_c−F4_c is a nonnegative integer, equal to N3(S_c)+3N4(S_c), counting h=3 and h=4 candidates.

#### PR-101-012 · M — Coefficient table
For h=0,1,2,3,4 the value choose(h,3)−choose(h,4) equals 0,0,0,1,3 respectively.

#### PR-101-013 · M — Combined-envelope monotonicity
If c≤d≤z then S_z⊆S_d⊆S_c and therefore C_z≤C_d≤C_c.

#### PR-101-014 · M — Exact full-cutoff recovery
At c=z, C_z=I3−I4 and G=L2−C_z exactly; this removes the extra demand G>I4 required by an uncorrected third-order lower bound.

#### PR-101-015 · M — Universal partial-envelope inequality
Since C_c≥C_z, every even E≥6 satisfies G(E)≥L2(E)−C_c(E).

#### PR-101-016 · M — Universal sufficient certificate
For any 0≤c≤z, the modular inequality L2(E)>C_c(E) implies a Goldbach prime pair for E.

#### PR-101-017 · M — Cutoff existence equivalence
Because c=z is allowed, existence of some c≤z with L2>C_c is equivalent to G>0. Existence alone is therefore not a new Goldbach proof.

#### PR-101-018 · M — False-positive excess
Exactly C_c−C_z=N3(S_c\S_z)+3N4(S_c\S_z), a weighted count of partial-sieve-only higher-hit candidates.

#### PR-101-019 · M — Witness-margin decomposition
The partial bound is L2−C_c=G−(C_c−C_z); it stays outcome-independent in computation but its algebra reveals what placement error must be controlled.

#### PR-101-020 · M — Two-tail multiplier anchor
An endpoint with two distinct tail factors has unique representation d=mqr with z<q<r≤H and 1≤m<z.

#### PR-101-021 · M — Anchor orientation
A double-tail endpoint contributes h(E−d) to F3; a four-hit pair generates two oriented anchors, including at the diagonal.

#### PR-101-022 · M — Fourth-anchor correction
When the opposite endpoint has two distinct tail hits, count one oriented fourth hit; half of the oriented total is F4_c.

#### PR-101-023 · M — Partial multiplier inclusion
For c<z, m>1 anchors may survive. Discarding them invalidates an upper bound; at complete cutoff the residual multiplier is m=1.

#### PR-101-024 · F — Historical census reproduced
All 11,705 inherited target rows pass the full fourth-order identity, monotonicity, raw-four-hit reconciliation, and independently recorded original F3 values.

#### PR-101-025 · F — Uncompensated first-cutoff distribution
Historical first cutoffs were 0 for 6,644 targets, 3 for 4,053, and 5 for 1,008.

#### PR-101-026 · F — Compensated first-cutoff distribution
The compensated first cutoffs are 0 for 6,933 targets, 3 for 4,716, and 5 for 56.

#### PR-101-027 · F — Certified earlier with compensation
The new combined envelope lowers the first successful cutoff for exactly 1,241 of 11,705 inherited targets.

#### PR-101-028 · F — Transition 3→0
Exactly 289 historical targets previously first requiring the prime-3 filter now certify at cutoff 0.

#### PR-101-029 · F — Transition 5→3
Exactly 952 historical targets previously first requiring prime 5 now certify already at prime 3.

#### PR-101-030 · F — No historical regression
No inherited target requires a later cutoff after the fourth-order compensation.

#### PR-101-031 · F — 154 diagonal verification
E=154 contains the diagonal 77+77 with h=4, F3_z=4, F4_z=1 and exact G=6.

#### PR-101-032 · F — 182 regression
E=182 has G=5, L2=8, I3=4, I4=1; the compensated identity recovers all five prime pairs.

#### PR-101-033 · F — 100000 case
At E=100000, L2=913, F3_0=1100, F4_0=86; the compensated unfiltered margin remains -101, but prime-3 compensation yields margin 574.

#### PR-101-034 · F — 1000000 case
At E=1000000, L2=6328, F3_3=5107, F4_3=505, giving margin 1726 without a full cutoff.

#### PR-101-035 · F — 2m–20m extension
Across 61 selected targets 2,000,002+300,000k, the original prime-5 third-order bound fails four times; its compensated form passes all 61.

#### PR-101-036 · F — 17900002 recovery
At E=17900002, original margin -1149 gains F4_5=5697 and becomes +4548.

#### PR-101-037 · F — 18200002 recovery
At E=18200002, original margin -1959 gains F4_5=5959 and becomes +4000.

#### PR-101-038 · F — Independent 61-target scan
Independent SPF physical-pair enumeration matches the multiplier-anchor algorithm across 793 detailed fields and computes L2 without using the known G count.

#### PR-101-039 · F — 20m–80m stress census
Twenty-one selected targets E=20,000,002+3,000,000k were directly enumerated, scanning 262,496,204 physical half-carrier pairs.

#### PR-101-040 · X — Compensated fixed-5 disproved
Ten of the twenty-one new stress targets have L2−C5≤0. Thus cutoff 5 is not an all-target sufficient certificate.

#### PR-101-041 · X — 41000002 counterexample
At E=41000002, L2=115288, F3_5=135154, F4_5=13764, giving compensated margin -6102.

#### PR-101-042 · X — 77000002 counterexample
At E=77000002 the compensated prime-5 margin equals -23982, the lowest observed among the 21 stress targets.

#### PR-101-043 · F — Prime 7 still passes stress
All 21 selected stress targets satisfy L2>C7. This is finite evidence, not an all-target fixed-prime-7 theorem.

#### PR-101-044 · F — Independent large anchors
Seven targets at 29–80 million have 77 field matches between independent direct-pair and multiplier-anchor algorithms.

#### PR-101-045 · F — Scalar trial oracle
A separate pure-Python trial-division oracle verifies five small regression cases and 80 cross-implementation fields.

#### PR-101-046 · F — Primary instrumented counts
The 11,705-target multiplier audit performed 232,844,881 logged local checks; these are repeated arithmetic assertions, not 232 million formal proofs.

#### PR-101-047 · H — Lean theorem specification
Formalize the Nat-valued nonnegative combined occupancy h↦choose(h,3)−choose(h,4), the filtered carrier inclusion, and the signed L2−C_c margin.

#### PR-101-048 · H — Lean diagonal fixture
Include E=154, E=182 and E=41000002 as regression fixtures, preserving the four-hit diagonal and false constant-cutoff claims.

#### PR-101-049 · H — Uniform proof obligation
A genuine all-target closure must give a provably constructed c(E) with L2(E)>C_c(E), not merely show such a cutoff exists if G>0.

#### PR-101-050 · H — Next placement target
Bound the partially filtered excess N3(S_c\S_z)+3N4(S_c\S_z) through CRT physical-prefix occupancy of mqr multipliers.

