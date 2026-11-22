# 5UP Stage 11 / Legendre G6 — Ordered Void Cofactor-Wheel Capacity v0.1

**Research date:** November 21, 2026. **Source kernel:** `ExactFlickerTheorem/LegendreClosure`, version 1.10.0 in the user-provided current Drive snapshot. **Main receiver:** `LegendreSingleSquareShellCapstone.lean` (#128). **Status:** exact finite mathematical implications, Python experiments passed; new Lean source candidate **not compiled** in this environment. **No claim of universal Legendre closure.**

## 1. Why this is stronger than simply recounting surviving primes

For integer `S >= 33`, write

- `A=S²+1`, `B=(S+1)²−1`, `I=[A,B]`;
- `z=floor(B^(1/3))` (integer cube root, without floating point);
- `R_z={n in I : no prime <=z divides n}` (the cube-root rough screen);
- `Q={q prime : z<q<=S}`.

Source #128 already proves the disjoint exact partition of `R_z` into prime positions and `BP₂` owner fibers. On this shell and under `B<(z+1)^3`, **every composite in R_z** is a distinct-prime semiprime `n=q*r`, with `q=minFac(n) in Q`, `r` prime, and `r>S>=q`. There are no remaining prime squares, P-3 composites, or higher prime powers in this particular rough tail. Those species **do** participate before the cube-root screen, and their onset clocks should remain available to our wider 5UP analyses.

Choose an auxiliary **cofactor wheel** `W_c` whose every prime factor is `<=z`. This wheel is separate from `W_s` in #128's original `bp1RoughSurvivors`. Define

```
C_W(q,S) = {r in integers : r>S, A<=q*r<=B, gcd(r,W_c)=1}.
U_W(q,S) = |C_W(q,S)|.
```

**Noncircular upper bound:** Every `BP₂` composite owned by `q` maps injectively to its *prime* cofactor `r`. Since `r>S>=z`, `r` is coprime to `W_c`, so its cofactor is in `C_W(q,S)`. But `C_W` **also admits composite cofactors**. Hence

```
|BP₂_owner_fiber(q)| <= U_W(q,S)
pi((S²,(S+1)²)) >= |R_z| - sum_{q in Q} U_W(q,S).
```

Computing the right side requires **neither checking primality of the cofactors `r` nor counting primes inside the shell**. Owner-source primes `q<=S` are supplied by the project's original native `P(n+1)` wave generator.

### Exact residue-prefix counting, no expanded polynomial

Let `Phi_W(t)=# {0<=r<t : gcd(r,W_c)=1}`. The complete-period plus boundary-tail identity is

```
Phi_W(t) = (t // W_c)*phi(W_c) + prefix_W(t % W_c),
```

where `prefix_W(u)` counts coprime residues among `0,...,u-1`. For each `q`, define

```
lo_q = max(S+1, ceil(A/q)); hi_q = floor(B/q)
U_W(q,S) = Phi_W(hi_q+1) - Phi_W(lo_q)    if lo_q<=hi_q,
           = 0                          otherwise.
```

Everything in this formula uses exact Python integers and a reusable small wheel table. Distinct 5UP primorial / graded squarorial / full squared primorial / cubeorial stage-10 anchors are retained separately as research metadata; they are *not* silently identified with each other.

## 2. A monotone prospective prime-margin ledger

Let `V_j` be the remaining physical Voids after resolving `j` owner sources `q_1,...,q_j` in increasing prime order. Let `D_j=V_{j-1}\\V_j` denote coordinates **first closed** by `q_j` (unique owner, no repeated occupancy). Define the *prospective* bound

```
L_j = |V_j| - sum_{i>j} U_W(q_i,S).
```

When stage `j+1` is resolved,

```
L_{j+1} - L_j = U_W(q_{j+1},S) - |D_{j+1}| >= 0.
```

Thus **the margin never decreases**. It increases exactly by the overcount released at that stage. A positive `L_j` implies a genuine prime in the shell *without resolving any later cofactor's primality*. At the full owner horizon the prospective cap is zero and `L_j` equals the actual shell prime count. This last equality is a replay audit, not part of the pre-certification bound.

Source #128's existing theorem `prime_in_subset_of_owner_budget_lt` receives the strict inequality once the owner-fiber upper bound has been proved. `prime_exists_of_threeBandCapacityCert` and `legendre_conjecture_of_threeBandMargin` remain the downstream Legendre interfaces. The new proof need not modify #128 or weaken the existing capacity statement.

## 3. Reproduced finite experiment

**Range `S=33..5000`: 4,968 consecutive complete shells.** The W210 cofactor-only bound was strictly positive at the initial cube-root stage in **4,968/4,968 shells**. The existing Stage 11 proof already covers the separate prefix `1..32`; together these are 5,000 finite shells, but the current 4,968-row computation is **not yet imported as Lean kernel certificates**.

| Shell `S` | `z` | `R_z` | Exact shell primes (audit) | W30 initial lower margin | W210 initial lower margin | W30030 initial lower margin |
|---:|---:|---:|---:|---:|---:|---:|
| 316 | 46 | 88 | 51 | 23 | 33 | 39 |
| 608 | 71 | 150 | 90 | 30 | 46 | 63 |
| 1,000 | 100 | 243 | 152 | 36 | 74 | 100 |
| 2,000 | 158 | 437 | 267 | 3 | 61 | 129 |
| 3,000 | 208 | 610 | 340 | -30 | 56 | 141 |
| 5,000 | 292 | 1,006 | 613 | -46 | 106 | 240 |
| 10,000 | 464 | 1,809 | 1,081 | -299 | **-1** | **296** |
| 20,000 | 736 | 3,381 | 2,020 | -899 | -292 | 336 |
| 30,000 | 965 | 4,933 | 2,910 | -1,531 | -621 | 283 |
| 50,000 | 1,357 | 7,796 | 4,605 | -2,994 | -1,482 | 84 |

Negative margins mean the *bound is inconclusive*, not that Legendre fails. At S=10,000 with W210:

```
Initial:         |R_z| = 1809, U_tail = 1810, L_z = -1
First owner:     q = 467, actual newly closed |D_q| = 4
Prospective cap: U_W210(467,10000) = 10
Released credit: 10 - 4 = 6
New margin:      L_467 = -1 + 6 = +5
```

This is a constructive example of **shallow Void capacity release**, not just a count of already resolved primes. At S=3000, W30 initially misses by 30 but becomes positive after the seventh new prime owner (`q=241`).

**Independent validation:** Nine test families passed, including a direct integer gcd enumeration of cofactor caps, exact internal shell owner conservation, monotonic release checks, five independent bounded prime-oracle shell audits, and all S=33..1000 under W30. The original P(n+1) source list through 10,100 was also compared with an independent `sympy` prime list (1,240 entries), exactly matching. The entire 4,968-shell scan is reproducible from the pure-Python script and source list; its numeric bound is evaluated exactly.

## 4. What is mathematically open

This result is a **finite noncircular sufficient condition**, not a universal Legendre proof. Each fixed cofactor wheel eventually becomes too weak because cofactor candidates include many composites; the W210 initial margin is already -1 at S=10,000. A larger W or early owner-stage resolution can rescue the *particular finite shell*, but no proof of a uniform, affordable choice has been established.

A viable universal Stage 11 producer must prove something like:

```
forall S >= S0, exists a controlled small wheel Wc and owner cutoff Q,
|V_Q(S)| > sum_{Q<q<=S} U_Wc(q,S),
```

where `V_Q` can be computed/certified without using the unknown prime count. This statement is stronger than the current finite experiments. Merely choosing a wheel containing **all** primes through the cube-root cutoff can make the cofactor screen exact and collapse the calculation back into the unknown prime count, so a useful proof must retain an explicit gap between cheap cofactor screening and complete primality determination.

The monotone-margin identity itself is elementary and all-size; it does **not** establish that a margin ever becomes positive before exhausting the owner range.

## 5. Lean source crosswalk (no regressions)

| Source home | Existing producer/consumer | New use |
|---|---|---|
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `subset_bp2_zero_self_overlap_and_exact_owner_witness`, `subset_bp2_card_eq_sum_owner_fibers` | Exact q-owner witness, unique q, prime r>S |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `prime_in_subset_of_owner_budget_lt` | Receives strict cofactor-wheel sufficient margin |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `LegendreThreeBandMarginAbove`, Gate G6 | Universal closure remains open |
| `LegendreClosure/KRootReciprocalTower.lean` | `singleKPowerShell_band_hit_cap_and_top_prime` | Subcubic species reduction (no P-3 or SQ in BP₂ tail) |
| `LegendreClosure/Gate1WPhaseTemplates.lean` | `wOpenInteriorCount_*` and CRT phase formulas | Small-wheel prefix/remainder arithmetic |
| `LegendreClosure/KorialFTDMFilterBank.lean` | `parsevalE2Q`, `channelHitCount` | Potential independent upper-control on prospective capacity |
| `LegendreClosure/TwinLaneBlockageAndDualGears.lean` | `dual_gear_catalan_mod4_sync_and_coset_invariance` | Separate signed moments and Mod-12 rail diagnostics, not unsigned capacity deductions |

The accompanying `LegendreOrderedVoidCofactorWheelCapacity_v0_1.lean` contains a **candidate** import-only bridge with no placeholders, custom axioms, or forbidden proof shortcuts. **It was not compiled here** because the pinned Lean/Lake project is not installed in this execution environment. Its declarations must be checked in the user's Lean 4.36.0 project before promotion. Its substantive statement is the owner-fiber injection into the nonprime cofactor-candidate screen; two additional elementary lemmas express margin release and monotonicity.

## 6. Commands

From the package root:

```bash
python3 test_5UP_Stage11_OrderedVoid_CofactorCapacity_v0_1.py
python3 5UP_Stage11_OrderedVoid_CofactorCapacity_v0_1.py \
  --range-start 33 --range-end 5000 \
  --output-dir stage11_g6_cofactor_results
```

After copying the Lean file into the real source tree as `LegendreClosure/LegendreOrderedVoidCofactorWheelCapacity.lean` (additive only):

```bash
lake env lean LegendreClosure/LegendreOrderedVoidCofactorWheelCapacity.lean
```

Do not include the candidate Lean module in the formal audit ledger until it actually builds and passes the theorem-axiom checks on the pinned toolchain.

## 7. Next mathematical attack

1. Prove the candidate cofactor-wheel owner-fiber injection in the actual Lean kernel.
2. Build a *short-cell* version using `shortCellFiber_pMid_injective_and_pTop_antitone`; this will cap cofactor candidate counts by their **actual clipped quotient ranges**, retaining physical placement.
3. Quantify the minimum owner-stage Q needed for positivity while Wc is bounded; construct a uniform bound on that minimum or find a counterfamily to the proposed rule.
4. Use the Stage 11 energy/square-onset and source-clock controls only where they yield a verified strictly tighter upper capacity—not merely a correlated statistic.
5. Discharge G6 only when a genuine all-S inequality producer exists. Preserve the zero-placeholder/zero-custom-axiom policy.
