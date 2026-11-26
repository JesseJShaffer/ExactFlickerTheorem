# 5UP / ExactFlickerTheorem — Stage 11 G6 Spatial × Temporal Void Capacity v0.2

**Research version:** 2026-11-22 · **source authority:** current `LegendreClosure/LegendreSingleSquareShellCapstone.lean` (#128), plus `KRootReciprocalTower.lean` (#126).  
**Scope:** a mathematically general, exact, parameterized sufficient certificate and constructive prime witness extraction. Its *universal positive-certificate existence* is the unresolved Legendre/G6 step.  
**Validation:** 13 Python regression families passed; exact finite tests over 5,000 consecutive shells, 300 additional shells, and higher-scale individual shells through S=1,000,000. The additive Lean bridge file is an **uncompiled** research candidate; no Lean kernel success is claimed for it.

## 1. Exact mathematical statement

Fix arbitrary integer `S>=33`; let

- `I_S = [A,B]` with `A=S*S+1` and `B=(S+1)*(S+1)-1`,
- `z = floor_cuberoot(B)`, so `B<(z+1)^3`,
- `R_z(J)={n in J : n>=2 and no prime p<=z divides n}` for an arbitrary physical subinterval `J⊆I_S`,
- `Q(S)={q prime : z<q<=S}`,
- `W` any cofactor wheel whose **prime divisors are <=S** (they need not be <=z).

Define the local cofactor candidate set

```
C_W(q,J) = {r integer : r>S, q*r in J, gcd(r,W)=1}.
```

The **prospective local prime lower margin** is

```
M_W(J,0) = |R_z(J)| - sum(q in Q(S)) |C_W(q,J)|.
```

### Theorem A — Unconditional local upper bound

**For every such S, J and W:**

```
#primes(J) >= M_W(J,0).
```

**Proof.** The actual Stage 11 subset-exact partition proves that every composite in `R_z(J)` is a unique distinct-prime semiprime `n=q*r`, where `q=n.minFac ∈ Q(S)` and **`r>S` is prime**. Because each prime factor of `W` is <=S, `gcd(r,W)=1`. For each fixed owner `q`, the map `n ↦ n/q` injects its composite fiber into `C_W(q,J)`. The owner fibers are pairwise disjoint. Therefore the total number of composite rough survivors is at most the sum of these cofactor candidate cardinalities. Subtract from the rough survivor count. The candidate enumeration does **not** assume that `r` is prime: it is an upper bound. QED.

This theorem is not fitted to a range and does not assume the existence of a shell prime.

### Theorem B — Spatial additivity

For any disjoint adjacent cells `J=J_left ⊔ J_right`, the physical sets and cofactor candidate sets partition exactly. Thus

```
M_W(J,0) = M_W(J_left,0) + M_W(J_right,0).
```

If `M_W(J,0)>0`, at least one child margin is positive. Repeating this finite procedure through dyadic subcells produces a positive singleton `{n}`. At a singleton, the rough count is either zero or one and its nonnegative upper capacity must be zero to permit a positive margin. Therefore **that n is prime**, by Theorem A. No oracle-primality label is used during the descent.

### Theorem C — Ordered shallow-Void temporal monotonicity

Let owner primes `q1<q2<...` be activated above `z`. At time `j`, remove actual raw `q`-divisibility shadow hits from rough positions, and remove the corresponding prospective candidate sets from the future cap. Let `D_q(J)` denote *new* closures by `q` on the currently open coordinates. The same injection gives

```
|D_q(J)| <= |C_W(q,J)|
M_W(J,j+1)-M_W(J,j) = |C_W(q,J)|-|D_q(J)| >= 0.
```

At **every fixed time j**, Theorem B still applies across disjoint physical cells. Thus the capacity system is a two-parameter exact integer field: monotonically increasing in owner time and additive across physical space.

**General constructive corollary.** If a positive margin is available at any cell and stage `(J,j)`, then a prime witness is constructible by dyadic descent in that *stage's residual capacity field*. The v0.2 code implements both `field_after_owner_steps` and `descend_to_witness`; this was independently audited.

## 2. Exact finite results

### Consecutive shells S=5,001..10,000 (W210, initial owner stage only)

| First positive dyadic depth | Cells | Shells |
|---:|---:|---:|
| 0 | 1 | 4,485 |
| 1 | 2 | 342 |
| 2 | 4 | 150 |
| 3 | 8 | 22 |
| 4 | 16 | 1 |
| **Total** | | **5,000 / 5,000** |

All 515 shells with nonpositive global W210 margin had a positive cell by depth 4 **without any higher-owner release**. Minimum initial candidate-cell width in the main sweep was 64 physical integers; construction to a singleton happened only *after* a positive cell was established. The independent 6k±1 oracle verified the selected witnesses **after** certification.

### Additional consecutive shells S=10,001..10,300

W210: 169 positive global; remaining 131 are certified spatially (76 first at depth 1; 46 at depth 2; 9 at depth 3). All **300/300** have a positive certificate, and their constructed witnesses passed the independent audit.

### Difficult shells and larger scales

| S | W | Full-shell margin | First positive depth | Cell width | Cell rough | Cell cofactor cap | Margin |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6,715 | 210 | −1 | 1 | 6,715 | 643 | 626 | +17 |
| 9,489 | 210 | −70 | 3 | 2,372 | 221 | 220 | +1 |
| 10,000 | 210 | −1 | 1 | 10,000 | 907 | 883 | +24 |
| 20,000 | 210 | −292 | 4 | 2,500 | 213 | 210 | +3 |
| 50,000 | 210 | −1,482 | 6 | 1,563 | 138 | 128 | +10 |
| 100,000 | 210 | −3,670 | 7 | 1,562 | 127 | 120 | +7 |
| 250,000 | 210 | −12,236 | 9 | 976 | 79 | 76 | +3 |
| 1,000,000 | 210 | −62,203 | 11 | 977 | 64 | 62 | +2 |
| 1,000,000 | 2,310 | −45,627 | 11 | 977 | see CSV | see CSV | positive |
| 1,000,000 | 30,030 | −32,601 | 10 | 1,953 | 133 | 120 | +13 |
| 1,000,000 | 510,510 | −23,499 | 9 | 3,907 | 249 | 248 | +1 |

The W510510 cofactor screen contains primes through 17; 17 is below the shell parameter S, so its cofactor-wheel upper-bound justification is valid. The scripts do not infer universal positivity from these finite results.

### Two-dimensional alternative at S=9,489

- **Temporal-only / full shell:** from −70 to +6 after 14 owner stages, through prime 541.
- **Combined / first quarter-shell:** from −9 to +1 after **8** owner stages, through prime 491.
- **Spatial-only / second eighth-shell:** immediately +1, with **zero** owner stages. The constructed prime witness was **90,045,283** (independently verified).

These represent three different algorithms using the **same underlying exact capacity theorem**. Stage count is not a direct measurement of CPU time; use a common verification budget for efficiency comparisons.

## 3. Why this is an actual generalization

The earlier cofactor-wheel model collapsed the complete shell to one scalar margin. The new model places a bound on **every physical subinterval**, and keeps its time evolution. The data structure is effectively the two-dimensional integer field

```
(S, W, cell [L,U], owner cutoff Q) -> exact signed lower margin.
```

A positive value is a certified prime-existence statement in that cell, and the algebra gives a constructive witness-extraction procedure. The use of physically prescribed dyadic partitions avoids selecting cells by a known prime's location.

The finite sweeps stress the proposed generalized strategy at several scales; they are not used to invent or adjust the formula.

## 4. Source alignment and species

1. **Stage 11 #128** `subset_bp2_zero_self_overlap_and_exact_owner_witness` proves the LPF/cofactor placement and disjointness used in Theorem A.
2. `subset_single_square_shell_exact_partition` and `prime_in_subset_of_owner_budget_lt` provide its direct Lean receiving interface.
3. `KRootReciprocalTower` #126 supplies the no-higher-species argument in the cube-root rough window.
4. Squarorial, pseudoprime and prime-power channels belong to **earlier activation** in this specific Stage 11 shell regime: after the entire <=z screen, all remaining composites are distinct-prime P-2 semiprimes. Do not reintroduce SQ/P-3 as separate late owners in the capacity sum. Their *pre-screen timing* remains available for further sharpening.
5. Mod-4/Catalan and R1/R5/R7/R11 remain attributes of source and witnessed prime coordinates; these **signed values cannot be substituted for the unsigned capacity cardinality**.

## 5. Exact open mathematical producer for universal G6

The general local certificate/witness theorem is proved arithmetically from Stage 11's established partition. A **new universal positivity producer** would be, for instance:

```
forall S >= 33,
  exists admissible wheel W(S), depth d(S), cell j < 2^d,
    M_{W(S)}(J_{S,d,j},0) >= 1
```

where `W(S)` and `d(S)` satisfy an **independently proved, nontrivial complexity/scale bound**. For example, one can investigate `d(S) = O(log S)` with cell widths still much larger than 1, or a hybrid bound on wheel prime horizon and number of owner releases. Neither is proved universally by the current files.

The most direct next attack in Lean is the **local-cell injection theorem**, then exact disjoint-cell additivity, positive-child bisection, and time-release monotonicity. These are not new hypotheses and do not need an assumption of Legendre's conclusion. The remaining all-S positivity producer must be derived from actual phase bounds or quotient-spacing restrictions, not declared.

## 6. Verification ledger

- 13 regression tests pass, including a full independent primality check for the selected witnesses (not used in the scoring procedure).
- v0.1/v0.1b exact W210 `Rz`, `U210`, and first-positive owner stages are reproduced at S=6715, 9489, 10000.
- The algorithm reports **unresolved** when capped at too few cells; at S=1,000,000 W210 needs depth 11, and fails at depth 10 under these settings.
- Integer arithmetic only; no float in the mathematical path.
- Original native P(n+1) generator included unchanged in the package.
- Research Lean candidate has **zero** `sorry`, `admit`, `decide`, `native_decide`, `omega`, and custom axioms. **It has not yet been compiled** against Lean 4.36 / Mathlib. Compilation and proof audit are the next Lean step.

## 7. Commands

```bash
python3 test_5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py

# Fast spot checks; default plus focus cases
python3 5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py \
  --range-start 5001 --range-end 5100 \
  --wheels 210 2310 30030 \
  --max-depth 8 --min-cell-width 64 --owner-limit 16 \
  --audit-witness --out-dir stage11_v0_2_smoke

# Reproduce the complete 5000-shell W210 study
python3 5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py \
  --range-start 5001 --range-end 10000 \
  --focus-shells 6715 6900 9489 10000 20000 30000 50000 \
  --wheels 210 --max-depth 8 --min-cell-width 64 \
  --owner-limit 16 --audit-witness --out-dir stage11_v0_2_5000

# Multiple wheels and shell scales up to S=1,000,000
python3 5UP_Stage11_SpatialTemporal_VoidCapacity_v0_2.py \
  --range-start 1000000 --range-end 1000000 \
  --focus-shells 20000 30000 50000 100000 250000 1000000 \
  --wheels 210 2310 30030 510510 \
  --max-depth 14 --min-cell-width 64 --owner-limit 0 \
  --audit-witness --out-dir stage11_v0_2_large
```

The full 10,001–20,000 (10,000-shell) optional sweep is computationally heavier and was **not completed** in this session. The attached consecutive follow-up contains S=10,001–10,300 only.
