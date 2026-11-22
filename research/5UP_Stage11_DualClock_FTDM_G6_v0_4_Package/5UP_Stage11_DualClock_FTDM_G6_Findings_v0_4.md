# 5UP ExactFlickerTheorem — Stage 11 G6: Dual-Clock FTDM / Cofactor-Shadow v0.4

**Source basis:** live `LegendreClosure/LegendreSingleSquareShellCapstone.lean` (#128), `KorialFTDMFilterBank.lean` (#125), the existing v0.2 spatial/temporal field engine, v0.3 full-FTDM accounting, and v0.3a modulo-12 rail tensor. Source code was inspected; no original kernel files were changed. The attached Lean module is a **compilation candidate**, not a kernel-verified theorem. The mathematical claims below are exact for every valid parameter; the positivity results remain finite computations.

## 1. Correction: fixed eight-carrier positivity is false

The previous hypothesis `max_{a in {1,5,7,11}, half in {left,right}} M_{210,a}(S,half)>0` cannot be proved for every `S`. An independent v0.3a W210 sweep of `S=10001..10561` finds all preceding shells still have a positive rail/half-shell, but `S=10561` is the first failure after the verified `S<=10000` range. At `S=10561` the whole-rail margins are `[-12,-19,-13,-40]` (total `-84`) and **all eight half-shell rail margins are nonpositive** (largest `0`). This says **nothing negative about the number of actual primes**. It rejects a proposed *sufficient certificate*, not Legendre.

At the very same `S=10561`, W210 yields a positive **quarter-shell P_R7** margin `+5` (physical cell `[111540002,111545282]`); alternatively W2310 gives whole-shell margin `+91` with no subdivision. `S=15000` is a second clear counterexample: all four W210 whole-rail margins `[-66,-19,-19,-45]`, all half-rail margins nonpositive (best `-2`), but quarter-shell P_R11 `+3` or W2310 whole-shell `+89`.

**Ledger:** verified fixed eight-carrier positivity = **FALSE**; the earlier `S<=10000` calculation = **TRUE on its stated finite domain**; adaptive wheel/space producer = **general, conditionally sufficient**, successfully tested in the following cases. This correction must not be lost in the next Lean integration.

## 2. The exact general mathematical bridge

Let `S>=33`, `A=S²+1`, `B=(S+1)²-1`, and `z=⌊B^(1/3)⌋`. For an interval `J=[L,H]⊆[A,B]` and output rail `a in G={1,5,7,11}=(Z/12Z)^×`, let

`T_z(J,a) = { n∈J : n≡a (mod 12), no prime p<=z divides n }`,

`Q_S = {q prime : z<q<=S}`,

`H_q(J,a) = #{n∈T_z(J,a) : q|n}`,

`C_W(q,J,a) = {r>S : L<=qr<=H, gcd(r,W)=1, qr≡a (mod 12)}`,

`U_W(q,J,a)=|C_W(q,J,a)|`.

Here every prime divisor of `W` is at most `S` and `6|W`. Stage 11 #128 proves exact disjoint `BP2` owner fibers; its subset-exact theorem can be applied to `T_z(J,a)` with `W_s=1` (or a BP1 wheel whose constraints are already contained in the z-screen). Thus

`PrimeCount(J,a) = |T_z(J,a)| - ∑_{q∈Q_S} H_q(J,a)`.

A composite position on the z-rough carrier has a **unique** high owner `q`, and a prime cofactor `r>S`; since prime factors of `W` are <=S, this `r` is coprime to `W`. Hence `H_q<=U_W(q,J,a)`. This proves, for every shell and every physical rail cell, the **prospective FTDM capacity inequality**

`M_W(J,a) := |T_z(J,a)| - ∑_q U_W(q,J,a) <= PrimeCount(J,a)`.

**Important:** the inequality is a genuinely general bound; `M_W>0` is sufficient for a prime, but **its universal positivity is not a consequence of the inequality**.

### 2a. New source–cofactor dual shadow theorem

For `q∈Q_S`, every admissible prospective cofactor `r` satisfies

`r <= B/q < (z+1)^3/(z+1) = (z+1)^2`.

If this `r` is composite, its least prime factor is at most `sqrt(r)<z+1`, hence **at most z**. If it is not composite, it is prime (`r>S>=33`). Conversely, when `r` is prime, the product `qr` lies in the z-rough shell and belongs to owner `q`'s fiber. Therefore the entire prospective set splits **disjointly** as

`C_W(q,J,a) = ActualOwnerCofactors_q(J,a) ⊔ GhostCofactors_W(q,J,a)`

where `GhostCofactors_W` are precisely the **composite** candidate cofactors that were not yet removed by the cofactor wheel. We obtain the exact identity

**`U_W(q,J,a) = H_q(J,a) + G_W(q,J,a)`**

and, summing over `q`,

**`PrimeCount(J,a) = M_W(J,a) + ∑_q G_W(q,J,a)`**.

The ghost term is **not** an independently established positive-margin bound by itself: computing every ghost is equivalent to fully screening all high-owner candidates. The useful new property is that **each ghost has an early shadow LPF <= z**, so its count can be released in a source-ordered way using small-prime modular arithmetic, without testing prospective cofactors for primality.

### 2b. Two independent monotone clocks plus spatial additivity

**Cofactor-screen clock:** let `W_t` be a primorial wheel containing every prime `<=t`, with `t<z` and next prime `p<=z`. Enlarging to `W_{t+1}=W_t*p` removes exactly the prospective cofactor positions whose LPF is `p`:

`M_{W_{t+1}}(J,a)-M_{W_t}(J,a) = #{(q,r): r∈C_{W_t}(q,J,a), LPF(r)=p} >=0`.

This is a *new, concrete source-specific producer of nonnegative capacity credit*. The credit equals a difference of **exact periodic CRT prefix counts** from v0.3a; it does not require prime labels for `r`. This clock is different from the **higher-owner clock**:

`L_{j+1}(J,a)-L_j(J,a) = U_W(q_j,J,a)-D_{q_j}(J,a) >=0`,

which resolves owner `q_j`'s actual composite slots in order. Finally, for a disjoint physical partition `J = J_1 ⊔ ... ⊔ J_m`,

`M_W(J,a) = ∑_k M_W(J_k,a)`.

Together these define a **three-direction capacity ledger:** cofactor shadow depth `p`, higher-owner depth `q`, and spatial cell depth. There is also a four-rail source/cofactor phase tensor inside each cell. Not all directions are necessary for a positive certificate.

**Exact saturation law:** after the cofactor wheel has screened every prime `p<=z`, there are no ghosts because `r < (z+1)^2`; consequently `U_W=H` and `M_W=PrimeCount` on every cell. This is a finite exact classifier, not an all-S positivity proof.

## 3. New finite results (independently replayed)

| Shell S | W210 whole | W210 first positive spatial rail (depth,margin) | W2310 whole | W30030 whole | W510510 whole |
|---:|---:|---|---:|---:|---:|
| 9,489 | -70 | (0,+8) | +89 | +218 | +300 |
| **10,561** | **-84** | **(2,+5), P_R7** | **+91** | +228 | +323 |
| **15,000** | **-149** | **(2,+3), P_R11** | **+89** | +292 | +420 |
| 50,000 | -1,482 | (4,+1), P_R11 | -613 | +84 | +491 |
| 100,000 | -3,670 | (5,+5) | -2,027 | -721 | +213 |
| 1,000,000 | -62,203 | (9,+4) | -45,627 | -32,601 | -23,499 |

At `S=1,000,000`, W2310 reaches positive rail/cell margin `+14` at depth 8, W30030 `+3` at depth 8, and W510510 `+7` at depth 7. All are **prospective** certificates: the engine constructs the rough screen and wheel capacity, **not** a prime-label lookup.

### 3a. Ghost credits explain *why* wheel refinement works

For `S=15000`, W210 has `Rz=2613`, prospective `U=2762`, and actual high-owner count `H=1028`, so

`M210=-149`, `Ghost=1734`, `PrimeCount=1585`, and `-149+1734=1585`.

The first three wheel upgrades release precise LPF-owned ghost sources:

| Upgrade | New cofactor shadow p | S=15000 credit | S=50000 credit |
|---|---:|---:|---:|
| 210 -> 2310 | 11 | 238 | 869 |
| 2310 -> 30030 | 13 | 203 | 697 |
| 30030 -> 510510 | 17 | 128 | 407 |

At `S=50000`, W210 gives `U=9278`, actual owner hits `3191`, ghosts `6087`, rough count `7796` and exact prime cardinality `4605`. This matches the existing v0.3 full FTDM output exactly. The credit values are computed prospectively as wheel capacity differences, and independently checked retrospectively against the cofactor LPF ghost classification.

## 4. Lean integration and remaining G6 producer

The attached `LegendreFTDMDualClockRailBridge_v0_4_UNCOMPILED.lean` uses the existing declarations:

- `subset_single_square_shell_exact_partition` (#128)
- `subset_bp2_card_eq_sum_owner_fibers` (#128)
- `prime_in_subset_of_owner_budget_lt` (#128)

It projects the exact owner partition onto one rail and proves that a **per-source supplied upper budget** with strict total margin produces a prime on that rail. This is an additive proof interface, not a new global axiom or a change to the existing capstone. **Lean compilation has not been performed.**

Next proof homes, in priority order: (i) certify the cofactor-square horizon `r<(z+1)^2` from the existing shell and cube inequalities; (ii) prove the exact first-LPF cofactor ghost partition and wheel-refinement credit using #126 and #128; (iii) connect the exact CRT floor prefix from v0.3a to this credit; (iv) use physical phase/spatial constraints to prove a uniform **independent lower bound** on one of these credits or positive cells, rather than imposing a fixed eight-carrier assertion that is already false.

**Open mathematical statement:** the generalized positive-certificate search is exact and conditional for each `S`; a uniform bound guaranteeing positivity at a controlled screen/cell/owner depth for *every* `S` remains necessary for a universal G6 closure. The first-LPF ghost identity narrows the source of overcount precisely, but does not silently assume that Legendre holds.

## 5. Reproduction

```bash
python3 test_5UP_Stage11_DualClock_FTDM_Capacity_v0_4.py
python3 5UP_Stage11_DualClock_FTDM_Capacity_v0_4.py \
  --shells 9489 10561 15000 50000 100000 \
  --wheels 210 2310 30030 510510 --max-depth 10 \
  --ghost-audit 15000 50000 --out-dir dual_clock_results

# Larger independent scale
python3 5UP_Stage11_DualClock_FTDM_Capacity_v0_4.py \
  --shells 1000000 --wheels 210 2310 30030 510510 \
  --max-depth 12 --ghost-audit --out-dir dual_clock_million
```

**Regression result:** all 14 Python test families pass. Existing upstream v0.3 and v0.3a code used only as supplied dependencies/independent checks. No FTDM prime coordinate labels participate in initial margin selection.
