# 5UP Stage 11 v0.3a — Four-Rail FTDM Capacity, Exact Phase Prefix, and One-Half-Shell Rescue

**Research scope:** `ExactFlickerTheorem/LegendreClosure`, the existing Stage 11 square-shell unique-LPF-owner and FTDM channel formulation, plus the preceding Stage 11 v0.2/v0.3 executable specifications. **Source policy:** no changes to the upstream kernel. No `sorry`, no new axiom or a disguised Legendre assumption. This document describes independently checked arithmetic implications and finite experiments; the new rail and prefix lemmas have **not** been compiled in Lean.

## 1. The completed v0.3 FTDM audit

User-provided v0.3 output passed all 13 regression families. I re-audited each of seven shell's total/cell/wave/prime-rail counts and its ordered owner ledger. Every shell has

\[
  \#I_S = \#(\text{early small shadows})+\#(\text{higher owner hits})+\#(\text{true prime zero hits}),
\]

and every BP1 rough cell `T` has `|T| = sum_q channelHitCount(T,q) + primeCard(T)`; each rough position has either zero or one higher-owner FTDM hit. At `S=9489`: `1729 = 715 + 1014`. All four rail counts and eight spatial cell counts reconcile. The general-window example `F_[2,1000](u)=168+346u+275u²+187u³+23u⁴` also reconciles to 999 positions.

## 2. Exact four-rail capacity theorem (all valid shells and cells)

Fix `S>=33`, `I_S=[S²+1,(S+1)²−1]`, `z=floor_cuberoot((S+1)²−1)`. Let `J=[L,H]⊆I_S`, and `T_z(J)` be positions not divisible by any prime `p<=z` (proper prime-shadow rule). Source primes `Q={q:z<q<=S}` act on those survivors. For output rail `a∈G={1,5,7,11}=(Z/12Z)^×`, set

\[
R_a(J)=\#\{n\in T_z(J):n\equiv a\pmod {12}\}, \qquad
H_a(J)=\sum_{q\in Q}\#\{n\in T_z(J):q\mid n,\ n\equiv a\pmod {12}\}.
\]

The existing Stage 11 `#128` unique-owner/no-overlap theorem implies *exactly*

\[
\pi_a(J)=R_a(J)-H_a(J).
\]

Choose a source-faithful integer wheel `W` all of whose prime factors are `<=S` and `6|W`. Each actual higher-owner composite has a prime cofactor `r>S`; therefore it is automatically coprime to `W`. Define the **prospective** capacity (no primality predicate on `r`)

\[
U_{W,a}(q,J)=\#\{r>S:\ L\le qr\le H,\ \gcd(r,W)=1,\ qr\equiv a\pmod {12}\}.
\]

Then `H_a(J) <= sum_{q∈Q} U_{W,a}(q,J)`, so

\[
\boxed{\pi_a(J) \ge M_{W,a}(J):=R_a(J)-\sum_{q\in Q}U_{W,a}(q,J).}
\]

Thus a **single strictly positive rail margin certifies a prime in that rail**, even if the total whole-cell margin is nonpositive. This is a general sufficient implication, not a theorem that such a rail must exist for all `S`.

## 3. Exact prospective capacity without enumerating individual cofactors

For `b∈G`, define

\[
 \Phi_{W,b}(t)=\#\{1\le r\le t:\gcd(r,W)=1,\ r\equiv b\pmod {12}\}.
\]

It is periodic under `P=lcm(W,12)`:

\[
\Phi_{W,b}(t)=\left\lfloor\frac tP\right\rfloor\Phi_{W,b}(P)+\Phi_{W,b}(t\bmod P).
\]

All selected wheels `W=210,30030,510510` satisfy `W≡6 (mod 12)`, so `P=2W`. Their per-period `G`-rail counts are, respectively, 24, 2880, and 46080 **on each of the four rails**. The four residue classes are involutions modulo 12: `q^{-1}≡q (mod12)`. Thus an output rail `a` at source `q` forces the cofactor rail to be `b=a*q mod12`. Writing

\[
U_q=\left\lfloor\frac Hq\right\rfloor,\qquad
L_q=\max\left(S,\left\lfloor\frac{L-1}q\right\rfloor\right),
\]

we get the fully explicit **floor-prefix capacity**

\[
\boxed{U_{W,a}(q,J)=\Phi_{W,aq\bmod12}(U_q)-\Phi_{W,aq\bmod12}(L_q).}
\]

The Python engine computes `U_{W,a}` both by direct source/cofactor enumeration *and independently* via this periodic floor-prefix expression, asserting exact equality for every tested shell, cell, wheel, and rail. The periodic expression is the better Lean/HPC interface, and does not label shell candidates as primes.

The 4×4 prospective source × cofactor FTDM tensor keeps `q mod12` and `r mod12` separately, then maps into the output rail `(qr mod12)`. Actual FTDM hits from the complete bank are stored independently and are always at most the prospective tensor counts.

## 4. New finite findings

### Whole-shell rail capacities

| Shell S | Wheel | Total W margin | P_R1 | P_R5 | P_R7 | P_R11 | Positive rails |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6,715 | 210 | −1 | +14 | −9 | −25 | +19 | 2 |
| 9,489 | 210 | −70 | −29 | +8 | −19 | −30 | 1 |
| 10,000 | 210 | −1 | +29 | +3 | −4 | −29 | 2 |
| 50,000 | 210 | −1,482 | −335 | −413 | −347 | −387 | 0 |
| 50,000 | 30,030 | +84 | +57 | −23 | +49 | +1 | 3 |
| 50,000 | 510,510 | +491 | +140 | +85 | +155 | +111 | 4 |

For `S=9489, W=210`, P_R5 has **444** rough positions and **436** prospective cofactor positions, giving `pi_P_R5 >= 8`. The completed FTDM bank independently counts **265** actual P_R5 primes. The early certificate does not use that final count or cofactor primality.

### Full W210 frontier: 5,001–10,000

The prior independent W210 frontier file had `4,485` shells with a strict positive *whole-shell* margin and `515` inconclusive. The new script re-generated the cube-root rough carriers and all 4 rail capacity margins for **each of those 515**, verified that their sum agrees with the original global margin, and found:

| Outcome | Shells |
|---|---:|
| W210 whole-shell margin already positive | 4,485 |
| Whole-shell nonpositive, but at least one rail positive | 493 |
| Whole-shell all four rails nonpositive, but a rail positive in one of the two half-shells | 22 |
| Still unresolved after one spatial bisection | **0** |
| **Total finite shells with positive prospective margin** | **5,000** |

The 493 whole-shell rail successes have a rail-positivity distribution of `201` with one positive rail, `255` with two, and `37` with three. All `22` remaining shells are certified in one fixed half-shell and one rail; no higher owner source is processed for those positive certificates. `S=8529` is the first remaining case after whole-shell rail refinement: a first-half P_R7 margin of `+13` certifies prime survival.

Earlier v0.1 W210 whole-shell calculations were positive on `S=33..5000` (4,968 shells); combined with this new frontier and the kernel's `S<=32` finite prefix, the approach gives a reproducible **finite** route through `S=10,000`.

## 5. Lean theorem targets (source homes, no new hypothesis disguises)

1. `LegendreClosure.KorialFTDMFilterBank`: direct centered-channel/rail projection identity from `wOrthZ`, `channelHitCount`, modulo-12 filters; reuse already proven #125 facts.
2. `LegendreClosure.LegendreSingleSquareShellCapstone`: apply `subset_bp2_card_eq_sum_owner_fibers` to any rough cell intersected with a mod12 rail; this gives `primeCard_rail + sum ownerHits_rail = roughCard_rail` without intersections.
3. New additive module, e.g. `LegendreClosure.FTDMFourRailCofactorCapacity`: prove source/cofactor rail product law, valid cofactor wheel containment, periodic prefix count and the all-`S` lower-bound inequality `M_W,a(J) <= primeCard_rail(J)`.
4. Prove the **general** half-shell sufficient condition: if any one of eight `(half,rail)` cells has a positive lower margin, Legendre holds at this S.
5. The actual universal G6 bridge must **derive**, not assume, strict positivity for at least one such cell at every S. The first four steps are unconditional structural mathematics; step five remains the open target.

The strongest new attack is to apply #125's four-band FTDM phase orthogonality and #126's cofactor quotient-spacing/antitone bounds to a **small fixed family of eight carriers**, rather than all of the shell or arbitrary spatial refinements. We should test the uniform positivity of this eight-carrier family on larger and adversarial scales, then seek a proof that complete blockage of all eight is impossible.

## 6. Reproduction

```bash
python3 test_5UP_Stage11_FTDM_RailTensor_v0_3a.py

python3 5UP_Stage11_FTDM_RailTensor_Capacity_v0_3a.py \
  --shells 36 177 316 6715 9489 10000 50000 \
  --wheels 210 30030 510510 --cells 8 --audit \
  --out-dir rail_tensor_results

python3 5UP_Stage11_FTDM_RailHalfShell_Sweep_v0_3a.py \
  --frontier-csv w210_frontier_all_shells.csv \
  --wheel 210 --max-depth 1 \
  --out-dir rail_half_frontier
```

### Validation status

Sixteen v0.3a Python regression tests passed. The full 515-shell frontier was independently recomputed and reconciled with the user's v0.1b CSV. The seven-shell complete FTDM masks were checked against an independent prime sieve during the detailed tensor run; **the 515-shell early-certification run deliberately does not compute full FTDM prime masks or test candidate prime labels**. No new Lean source was compiled in this environment.
