# 5UP Stage 11 — W210 Initial-Margin Frontier, Ordered Void Release, and Wheel-Eligibility Relaxation (v0.1b)

## Source and scope

- User local run of v0.1: `S=33..5000`; output includes default additional focus shell `S=10000`.
- Current Stage 11 source: `LegendreClosure/LegendreSingleSquareShellCapstone.lean` (#128), especially `subset_bp2_zero_self_overlap_and_exact_owner_witness`, `subset_bp2_card_eq_sum_owner_fibers`, and `prime_in_subset_of_owner_budget_lt`.
- Independent experiment: `5UP_Stage11_W210_ShallowRelease_Frontier_v0_1b.py`, with its own Eratosthenes prime-source generator and exact integer arithmetic; `S=5001..10000`.
- This is finite arithmetic research, **not an unconditional proof of Legendre, nor a Lean-compiled G6 producer**.

## Genuine prospective upper bound

For complete physical shell `I_S=[S²+1,(S+1)²−1]`, take `z=floor_cuberoot((S+1)²−1)` and `R_z` the integers with no prime divisor `<= z`. The Stage 11 source proves that every composite in `R_z` has the unique form `n = q*r` with distinct primes `z<q<=S<r`, `q=LPF(n)`.

For a wheel `W`, the cofactor-capacity bound is

`U_W(q,S) = #{ r : r>S, S²<q*r<(S+1)², gcd(r,W)=1 }`.

Provided every prime divisor of `W` is `<=S`, each actual prime cofactor `r>S` passes the wheel screen. Therefore

`primeCount(I_S) >= |R_z| - sum_{prime z<q<=S} U_W(q,S) =: L_0(W,S)`.

The inequality is **noncircular**: no primality oracle for candidate cofactors `r` is used to evaluate `U_W`. It can be negative or zero (inconclusive).

At successive owner prime `q`, with `D_q` newly struck actual rough-void coordinates, let `L` be the remaining prospective margin. The exact stagewise identity is

`L_next - L_prev = U_W(q,S) - |D_q| >= 0`.

If any intermediate margin becomes strictly positive, the shell contains a prime, even though the remaining owners are not resolved. This is a finite sufficient certificate.

## Corrected wheel eligibility (important)

The initial v0.1 research code accepts a wheel only if all of its prime factors are `<=z`. The provided v0.1 Lean candidate also uses `(hWheel : forall p, prime p -> p divides W -> p <= z)`.

But Stage 11 already supplies `r>S` and prime `r`, so the proof only requires prime factors `p|W` to satisfy `p<=S`. The original `p<=z` restriction was **unnecessarily strong**. The resulting upper-screen inequalities remain valid even if a wheel includes primes in `(z,S]` (or, owner-by-owner, primes strictly below the lower bound on that owner's cofactor interval).

`LegendreOrderedVoidCofactorWheelCapacity_v0_2_UNCOMPILED.lean` is a minimally changed research candidate replacing those wheel hypotheses with `p<=S`. It is **not kernel-tested**, and the extra original hypothesis `z<=S` is retained only for API compatibility.

A full wheel up to `S` could effectively test primality, so a universal G6 strategy must keep the screen depth small/controlled instead of increasing it until the answer becomes tautological.

## Independent frontier: S=5001..10000

- Range: **5,000** complete square shells.
- Initial W210 strict positives: **4,485**.
- Initial W210 nonpositives: **515**.
- **All 515 nonpositives recover a strictly positive prospective margin after at most 14 consecutive owner stages.**
- First W210 nonpositive: **S=6715**, `z=355`, `|Rz|=1258`, `U210=1259`, `L0=-1`.
- First release: `q=359`, `Uq=9`, `|Dq|=4`, release `5`, new margin **+4**.
- Worst initial margin: **−70 at S=9489**, `z=448`, `Rz=1729`, `U210=1799`; becomes **+6** at `q=541` after **14 stages**.
- User-supplied focus shell S=10000: `L0=-1`; `q=467` releases `10−4=6`, giving **+5**.
- Combine with the original W210 result (4,968 initial positives at S=33..5000): among S=33..10000 there are 9,453 initially positive shells and 515 recovered by owner release. Stage 11 also has an independent finite prefix for S=1..32.

Depth distribution for the 515 initially inconclusive shells:

| Consecutive owner stages to first strict positive | Count |
|---:|---:|
| 1 | 138 |
| 2 | 122 |
| 3 | 90 |
| 4 | 68 |
| 5 | 32 |
| 6 | 33 |
| 7 | 10 |
| 8 | 10 |
| 9 | 4 |
| 10 | 5 |
| 11 | 1 |
| 12 | 1 |
| 14 | 1 |

Thus 418/515 (81.2%) recover within four owner stages, and 483/515 (93.8%) within six. This is a **finite observed bound**, not a claim that six or fourteen stages suffice for every `S`.

## Bigger admissible cofactor wheels, same initial rough set

The more permissive, mathematically valid wheel rule gives the following directly recomputed prospective margins:

| S | Rough Rz | W210 | W2310 | W30030 | W510510 | W223092870 |
|---:|---:|---:|---:|---:|---:|---:|
| 33 | 15 | 10 | 10 | 10 | 10 | 10 |
| 177 | 51 | 19 | 22 | 25 | 28 | 30 |
| 6715 | 1258 | -1 | 131 | 216 | 288 | 379 |
| 6900 | 1290 | -11 | 104 | 183 | 251 | 357 |
| 9489 | 1729 | -70 | 89 | 218 | 300 | 435 |
| 10000 | 1809 | -1 | 171 | 296 | 374 | 497 |

The larger wheels provide stronger upper bounds, but their larger screen size itself must be accounted for in any complexity or uniformity claim. All listed wheel prime factors are at most the corresponding `S`.

## Verification ledger

1. The nine tests in the user's original v0.1 package passed locally on the user's machine (reported by user).
2. The independent v0.1b script uses a separately implemented prime sieve and wheel formula; it processed all S=5001..10000 without using candidate-cofactor primality.
3. Four critical first-positive checkpoints (S=6715, 6900, 9489, 10000) match the original v0.1 engine's exact owner-stage calculation; additional selected shells were cross-checked against its finite prime oracle.
4. The seven small supplementary v0.1b regression checks pass.
5. The v0.2 wheel eligibility is mathematically justified by `r>S` and has **not yet been compiled in Lean**.

## Next Lean mathematical target (G6)

Add a stagewise residual subset `T_Q` to Stage 11's existing `prime_in_subset_of_owner_budget_lt`. Prove: the remaining higher owner fibers (for `q>Q`) inject into wheel-admissible cofactor slots; the margin increases by `U_q - newlyClosed_q`; any strict positive margin implies a shell prime. Do not assert the universal existence of a positive stage as an axiom/hypothesis: the point of G6 is to *produce* that result.

The hard problem remains a **uniform structural bound** on either the needed cofactor-screen complexity or the number/amount of owner-capacity releases. Finite successes do not establish such a bound.
