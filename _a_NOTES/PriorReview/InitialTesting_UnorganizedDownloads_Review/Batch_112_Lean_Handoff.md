# Batch 112 — V71/Track BC/C/F Lean Mathematical Handoff

**Stage:** source-independent theorem specifications for host implementation; use the currently accepted V71-C7 staging as a reference with V70 protected installed parent. **Host evidence:** C7 113/113 core and four consumer axiom reports, staged only. **Conservation:** preserve all V71 accepted source hashes and the unchanged 56+6 proposal register.

## Precise predicates

Reuse native physical midpoint `M=E/2`, `v71_c4` canonical cutoff (check equality with the present z convention and small-midpoint exceptions), `tailQ`, native `PrimeEX`, native upper/lower C7 cofactor interval slots, `v71_c5` modular inverse/resonance guards, `v71_c6` signed interval floor transport. The B112 source-level owner triples remain exactly `q,s∈Q`, `q<r≤H`, r odd, `b=E−qr>0`, `s|b`, `b/s>H`, `gcd(r,P_u)=gcd(b,P_w)=1` and prime r in both exceptional branches `q=s` or `s|E`. Preserve actual modulo, primality and physical clipping predicates throughout the bridge.

Use natural subtraction only with explicit proofs of positivity; signed counts in `ℤ` simplify `D=A1−CS`. Define `q0` conditionally on Q nonempty, and `q1` only with a two-element cardinality hypothesis.

## Ordered theorem specifications

| Stage | Candidate Lean theorem | Statement and arithmetic proof core | Track |
|---:|---|---|---|
| 1 | `b112_height_lt_cube_square` | H<z² from E≤z³ and H²≤E−3 | A/C4 |
| 2 | `b112_tail_q0_gt_sqrtH` | q0>z>√H | A/C |
| 3 | `b112_cutoff_le_prime_complete` | u†=H/q0<√H and u†≤z | BC |
| 4 | `b112_cutoff_double_short_le` | uT=H/q1≤u† | C/BC |
| 5 | `b112_short_long_mixed_factorization` | d=m q s, s<q, odd 3≤m<z | C |
| 6 | `b112_mixed_multiplier_le_cutoff` | ms≤H gives m≤u† | BC |
| 7 | `b112_mixed_sieved` | prime divisor of m ≤u excludes r=ms | BC |
| 8 | `b112_cross_orientation_zero` | both orientations entail mixed endpoint | MUR/BC |
| 9 | `b112_double_short_factorization` | d=m q1 q2, mq2≤H, m≥3 odd | C |
| 10 | `b112_shared_long_zero_at_uT` | m≤uT implies r composite is excluded | BC |
| 11 | `b112_four_owner_zero_at_uT` | every four-owner contains CT edge | BC |
| 12 | `b112_collision_collapse_card` | D=A1−CS when u≥u† | BC |
| 13 | `b112_fiber_one_two_only` | fiber spectrum {0,1,2}; double =CS | C/BC |
| 14 | `b112_dual_long_multiplier` | b=n s1s2 with 3≤n<z and ns1>H | C/C7 |
| 15 | `b112_long_double_sieved_at_full_z` | a prime of n divides b and ≤z | C/C7 |
| 16 | `b112_short_edge_zero_full_w` | w=z implies CS=0 | BC |
| 17 | `b112_cross_four_zero_full_w` | mixed/four endpoints removed | BC |
| 18 | `b112_full_w_physical_card` | D=A1−CT | BC |
| 19 | `b112_two_axis_singleton_card` | u≥u† and w=z imply D=A1 | BC |
| 20 | `b112_dual_root_external_equiv` | q|(E−nB) iff n=E·B⁻¹ mod q | C5/BC |
| 21 | `b112_dual_root_unique` | 0<n<z<q gives at most one | C5/BC |
| 22 | `b112_dual_root_resonance` | q|B implies q|E, preserve prime-self | C5/BC |
| 23 | `b112_CS_factor_sum` | product nB and short q injection onto CS edges | C7/BC |
| 24 | `b112_prime_floor_same_wheel` | P_u†=P_prevPrime(u†) | A/BC |
| 25 | `b112_collapsed_goldbach_certificate` | L2>K+A1−CS -> G>0 | F |
| 26 | `b112_two_axis_goldbach_certificate` | L2>K+A1 -> G>0 for u≥u†, w=z | F |
| 27 | `b112_downstream_native_consumer` | Apply exact midpoint, native cofactor screens, physical-quotient and certificate theorems | All |

## Compilation/acceptance procedure

Implement as new versioned files under the receiving kernel's actual source routing. Compile with pinned toolchain, two threads, ≤570 seconds per stage, ≤7.5 GiB process-group PSS and ≥1 GiB host reserve. Require `#print axioms` for every public theorem and an importing consumer. Record exact source digest, full log, axiom roster, physical-guard equivalence and V70 protected-parent hashes. This handoff contributes specified mathematics; host acceptance is recorded only from actual host results.

## Most direct mathematical integration

C7's `v71C7UpperCofactors` and `v71C7LowerCofactors` provide exact guarded interval cells. Use C5 same-prime resonance and explicit modular inversion to express the B112 shared-short C_S sum; C6 signed floor transport supports short physical-prefix bounds. The next capacity estimate must carry the native source mask, upper prefix, prime self-exception, parity, and signed endpoint boundaries. Preserve the separate arithmetic interface for Goldbach carrier G and the native `UnitProgression.goldbachSet` bridge.
