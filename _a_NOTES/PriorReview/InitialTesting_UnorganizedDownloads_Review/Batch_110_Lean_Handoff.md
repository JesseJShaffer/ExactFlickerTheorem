# Batch 110 — Lean/V69 Formalization Handoff

**Mode:** staged definitions/theorem interfaces for the existing FiberSpace/V69 kernel. **Custody:** predecessor modules and Drive archives remain read-only. **Compilation checkpoint:** to be recorded by the host after integration and `#print axioms`.

## Native definitions

- `z (E : ℕ) := Nat.ceilCubeRoot E` and `H E := Nat.sqrt (E-3)` using the existing kernel's exact integer cube-root definition.
- `tailQ E : Finset ℕ` with `Nat.Prime q ∧ z E < q ∧ q ≤ H E`.
- `shortOwners E d := (tailQ E).filter (fun q => q ∣ d ∧ q < d/q ∧ d/q ≤ H E)`.
- `longOwners E d := (tailQ E).filter (fun s => s ∣ d ∧ H E < d/s)`.
- `oddTripleSet E u w` is exactly the Batch 109 inherited finite set (including prime support for exceptional phases).
- `physicalKey E τ := min (τ.q*τ.r) (E-τ.q*τ.r)`; carry a proof `τ.q*τ.r < E` before natural subtraction.
- `fiberMultiplicity E u w (x : ℕ) := ((oddTripleSet E u w).filter (fun τ => physicalKey E τ = x)).card`.
- `Aj E u w j := ∑ x in physicalKeys E u w, Nat.choose (fiberMultiplicity E u w x) j` with `x` from the physical image.
- `N4 E u w := (physicalKeys E u w).filter (fun x => fiberMultiplicity E u w x = 4) |>.card`.
- `quadraticCeiling E u w := Aj E u w 1 - (Aj E u w 2 + 1)/2` as Nat with a justified lower bound; use ℤ in signed capacity arithmetic.
- `doubleShortGeomCeiling E u := # {(q1,q2,m) : q1<q2 in Q, m odd, 3≤m<z, q2<m*q1, m*q2≤H, gcd(m,P_u)=1}`.

## Dependency-driven theorem staging

| Stage | Lean theorem specification | Arithmetic argument | Track |
|---:|---|---|---|
| 1 | `tailQ_card_prime_depth_le_two` | Three Q prime factors exceed z³≥E | A/C |
| 2 | `short_long_disjoint` | Quotient d/p at most H versus greater than H | BC |
| 3 | `short_add_long_card_le_two` | Finset disjoint union and tail depth | BC |
| 4 | `oriented_triples_sub_product` | Owner triple injection into S(a)×T(b) | C/BC |
| 5 | `two_orientations_rigid_singleton` | Both S(d),T(d) inhabited implies singleton | B/BC |
| 6 | `double_short_factorizes` | a=m*q1*q2, odd 3≤m<z | C |
| 7 | `double_short_sieve_equiv` | gcd(m*q1,P_u)=gcd(m*q2,P_u)=gcd(m,P_u) | A/BC |
| 8 | `double_short_multipliers_composite` | r=m*q_i with m>1 | C |
| 9 | `double_short_exceptional_columns` | s∣E prime support removes composite r | B/BC |
| 10 | `oriented_fiber_spectrum` | Counts 0,1,2,4 by short cardinal | C/BC |
| 11 | `physical_fiber_spectrum` | Mirror singleton plus oriented spectrum | B/BC |
| 12 | `physical_fiber_card_le_four` | M∈{0,1,2,4} | BC |
| 13 | `choose_three_eq_four_choose_four` | Four-case binomial evaluation | BC |
| 14 | `physical_fourth_order_occupancy_exact` | D=A1−A2+3A4 with integer casts | BC |
| 15 | `double_owner_card_extract` | N2=A2−6A4 | C/BC |
| 16 | `physical_quadratic_occupancy_upper` | D≤A1−ceil(A2/2) | BC |
| 17 | `physical_quadratic_slack_exact` | U2−D=floor(N2/2) | BC |
| 18 | `complete_multiplier_quadruple_zero` | u≥floor(sqrt H) forces r prime | C |
| 19 | `complete_cofactor_quadruple_zero` | w=z forces long t prime | C |
| 20 | `four_owner_multiplier_factorization` | E=mq1q2+ns1s2 | C |
| 21 | `four_owner_disjoint_prime_pairs` | Shared prime gives E-divisor exceptional phase | B/C |
| 22 | `four_owner_crt_unique_root` | m ≡ E*(A⁻¹) mod B, m<z<B | B/BC |
| 23 | `four_owner_crt_exact_criteria` | Short/long and two small sieve conditions | B/BC |
| 24 | `four_owner_geometric_ceiling` | Inject quadruple fibers into (q1,q2,m) | BC |
| 25 | `physical_hybrid_upper` | Combine quadratic and geometric upper bounds | BC |
| 26 | `Goldbach_of_quadratic_margin` | G=L₂−C_z; C_z≤K+U₂ | F |
| 27 | `Goldbach_of_hybrid_margin` | G=L₂−C_z; C_z≤K+Uhybrid | F |

## Verification and files

Use the packaged `b110_core.py` twice (`--method direct --oracle4` and `--method crt`) and `b110_geom_bound.py` plus `b110_fourpair_crt_oracle.py` against immutable Batch 109 snapshots. Expected counts: 512 targets, 4,059 matching rows, 44,649 matching numeric fields, 157 multiplier-oracle matches and 45 independent four-pair joins. Regression cases: E=154,182,432,10000,100000,1000000,2000000,5000000,10000000,10500002,20000002,56000002. Use bounded runs ≤570 seconds and memory <8 GiB; preserve logs. Host will integrate new modules via versioned staging, compile with `lake build` and record `#print axioms` outputs.

## Constructive closure theorem target

Define explicit `uSelected E`, `wSelected E`, `E0`, a lower `L2Lower E`, and an upper `B110Upper E` satisfying `L2Lower E ≤ L₂ E`, `K E + quadraticCeiling E (uSelected E) (wSelected E) ≤ B110Upper E`, and `L2Lower E > B110Upper E` for every even E≥E0. Finite `[4,E0)` certificates are checked with the host's independent arithmetic pipeline.
