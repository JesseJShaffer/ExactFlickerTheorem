# Batch 106 — V69 / Track B–C–BC–F Lean Handoff

**Status:** arithmetic theorem specifications and finite audit fixtures prepared for staged Lean implementation.
**Versioning:** Add new modules alongside installed kernel modules and follow the registered custom source routing. Preserve original files and record each build/axiom audit.

## Definitions

- `cubeCeil E` and `H E = Nat.sqrt (E-3)`; `Q E : Finset ℕ` for tail primes `z<q≤H`.
- `smallPrimorial w` with empty product equal to 1; `isWheelSurvivor E w n := Nat.Coprime n (smallPrimorial w)`.
- `primeSupportedTriples E w : Finset (ℕ × ℕ × ℕ)` with prime q,r,s∈Q, `q<r`, `q*r<E`, `s ∣ E-q*r`, quotient `t>H`, and `isWheelSurvivor E w (E-q*r)`.
- `V106 E w := card primeSupportedTriples E w`.
- `B106 E w := V106 E w + N21square E + 3*N22 E`.
- For prime progression phase, `phi M`, finite interval `I q s E`, `unitResidues M`, `selectedResidues E q s w`, `piI M a`, and integer discrepancy `D := phi*MCount − W*Pi` (encode as ℤ to preserve signed values).

## Ordered theorem program

| Stage | Lean-spec name | Mathematical obligation | Relation |
|---:|---|---|---|
| 1 | `longOwner_factor_bound` | `t=(E-q*r)/s`, `t>H` gives `t<z²` | Track A |
| 2 | `tail_prime_r_coprime_wheel` | `r∈Q` implies coprime to `P_w` | B/C |
| 3 | `wheel_survivor_quotient_iff` | `gcd(t,P_w)=1 ↔ gcd(s*t,P_w)=1` | B |
| 4 | `prime_supported_owner_finite` | Full triple set is finite | C |
| 5 | `prime_supported_subwheel_owner` | Injection into B105 integer-root wheel | C/BC |
| 6 | `V106_le_Ulong` | `V106≤U_long` | BC |
| 7 | `V106_antitone_cutoff` | `w≤v≤z ⇒ V106(E,v)≤V106(E,w)` | BC |
| 8 | `long_cofactor_rough_iff_prime` | `H<t<z²` and wheel-z roughness characterize prime t | C |
| 9 | `V106_full_eq_N21large` | `V106(E,z)=N21large` | C |
| 10 | `Ulong_sub_V106_composite_r_count` | Exact complement of the prime-supported integer-root set | BC |
| 11 | `B106_ge_Cz` | `Cz≤B106(E,w)` | BC |
| 12 | `goldbach_of_B106_pos` | `L2>B106 ⇒ 0<G` | F |
| 13 | `q_eq_s_target_divisor` | shared-owner q=s iff q divides E | C |
| 14 | `q_ne_s_mod_root` | external CRT root modulo s | B |
| 15 | `external_target_resonance_r_eq_s` | for s divides E, only prime r=s | B/C |
| 16 | `wheel_reduced_class_card` | `W_w(E)=∏(p−2+indicator)` | B |
| 17 | `wheel_reduced_class_density` | `W_w/phi(sP_w)` exact product | B |
| 18 | `wheel_density_prime_step` | adjoining p multiplies by `(p−2+indicator)/(p−1)` | B |
| 19 | `pi_interval_partition` | sum over reduced residue classes equals Π_M(I) | B |
| 20 | `prime_phase_discrepancy_zero_sum` | signed prime-class deviations cancel over all units | B/BC |
| 21 | `selected_prime_phase_decomp` | `phi*MCount=W*Pi+D` over selected classes | BC |
| 22 | `selected_prime_phase_delta_bounds` | elementary positive/negative discrepancy interval | BC |
| 23 | `V106_three_channel_phase_sum` | regular, shared, target-divisor resonance exact partition | BC |
| 24 | `B106_pos_margin_certificate` | integrate into existing V69 physical carrier kernel | F |

## Arithmetic encoding guidance

- Use `ℤ` for the scaled discrepancy `D = phi(M)*N - W*Pi`, then move to `ℚ` for exact average fractions.
- Use integer-equality CRT phase tables instead of floating-point density for proof kernels.
- Prove single-owner uniqueness and physical interval endpoints first; then finite-set injection and cardinality.
- Preserve E=154 and 182 diagonal, E=396 same-owner, E=432 square, E=442 external E-divisor resonance fixtures.
- Guard `Nat` subtraction for `q*r<E`, `s∣E−q*r`, and positive quotient `t`.
- Use locally configured Mathlib imports and registered project source routing; staged builds should capture `lake build`, proof-placeholder scans, and `#print axioms`.

## Numerically certified regression fixtures

| E | L2 | B106(E,0) | Margin | G |
|---:|---:|---:|---:|---:|
| 154 | 9 | 3 | +6 | 6 |
| 182 | 8 | 4 | +4 | 5 |
| 396 | 24 | 4 | +20 | 20 |
| 432 | 20 | 1 | +19 | 19 |
| 442 | 16 | 4 | +12 | 12 |
| 10000 | 139 | 33 | +106 | 127 |
| 100000 | 913 | 340 | +573 | 808 |
| 1000000 | 6328 | 3535 | +2793 | 5398 |
| 2000000 | 11248 | 6538 | +4710 | 9716 |
| 5000000 | 24457 | 14987 | +9470 | 21286 |
| 10000000 | 44643 | 28317 | +16326 | 38804 |

## Uniform analytic next lemma

For a constructed `w(E)` and threshold `E0`, derive a uniform lower bound for L2 together with an upper bound for the prime-support class-average term and the aggregate positive selected discrepancy, such that `L2(E)>B106(E,w(E))` for every even E≥E0. Combine with the finite complement, including E=4.

## Test plan / source integrity

1. Run the supplied main Python 106 script (504 target population, 2 independent enumeration orientations and independent physical SPF oracle) with `--max-seconds 570` and less than 8 GiB RAM.
2. Run the independent prime-phase discrepancy script and test scaled integer equalities and 97 explicit zero-sum partitions.
3. Reconcile the predecessor B105 wheel and the 501 inherited targets by sha-verified source copies.
4. Add versioned Lean modules only; capture build jobs and checked axioms on acceptance.
5. Use a segmented-factor approach for optional 20–80 million stress continuation.
