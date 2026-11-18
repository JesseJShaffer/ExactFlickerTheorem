# Batch 115 — V71 Native Lean Handoff (Staged Specification)

**Parent:** C9 accepted staged receipt, 151/151 core and 4/4 consumer, V70 receiving main chain unchanged. **Next receiving stage:** C10 native residue-count caps. **Mode:** proof-target and dependency definitions only; no host compilation or axiom reports asserted for B115.

## Domain/API mapping

- `E : ℕ`, `Even E`, `6<=E`. Define z and H via the C4 cubic frontier and native `Nat.sqrt`.
- `Q E` is a `Finset ℕ` of primes z<q<=H; preserve PrimeEX/nativePrimeSupport bridge.
- `genericTriple E s q r` requires s in Q, s∤E, q in Q, r odd, q<r<=H, s|(E-q*r), and `(E-q*r)/s>H`.
- `dualPrimeAxis E s r` restricts q to z<q<=min(r-1,(E-s*(H+1))/r) and congruence q*r≡E mod s. Use safe natural-subtraction guards.
- `dualRoughAxis E s r v` replaces `Nat.Prime q` by `Nat.Coprime q (P_v)` within the identical integer interval.
- `rawGenericCard`, `dualUpper`, `dualExcess`, `dualSquareExcess`, `dualMixedExcess` are finite-cardinality or `ℤ`-safe sums.

## Proposed theorem and proof order

| Stage | Theorem/interface | Native dependencies |
|---:|---|---|
| 1 | `b115_long_cofactor_iff_product_bound` | Integer quotient, positivity, C7 intervals |
| 2 | `b115_generic_r_unit_mod_s` | C5 cofactor inverse/resonance |
| 3 | `b115_transposed_q_upper_bound` | Stage 1, q<r |
| 4 | `b115_transposed_q_residue_iff` | Stage 2, C5 inverse |
| 5 | `b115_triple_bijection_dual` | Stages 1–4 |
| 6 | `b115_raw_generic_eq_dual_prime_card` | Stage 5, Finset card |
| 7 | `b115_rough_q_subset_monotone` | Primorial divisibility |
| 8 | `b115_dual_upper_antitone` | Stage 7 |
| 9 | `b115_composite_small_factor_le_isqrt` | Elementary factorization |
| 10 | `b115_dual_full_cutoff_eq_raw` | Stages 6,9 |
| 11 | `b115_crt_q_class_unique` | C5 inverse / ZMod |
| 12 | `b115_q_prefix_signed_floor` | C6 signed interval count |
| 13 | `b115_rough_mobius_indicator` | Finset divisor inclusion–exclusion |
| 14 | `b115_crt_divisor_modulus_coprime` | s>z>v |
| 15 | `b115_dual_crt_mobius_floor` | 11–14, C10 residue cap |
| 16 | `b115_rough_composite_min_square` | Least prime divisor |
| 17 | `b115_rough_composite_depth_two` | v^3>=H, PrimeEX |
| 18 | `b115_dual_square_mixed_partition` | Stage 17, C7 square/mixed |
| 19 | `b115_mixed_t_quotient_interval` | C7 floor interval |
| 20 | `b115_mixed_t_mod_inverse` | C5 inverse, 19 |
| 21 | `b115_dual_excess_eq_square_add_mixed` | 18–20 |
| 22 | `b115_dual_margin_exact_slack` | B114 count transfer + stages 6–10 |
| 23 | `b115_margin_positive_goldbach` | B113/14 external-collision valid, C9 countercase API |
| 24 | `b115_uniform_family_to_even_goldbach` | Strict inequality family supplied by independent proof, C9 API |

## Host review and safeguards

Preserve all C9 accepted source hashes, the existing 56+6 catalog, exact native prime/exponent semantics, prime-self exceptions and same-prime resonance branch. Do not install automatically. Verify compiled theorem roster and importing-consumer applications with only allowed foundations, source hashes and no added project axioms. Run within two threads, 570 s, 7.5 GiB process-group PSS, 1 GiB reserve. B115 Python/CSV results are finite validation only.
