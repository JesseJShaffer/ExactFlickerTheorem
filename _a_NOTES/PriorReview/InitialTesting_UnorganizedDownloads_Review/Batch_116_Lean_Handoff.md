# Batch 116 — V71 C9/C10 Staged Lean Formalization Handoff

**Mode:** proposed Lean theorem/definition interfaces; this document is NOT a Lean build or an installed module.
**Receiving baseline:** C9 host accepted (151 core + 4 consumer); C10 ProofFix1 awaiting host after v1 interval-proof failure.
**Source policy:** do not change or overwrite any native kernel module; stage against exact accepted source hashes.

## Definitions (adapt to actual native modules, do not invent accepted names)

- `b116ShortQWeights (E q : ℕ) : ℕ`: `Finset.card` of real native physically admissible external (s,r), with positive cofactor, `s∤E`, `q<r≤H`, `Odd r`, and exactly guarded CRT divisibility.
- `b116RoughQ (E v q : ℕ) : Prop`: gcd(q, P_v)=1; q lies in (z,H].
- `b116SquareCredit E v`: sum weights over prime p, q=p², p>v.
- `b116MixedCredit E v b`: sum weights over p<t primes, v<p≤b, z<pt≤H.
- `b116ResidualHigher E v`: weights of rough composite q with at least three prime factors, counted with multiplicity.
- `b116CertifiedQCap E v b`: weighted rough q sum minus disjoint square and mixed credit; carry signed integer conversion before subtraction if appropriate.
- `b116CertifiedExternalMargin E u v b`: inherited L2,K,F,R,C_ext certificate with this new upper cap.

## Proposed proof stages

| Stage | Proposed declaration | Proof obligation | Track |
|---:|---|---|---|
| 1 | `b116_external_owner_q_weight_nonneg` | W is Nat/cardinality | A/C |
| 2 | `b116_external_odd_crt_root_unique` | odd root mod 2s, s∤E, s∤q | A/BC |
| 3 | `b116_physical_r_prefix_interval` | q<r≤H, long-cofactor clip | BC |
| 4 | `b116_empty_physical_interval` | empty and negative C guard | BC |
| 5 | `b116_exact_r_floor_card` | signed floor count equals finite owner fiber | A/BC |
| 6 | `b116_transposed_generic_count` | sum over prime q of W equals N_gen_raw | C/BC |
| 7 | `b116_aux_rough_count` | sum over integer q of W matches v-rough predicate | A/C |
| 8 | `b116_aux_rough_monotone` | v cutoff inclusion | A |
| 9 | `b116_aux_sqrt_exact_prime` | composite q≤H has small factor | A |
| 10 | `b116_lpf_unique` | least prime factor and multiplicity classification | C |
| 11 | `b116_square_credit_disjoint` | square q cannot be prime | C/C7 |
| 12 | `b116_mixed_credit_disjoint` | p<t unique ordering | C/C7 |
| 13 | `b116_higher_composite_disjoint` | ≥3 factors separate | C |
| 14 | `b116_four_species_weight_partition` | total rough weight split | C/BC |
| 15 | `b116_mixed_credit_frontier_monotone` | b inclusion | C |
| 16 | `b116_corrected_q_cap_bound` | N_gen≤U116≤U115 | BC |
| 17 | `b116_corrected_cutoff_monotone` | v inclusion after correction | BC |
| 18 | `b116_high_composite_zero_of_cube` | v³≥H excludes ≥3 factors | A/C |
| 19 | `b116_full_semiprime_credit_exact` | complete correction recovers prime q | A/C |
| 20 | `b116_residual_tail_support` | q>(b)² for mixed residual | C |
| 21 | `b116_residual_phase_geometry_cap` | explicit arithmetic ceil tail bound | BC |
| 22 | `b116_certified_margin_difference` | M*=M+residual | BC/F |
| 23 | `b116_goldbach_positive_of_certified_margin` | B114/Track F conditional Goldbach | F |
| 24 | `b116_native_c9_c10_importing_consumer` | prove actual native theorem application, audit axioms | BC/F |

## Host acceptance contract

1. Preserve accepted C9 exact sources; only use newly host-approved C10 source if its ProofFix1 receipt is verified.
2. Check the original 62-entry A0–A7 catalog, native definitions, owner filters, prime-self exceptions, endpoint clips, and parity against the actual host imports.
3. Stage with two Lean threads, ≤570 seconds, process PSS≤7.5 GiB with ≥1 GiB host reserve.
4. Require explicit compiling `.olean`, complete `#print axioms` roster and a downstream consumer with no additional project axioms.
5. Separate a future universal strict-margin theorem from the conditional implication here.

