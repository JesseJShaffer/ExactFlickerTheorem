# Batch 114 — Lean V71 Signed-Phase and External Collision Handoff

**Status:** mathematically specified definitions and theorem statements; host compilation and axiom auditing to be performed after controlled import. Accepted parent: isolated staged V71 C8 (137/137 core, four consumer) per https://drive.google.com/file/d/1OpvosahYgk2nJv6pGebMrLdWIzPjBqcA/view. C9 source-prepared, awaiting host compilation per https://drive.google.com/file/d/1_o0Xu2Cz_qEeAG7J_OEHpdczjXkLowa2/view. No existing module edited.

## Native inputs and guards

- `Nat.Prime q`, `Nat.Prime s`, `q ≠ s`, `¬s ∣ E`; `q,s∈Q(E)` with `z<q,s≤H`.
- Positive physical interval `lo=q+1`, `hi=min H ((E-s*(H+1))/q)` after proving positivity of the natural numerator, or use `Int` throughout to avoid truncation.
- `beta` is the unique odd residue modulo `2*s` compatible with `E*q⁻¹ mod s` under the coprime proof; preserve the `s∣E` and `s=q` exceptional branches independently.
- `signedFloorCount` is an integer difference of floors on `[lo,hi]`, with separate `hi<lo` empty clause; in `Nat` an extra proof of nonnegative subtraction is needed.
- `localPhase : ℚ`, `groupPhase : ℚ` and `sumPhase : ℚ` keep exact rational numerators; avoid Real approximations.
- `retainedGeneric`, `genericSieveLoss`, `retainedExceptional`, `shortCollisionExternal`, `shortCollisionResonant` use *exact* B112/B113 triple filters including properness, prime-self and reflection key.

## Ordered theorem specifications

| Stage | Suggested Lean export | Mathematical content | Native bridge |
|---:|---|---|---|
| 1 | `b114_generic_residue_inverse` | Invert q modulo s, q≠s, s∤E | accepted C5 |
| 2 | `b114_unique_odd_residue` | Odd-lift equivalence modulo 2s | V71 C5/C6 |
| 3 | `b114_generic_physical_interval` | Correct signed lo/hi and long cofactor | C7/C8 |
| 4 | `b114_empty_interval_count` | hi<lo implies empty | C6 |
| 5 | `b114_floor_progression_count` | Cardinal equals signed floor difference | C6 |
| 6 | `b114_floor_fractional_discrepancy` | N=L/m+Δ exactly over ℚ | C6 |
| 7 | `b114_phase_abs_lt_one` | -1<Δ<1 | arithmetic |
| 8 | `b114_subperiod_phase_boolean` | L<m ⇒ N=0 or N=1 | C6 |
| 9 | `b114_full_period_phase_zero` | m∣L ⇒ Δ=0 | C6 |
| 10 | `b114_grouped_modulus_integer_numerator` | d_s=2sN_s−L_s ∈ℤ | Track A/BC |
| 11 | `b114_grouped_phase_rational` | d_s/(2s) is exact group discrepancy | Track BC |
| 12 | `b114_global_raw_eq_mean_add_discrepancy` | Σ raw = ΣL/(2s)+ΣΔ | Track BC |
| 13 | `b114_generic_loss_partition` | raw = retained+rejected | Track C |
| 14 | `b114_exceptional_split` | generic and exceptional disjoint | C5 |
| 15 | `b114_A1_eq_mean_phase_loss_resonance` | A1=μ+Δ−F+R | Track BC |
| 16 | `b114_external_short_root_unique` | q>z and n<z, at most one external root | C5 |
| 17 | `b114_external_q_dvd_E_has_no_short_root` | q∣E annihilates external root when q∤B | C5 |
| 18 | `b114_collapse_exact_owner` | u≥u† ⇒ D=A1−CS | B112/B113 proposed bridge |
| 19 | `b114_external_owner_upper` | D≤A1−CS_ext | B113 |
| 20 | `b114_exact_external_margin_identity` | L2−K−A1+CS_ext equals signed expression | Track BC/F |
| 21 | `b114_signed_external_positive_witness` | positive signed expression ⇒ G(E)>0 | native goldbachSet |
| 22 | `b114_even_target_countercase_exclusion` | 2M not in countercase under certified strict margin | C8/C9 planned |

## Proof policies

Every theorem shall be proved over its full stated mathematical domain and compiled by the user's pinned host toolchain. Audit each exported theorem's axioms and consuming proofs; only accepted foundations `propext`, `Classical.choice`, `Quot.sound` are permitted. Do not conflate a conditional implication with independently proving its antecedent. Preserve the exact `UnitProgression.goldbachSet`, native PrimeEX support, upper/lower prefix masks, cofactor primality and resonance exceptions. Source changes, if any, are new isolated versioned modules. Resource default: two Lean threads, 570 seconds, ≤7.5 GiB PSS and ≥1.0 GiB reserve.
