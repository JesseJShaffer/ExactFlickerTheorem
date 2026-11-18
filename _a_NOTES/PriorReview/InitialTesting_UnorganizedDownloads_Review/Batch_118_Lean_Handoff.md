# Batch 118 — V71 Lean Handoff: Exact CRT Boundary Bits and Adaptive Certificates

**Status:** PROPOSED SOURCE, NOT HOST COMPILED. Receiving baseline: V71 C10 ProofFix1 accepted in isolated staging (168 core + 4 consumer reports, installed=false). C11 Raw/Q*/J lower floors planned; do not import invented C11 accepted declarations.

## Interface design

Define a finite physical CRT phase record with fields E,q,s,H, z, q>0, s odd prime, s∤E, coprime q s, R=min(H,(E−s*(H+1))/q) when numerator positive, `q<R`, period=2*s, `beta` the canonical odd lift, `L=R−q`, `k=L/(2*s)`, `h=L%(2*s)`, `gamma=(beta−(q+1))%(2*s)`. Use separate `Nat` and `Int` helper lemmas for signed floors; preserve empty interval and `Nat` subtraction semantics explicitly.

The finite phase set of uncredited short composite owners must be defined through an **independent arithmetic predicate** for B117 q factorization classes, not by testing a Goldbach witness or smuggling in a direct prime-count identity. Require actual physical endpoints, parity, q=s/shared-factor resonance exclusions, and the long-cofactor bound in the bridge to V71.

## 24 candidate declarations (not accepted)

1. `b118_odd_root_unique` — stage proposed; dependency: integer parity / ZMod.
2. `b118_external_physical_upper` — stage proposed; dependency: integer parity / ZMod.
3. `b118_empty_physical_interval` — stage proposed; dependency: integer parity / ZMod.
4. `b118_odd_crt_phase_exists` — stage proposed; dependency: integer parity / ZMod.
5. `b118_odd_crt_phase_unique` — stage proposed; dependency: integer parity / ZMod.
6. `b118_signed_floor_occupancy` — stage proposed; dependency: finite interval arithmetic.
7. `b118_euclidean_interval_split` — stage proposed; dependency: finite interval arithmetic.
8. `b118_phase_first_offset` — stage proposed; dependency: finite interval arithmetic.
9. `b118_full_wheel_one_hit` — stage proposed; dependency: finite interval arithmetic.
10. `b118_residual_wheel_bit` — stage proposed; dependency: finite interval arithmetic.
11. `b118_crt_root_exact_binary` — stage proposed; dependency: finite interval arithmetic.
12. `b118_odd_root_count_nonneg` — stage proposed; dependency: finite interval arithmetic.
13. `b118_root_count_ge_cycles` — stage proposed; dependency: finite interval arithmetic.
14. `b118_root_count_le_ceiling` — stage proposed; dependency: finite interval arithmetic.
15. `b118_phasefree_exact_slack` — stage proposed; dependency: finite interval arithmetic.
16. `b118_finite_phase_sum_exact` — stage proposed; dependency: Finset counting and elementary inequalities.
17. `b118_finite_phase_misses` — stage proposed; dependency: Finset counting and elementary inequalities.
18. `b118_phase_subset_upper` — stage proposed; dependency: Finset counting and elementary inequalities.
19. `b118_phase_subset_mono` — stage proposed; dependency: Finset counting and elementary inequalities.
20. `b118_phase_subset_all_exact` — stage proposed; dependency: Finset counting and elementary inequalities.
21. `b118_raw_odd_carrier_card` — stage proposed; dependency: Finset counting and elementary inequalities.
22. `b118_raw_carrier_fixed_cutoff_transport` — stage proposed; dependency: Finset counting and elementary inequalities.
23. `b118_hybrid_capacity_conditional` — stage proposed; dependency: accepted V71 C10 + independently proved native floors.
24. `b118_even_target_exclusion_consumer` — stage proposed; dependency: accepted V71 C10 + independently proved native floors.

## Suggested proof order

Prove `phase_first_offset`, the `k+bit` occupancy, and the exact defect `ceil(L/m)−N=1[h>0 ∧ gamma≥h]` before any physical-owner bridge. Then prove the hybrid set monotonicity for `Finset` sums. Only after the abstract arithmetic is accepted attach the native C10/C11 predicates and the C9 even-target countercase consumer. Keep E=4 separate in the final all-even wrapper.

**Host rules:** developer machine `~/Fork/FiberSpaceCombined`; two threads, ≤570 seconds, ≤7.5 GiB process-group PSS, ≥1 GiB reserve; no main chain edits or installed-true claims until exact source/axiom/consumer verification. Separate full catalog and source hashes from arithmetic research scripts; do not edit earlier Drive records.

## Validation obligation

Crosscheck the complete 998-even-target small oracle, 44 independent divisor/factor weights, and representative E=10,000 and 56,000,002 residual/partial-phase ceilings. These finite tests are diagnostics and do not replace the arithmetic proof script.
