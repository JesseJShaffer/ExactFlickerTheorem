# ES12C research-to-Lean handoff (testing package only)

## New exact formula to investigate

For `M>=3`, `N=max(2,floor_cuberoot(2M))`, `W=prod(primes<=N)`, use disjoint source cells indexed by least prime `s>N`, with `s<=k<=M/s`. Under the strict cube condition, every `s*k` passing the two-sided PrefixMask is a semiprime whose LPF equals `s`; therefore `L=H-SUM_s C_s` is **exact**. It depends only on proper factor and modular coset arithmetic and does not ask whether the complement is prime. When `W` is too large to expand, an exact PrefixMask supports evaluation without discarding any subgroup.

Candidate Lean targets (naming for the separate development discussion only):

- `cube_prefix_composite_has_two_prime_factors`
- `source_coset_cells_pairwise_disjoint`
- `base_safe_prime_population_eq_prefix_sub_composite_cells`
- `physical_stage_coset_floor_with_source_and_cofactor_self_zeros`
- `source_semiprime_injection_into_ordered_source_cells`
- `signed_owner_support_union_and_frontier_delta`

## Do not conflate quantities

`H`: all prefix-allowable integer lower sources including small prime equality. `L`: exact prime lower-source count from H minus canonical composite subgroups. `F`: actual fresh obstructions (oracle only in tests). `U`: relaxed capped capacity without prime-source testing. `S=U-F`: arithmetic slack split into nonresonant mixed source, square source and resonant phantom. Structural twin channels are a different candidate universe.

## Audit gates

1. All local tests, source-first vs stage-first exact cell identity, and coset-floor identities pass.
2. Zero missing self-prime equality or cap-after-exclusion mistakes.
3. Full support normalization `B>=N` is verified for all tested D, before deduplicating policies.
4. No universal inequality follows from a finite test alone. The proof handoff contains formulas, explicit hypotheses, exact finite counterexamples to bad simplifications, and regression rows.
5. Preserve `M=48 ->49` and `M=8644, D=5`, both source-square and mixed cells, and all negative candidate deltas.

## Additional research bridge: exact two-semiprime rail lattice

Use the `residual_source_rail_lattice` test function in `es12c_research.py` as a finite oracle for the source/GPF coset system. Under `E<(N+1)^3`, `s,r` prime `>N`, source factor `s>max(N,B)`, and clipped `t,q` ranges, the normalized `N`-PrefixMask on `t` and `q` implies both are prime. For `s!=r`, all integer solutions lie on `t ≡ E*s^{-1} (mod r)`; for `s=r`, solutions require `r|E`. The local CRT allowed residue count is `prod_{d<=N prime}(d-1 if d|E else d-2)`; implement floor clipping instead of substituting a density estimate. This gives a second independent representation of residual cells, agreeing with both source-first and stage-first enumeration.

Candidate theorem names (for separate Lean developer): `source_gpf_rail_congruence`, `source_gpf_diagonal_resonance`, `source_gpf_local_two_channel_crt_count`, `cube_prefix_rail_implies_prime_cofactors`, `source_square_residual_eq_clipped_rail_cosets`.
