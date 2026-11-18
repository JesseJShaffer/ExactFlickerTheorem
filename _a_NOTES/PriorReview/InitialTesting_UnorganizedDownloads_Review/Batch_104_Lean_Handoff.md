# Batch 104 — V69 / Track C–BC–F Lean handoff

**Mathematical scope:** Formalize the exact universal theorems proved arithmetically in the companion report, preserving all physical carrier and diagonal conventions. **Formalization status:** Staged theorem specifications for the local V69 kernel. **Original kernel custody:** Read-only.

## Dependency spine and proposed theorem names

1. `fullSieve_composite_two_prime_factors`: for even E≥6, every composite endpoint d of S_z has `Nat.Omega d = 2`. Derive from `z^3 ≥ E` and no prime factor ≤z.
2. `fullSieve_depth_zero_prime`: on S_z, an endpoint with zero proper Q hits is prime.
3. `fullSieve_depth_one_square_or_large`: classify one-tail semiprimes as q² or q*r with prime r>H.
4. `fullSieve_depth_two_squarefree`: depth two iff q*r with distinct q,r∈Q.
5. `Cz_eq_N21_add_three_N22`: obtain exact integer identity C_z=N21+3*N22, with F3_z=N21+4*N22 and F4_z=N22.
6. `externalRoot_unique_multiplier`: external q>z divides at most one b_m along a fixed odd m<z anchor family.
7. `tailProper_hit_ge_smallPartner`: with q₀=min Q and ell(c)=the next odd prime >c, a proper tail hit at a c-survivor b gives q₀*ell(c)≤b.
8. `twoDistinctTailHits_ge_minPair`: two distinct tail hits force q₀*q₁≤b.
9. `kappa_tailHits_le`: per-endpoint actual tail depth ≤0/1/2 staircase kappa_c(b), with Q-size guard.
10. `scannedRootCount_exact`: use the modular inverse phase m_s=E*(qr)^{-1} mod s, properness and S_c membership to count selected external roots W.
11. `unscannedRootRemainingSlots`: the remaining external incidences are ≤Σ_m(kappa−R_m−K_m) and ≤ cardinality of uninspected external primes.
12. `F3_le_U104`: sum oriented anchors and preserve the doubled orientation of a diagonal pair for F3; prove the global upper bound.
13. `U104_le_U3`: compare per-m physical kappa≤2 and the old Batch 103 U3 envelope.
14. `U104_monotone_scanned`: selected external root inclusion W⊆V gives U104(V)≤U104(W).
15. `U104_all_roots_eq_F3`: exact full-root recovery.
16. `combinedCapacityClosure_of_U104`: from L₂(E)>U104(E,c,W) conclude G(E)>0, using G=L₂−C_z and C_z≤C_c≤F3_c.
17. `combinedCapacityClosure_of_F4_lower`: if B4≤F4_c and L₂>U104−B4 conclude G>0, with signed coercions handled explicitly.
18. `equalAnchor_fullSieve_diagonal`: when the same tail pair occurs on both full-sieved endpoints, E=2*q*r with a=b=q*r.

## Explicit regression fixtures

- E=154: G=6, L₂=9, F3_z=4, F4_z=1, C_z=3; equal-anchor diagonal.
- E=182: G=5, L₂=8, F3_z=4, F4_z=1, C_z=3.
- E=432: 143+289=432, with 143=11*13 and 289=17²; high-order one-tail square subtype.
- E=100000: c=7, L₂=913, U3=1238, U104(first 98% roots)=774.
- E=1000000: c=31, L₂=6328, U3=5966, U104(first 98% roots)=5893.

## Integration and audit instructions

Use existing V69 imports and `Finset` definitions, with separate local lemmas where the registered kernel uses custom source routing. Build staged files before integrating; capture `lake build`, the standard proof-placeholder scan, and `#print axioms` for each proved theorem. Preserve the predecessor build manifest and compare all theorem signatures to the physical carrier definitions. All numerical fixtures are independent checks, while the mathematical lemmas are universally quantified arithmetic facts.

## Constructive continuum target

Specify a target-only cutoff c(E), an arithmetically specified inspected root family W(E), and provable lower/upper analytic estimates giving L₂(E)>U104(E,c(E),W(E)) for every even E≥E₀; certify the complementary finite target range with explicit integer computations, including E=4.
