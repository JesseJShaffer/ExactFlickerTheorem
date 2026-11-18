# Batch 103 — V69 / Track BC–F Lean Handoff

**Status:** Staging specification; no Lean compilation, installation, or all-even closure. Build only against the actual available V69 import graph; never edit original Drive kernel objects.

## Definitional imports / bridge

Retain the Batch 101–102 physical carrier S_c(E), Q tail primes, proper hits, F3_c, F4_c, L2 and C_c. Avoid shadow definitions. Transport all signed/local mirror conventions explicitly to existing Track BC–F namespaces.

## Proposed theorem sequence (not compiled)

1. `tailDoubleProduct_factorization`: for double-tail endpoint d, unique q<r in Q and odd m with d=m*q*r and 1<=m<z.
2. `fourHit_iff_twoAnchors`: h(a)=4 iff there exist unique ordered q<r,s<t in Q and m,n odd <z with a=m*q*r, E-a=n*s*t. Enforce a<=E/2 and a>z.
3. `pairedAnchor_gcd_dvd`: if E=m*A+n*B, show gcd(A,B)|E.
4. `pairedAnchor_crt_phase`: if A!=B, after gcd division show the ZMod(B/g) inverse phase m ≡ (E/g)*(A/g)^(-1).
5. `pairedAnchor_modulus_gt_cubeRoot`: if A,B are distinct products of two distinct tail primes >z then z<B/g. Handle zero modulo and B/g=1 only in the equal-anchor branch.
6. `pairedAnchor_unique_prefix_m`: if m1,m2 are in [1,z) and solve the same off-diagonal equation, then m1=m2 and resulting n1=n2; the proof uses z<B/g. Require both m and n odd, small-sieve and physical guard in final bijection.
7. `equalAnchor_resonance`: if A=B and E=m*A+n*A, then A|E, K=E/A even, m+n=K and 0<K<z.
8. `atMostOneTailPairDivisor`: E has at most two distinct prime factors >z; hence at most one product of distinct Q primes divides E.
9. `equalAnchor_odd_pair_bound`: before filtering, number of odd m<=n with m+n=K is ceil(K/4), and filtration reduces cardinality.
10. `fourthOrderExactPairedAnchorCount`: bijection from F4_c to the sum of off-diagonal one-root candidate counts plus the single possible equal-anchor family; preserve one physical diagonal pair.
11. `externalRoot_unique_shortPrefix`: for s not in {q,r}, s|E-m*q*r gives one invertible residue representative mod s; m<z<s gives at most one physical root per family.
12. `orientedTripleCount_eq_F3`: orient both endpoint choices, including two orientations of d=E/2, and sum the opposite tail-hit count.
13. `orientedRootEnvelope_upper`: define M(q,r,side,c), R resonant proper hits and U3=Σ min(2|M|,R+|Q|-2); prove F3<=U3 by one-root external and opposite-depth<=2.
14. `combinedCertificate_of_U3`: since 0<=F4 and G=L2-C_z, if L2>U3(E,c) and c<=z then G>0.
15. `final_constructedCutoff_goal`: prove an explicit c(E) and analytic bound U(E,c(E)) with L2(E)>U(E,c(E)) for every E>=E0; separately prove Goldbach for 4<=E<E0 and handle small endpoint exclusions. **Not established in Batch 103.**

## Arithmetic regression fixtures

- E=154, E=182: same-product diagonal solutions; F4=1 at fully filtered cutoffs.
- E=100000, c=11: U3=1038, L2=913, strict margin -125; c=13: U3=902, margin +11.
- E=1000000, c=23: U3=6778, L2=6328, strict margin -450; c=31: U3=5966, margin +362.
- E=41000002, c=5: one double-shared fourth-order case in inherited Batch 102 ledger. Verify physical branch in Lean testing only after kernel import alignment.
- 30 new deterministic held-out targets: data and rule in Batch_103_Heldout_Adaptive_Cutoff.csv; a passing experimental rule is not a Lean theorem.

## Proof and installation integrity

A green `lake build` for staged modules is required before describing them as Lean proved. Search for `sorry`, `axiom`, `native_decide`/`decide`, inspect `#print axioms`, and test full integration. Do not install files that conflict with registered custom source-routing (seen in the L1–L4 V69 integration stream). Preserve prior kernel checkpoint and independent source hashes.
