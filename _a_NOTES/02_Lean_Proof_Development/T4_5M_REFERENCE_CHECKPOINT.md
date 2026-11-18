# Twin-Flicker T4 — Canonical Rough-Pair / Semiprime-Rail Reference Checkpoint

**Date:** 2026-10-05
**Physical ceiling:** 5,000,000
**Cube-root transition:** q0=173 with q0^3=5,177,717 > 5,000,000
**Canonical q0 seed cells:** 77,667

## Exact acceptance gates

- `q0_cube_condition`: **True**
- `all_stage_owners_reconstruct_as_q_times_prime_ge_q`: **True**
- `all_mod3_rail_directions_unique`: **True**
- `all_rail_counts_reconstruct_stage_removals`: **True**
- `all_rough_neighbors_prime_or_semiprime_by_cube_bound`: **True**
- `all_event_block_gains_recompose_exactly`: **True**
- `at_most_one_stage_hit_per_physical_q_block`: **True**
- `t3_canonical_state_agreement`: **True**

- T3 canonical rows cross-checked: **7,592**
- T3 mismatches: **0**

## Structural reduction

For every prime q>=173, every proper stage-q removed endpoint y is reconstructed exactly as

`y = q*p`

with p prime and p>=q.  Because q,p>3, y is 1 or 2 modulo 3.  Exactly one of y-2 or
y+2 is divisible by 3, so every semiprime rail has one and only one mod-3-admissible
+2 orientation.

The other endpoint is already q-rough.  Under X<q^3 it is therefore either prime or a
rough semiprime with both prime factors >=q.

## Canonical support invariance

T4 reconstructs the q-rough pair state directly, without a starting P# support.  It was
compared against every matching T3 support/depth view for q>=173:

**7,592 rows checked, 0 mismatches.**

This means the later stage state is canonically determined by `(B,X,q)` once all primes
below q have been applied; the earlier support is a decomposition/path to the same state.

## Representative B=5,040 events

| q | S before | R | G=2S-qR | Z | candidate rails | rail survival | complete-period rail product | ratio | prime neighbor | rough semiprime neighbor | boundary gain |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 509 | 50,738 | 285 | -43,589 | -8.5773 | 1,115 | 0.2556 | 0.2362 | 1.0821 | 217 | 68 | 2 |
| 907 | 40,582 | 137 | -43,095 | -7.1032 | 574 | 0.2387 | 0.2170 | 1.0999 | 121 | 16 | 20 |
| 1151 | 37,130 | 88 | -27,028 | -4.1344 | 404 | 0.2178 | 0.2096 | 1.0390 | 80 | 8 | 26 |
| 1249 | 36,102 | 69 | -13,977 | -2.0815 | 349 | 0.1977 | 0.2072 | 0.9542 | 66 | 3 | 40 |
| 1291 | 35,732 | 71 | -20,197 | -2.9737 | 327 | 0.2171 | 0.2062 | 1.0528 | 64 | 7 | 18 |
| 1321 | 35,370 | 65 | -15,125 | -2.2127 | 311 | 0.2090 | 0.2053 | 1.0181 | 60 | 5 | 6 |
| 1423 | 34,945 | 58 | -12,644 | -1.7930 | 267 | 0.2172 | 0.2041 | 1.0644 | 52 | 6 | 32 |
| 1607 | 33,689 | 44 | -3,330 | -0.4526 | 191 | 0.2304 | 0.2002 | 1.1508 | 42 | 2 | 52 |
| 1753 | 33,053 | 31 | 11,763 | 1.5453 | 142 | 0.2183 | 0.1978 | 1.1037 | 31 | 0 | 10 |
| 2089 | 32,390 | 10 | 43,890 | 5.3357 | 41 | 0.2439 | 0.1934 | 1.2610 | 10 | 0 | -2,043 |

## Bulk versus ordinary physical boundary

At q=509 and B=5,040:

- total local gain = **-43,589**;
- full-q-block contribution = **-43,591**;
- truncated physical-boundary contribution = **+2**.

Thus the large q=509 excursion is a bulk phase-occupancy effect, not an ordinary
left/right interval truncation.  The same pattern holds through most of the selected
events; the physical boundary becomes visibly larger only very near the top square-root
horizon where the candidate-rail population is already small.

## Cofactor-rail complete-period baseline

For a smaller prime ell>=5, the cofactor p is already nonzero modulo ell because p is
prime and p>=q>ell.  The neighbor condition removes one further nonzero residue, leaving

`(ell-2)/(ell-1)`

of the prime-residue classes in a complete ell-period.  T4 records the product

`D(q)=product_{5<=ell<q} (ell-2)/(ell-1)`.

For semiprime stages with at least 100 candidate rails, the observed ratio
`(R / candidate_rails) / D(q)` has:

- mean **0.9471**;
- median **0.9623**;
- standard deviation **0.0865**;
- observed range **[0.6851, 1.3278]**.

That gives the next density object a cleaner interpretation than the original pair-space
product: it is a one-forbidden-class sieve inside the nonzero prime-cofactor residues.

## Neighbor classification

Across the well-populated rail stages (>=100 candidates), the mean fraction of surviving
rails whose opposite endpoint is actually prime is **0.8564**.
The remainder is a q-rough semiprime.  At B=5,040, q=509 the 285 losses split into
217 prime neighbors and 68 rough-semiprime neighbors; by q=1249 the split is 66 and 3.

## Next theorem-development target

Promote the following exact lemmas into Lean:

1. **support telescoping / canonical rough-pair state**;
2. **cube-root semiprime-owner lemma**;
3. **unique mod-3 rail orientation**;
4. **rail-removal bijection** between stage-q losses and prime cofactors p;
5. **rough-neighbor prime-or-semiprime dichotomy**;
6. **cofactor local-capacity lemma**: for every ell<q, ell>3, exactly one of the
   ell-1 nonzero cofactor residues is forbidden, leaving ell-2.

After those are formalized, the remaining analytic/combinatorial target is a finite-window
bound comparing the actual rail survival count to the complete-period product D(q).
