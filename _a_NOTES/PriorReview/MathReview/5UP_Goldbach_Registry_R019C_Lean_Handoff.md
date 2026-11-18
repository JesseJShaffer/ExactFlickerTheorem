# R019C — Canonical Exact Species / BC15 Prime-Source Cofactor Handoff

**Parent:** R018B, pinned JSON SHA-256 `0c49e0e626f28886ff8c638c34d4b96e34a749aa336f2a81dde55f4f044592ab`. This is the successor of the October 23 R018B branch; October 17 R019 remains a separate historical snapshot.

## Universal arithmetic, exact quantifiers

Take every even E=2M≥6. Let z=floor_cuberoot(E), so E−3<(z+1)^3. The physical half-frame is the odd lower endpoints `3≤x≤M`, with complementary upper y=E−x. Let `ProperClear_z(n)` mean every prime r≤z dividing n has n=r (the prime-self exception). The proper base B_z contains positions for which both endpoints are ProperClear.

Any composite n in B_z has all prime factors >z, and the cubic guard limits Ω(n) to exactly 2. Therefore B_z is the *disjoint* four-class partition PP, PS, SP, SS, with `P` prime and `S` semiprime, including squares and mixed semiprimes. Let `Source_z=PP⊔PS` (prime lower endpoints) and `UpperCofactor_z=PS⊔SS` (upper semiprimes). The latter can be generated exclusively by q,k primes z<q≤k, y=q*k, x=E−y in the physical half-frame with ProperClear_z(x), without checking x for primality. Hence

`|Source_z|−|UpperCofactor_z| = |PP|−|SS|` (integer equality), and `|Source_z|>|UpperCofactor_z|` certifies at least one prime pair. More generally sourceLower≤|Source_z| and upperCapacity≥|UpperCofactor_z| with sourceLower>upperCapacity give the same conclusion.

The GPF-owned semiprime arithmetic count `ν(g)−1` for mixed semiprimes plus one prime square is ESR1/ESR2 source arithmetic. To obtain physical upper cofactor rows, retain y in [M,E−3], oddness, the complement x=E−y and its proper modular screen. Preserve Canonical Exact Species prime-labelled exponents, P/SQ/C normalization and construction-history multiplicity as three different objects.

## Native Track BC integration contract

- BC15 sourceRows is the native Qstar/prime-lower-source carrier, and sourceObstructions is its composite-upper subset. Under the cubic hypothesis these upper composite endpoints are exactly the prime-square and mixed semiprime slots. They inject into R019C `UpperCofactor_z` by the same radius and endpoint coordinates.
- BC16 v4 source has `candidate_partition`, `obstruction_partition`, `exact_carrier_exchange`, `weighted_carrier_exchange`, `source_nonsaturation_iff_witness`, and `canonical_raw_calculation_to_source`; preserve every theorem's original hypotheses, source mask, self-prime guards and resonance/cubic conditions.
- Native Raw, Qstar, K and J are distinct carriers. EQ-0051 in TrackBC Ledger v7 asserts Raw=Qstar⊔K and K rows composite at both endpoints for M≥3, so prime-lower source rows lie in Qstar. The bridge to R019C must be proved by exact membership equivalence, not by matching cardinalities alone.
- Source index includes Director's R10X reconciliation, S11 ESR1/ESR2, Oct13 SpeciesBounds, BC15 and BC16 v4 source, and the latest TrackBC v7 ledger. Authority and source status are recorded separately from new R019C derivations.

## Host tasks

1. Compile the provided isolated Mathlib-only R019C source and capture `#print axioms` for its proved elementary lemmas.
2. Prove `zSemiprime` is the only composite class on the proper cubic carrier, then `properBase = pp ⊔ ps ⊔ sp ⊔ ss` as a disjoint finite union; derive both source/capacity cardinal equalities in `Int`.
3. Transport to pinned V72 BC15/BC16 source with source prime/upper q*k cofactor map and the separate small-prime-self edge/diagonal treatment (E=4 handled independently).
4. Supply an independently justified lower `S_low(E)` and upper `U_high(E)` for every remaining target in a declared infinite range. Prove `S_low(E)>U_high(E)` and verify the finite complement. This strict numeric provider is the closure consumer.
5. Check full host compilation, imported axioms, SHA256 source custody and independent finite regression against the attached CSV. Keep memory below 8GiB and single runs under 570s.

## Bounded audit receipts

Primary: 5,094 targets (all even E 6..10,000, plus 96 selected targets through E=1,200,000); 5,094 exact source/capacity/PP–SS identities and positive margins; 10,000 normalized exponent profiles; 66,222 midpoint local-phase tests. Independent smallest-prime-factor oracle: 605 target comparisons and 73,358 physical proper-base rows. Prefix screen sensitivity: 82 targets/169 comparisons. These are finite arithmetic certificates, with open universal strict provider.

**Host status:** BC13 installed/audited, BC15 staged accepted in TrackBC v7, BC16 v4 compilation queued; R019C adapter staged/uncompiled.
