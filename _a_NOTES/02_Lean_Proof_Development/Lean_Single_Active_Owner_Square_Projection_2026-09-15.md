# 5UP Lean Recommendations — Single Active Owner / Square Projection

**Checkpoint date:** 2026-09-15

The prime-source multiplicity audit completed with zero identity failures.  At
`M=5,000,000` it recorded

```text
K = 348,512 prime sources
G = 38,807 prime complements
I = 652,673 raw active incidences
Prior = 342,968 exact prior-overlap credit
single-owner bad = 119,026
multi-owner bad = 190,679
```

and the exact finite identity

```text
K + Prior = I + G = 691,480.
```

The next formal target should not be a fitted ratio.  It should be the exact
shape of the `ActiveMultiplicity = 1` class.

## Single-active-owner theorem target

Let `E=2M`, let `P<=M` be an odd prime, and put

```text
Q = E-P.
```

Assume `Q` is composite and exactly one distinct active odd prime
`r <= sqrt(E)` divides `Q`.

Remove the full `r`-adic power:

```text
Q = r^a * S
```

with `r ∤ S`.

Because `Q<E`, there cannot be two distinct prime divisors of `S` above
`sqrt(E)`.  Since the active multiplicity is one, no prime divisor of `S` can
be at or below `sqrt(E)`.

Therefore exactly one of:

```text
S = 1
```

or

```text
Nat.Prime S
sqrt(E) < S
```

must hold.

Suggested Lean theorem name:

```text
singleActiveOwner_factorization
```

## Midpoint bound on the terminal prime

In the non-prime-power case,

```text
Q = r^a * S
```

and `r^a >= 3`, while `Q < 2M`.  Hence

```text
S <= Q / 3 < 2M/3 < M.
```

Thus `S` is itself a prime source below the midpoint.

Suggested theorem:

```text
singleActiveOwner_terminalPrime_lt_midpoint
```

## Procession-of-Squares identity

Because

```text
r^a < sqrt(E) < S
```

we have `r^a < S`, so for `Q=r^a*S` the greatest divisor of `Q` not exceeding
`sqrt(Q)` is exactly `r^a`.

Therefore the Procession of Squares is

```text
(Q, r^a, S).
```

Suggested theorem:

```text
singleActiveOwner_squareProjection
```

This is the strongest current bridge between:

- the EVEN signature;
- odd-prime first ownership;
- the Unit Procession;
- the Procession of Squares.

## Prime-power exception

If `S=1`, then `Q=r^a` and the square coordinates are

```text
Ysq = r^(floor(a/2))
Zsq = r^(ceil(a/2)).
```

This branch should be handled explicitly rather than hidden in a generic
error term.

## New internal source map

For every non-prime-power single-owner source define

```text
terminalSource(P) = S.
```

The theorem above gives

```text
Nat.Prime S
S < M.
```

so this is an internal map from difficult bad prime sources back into the
prime-source set.

The accompanying audit measures its preimage multiplicity and cycles.  Those
measurements are theorem-discovery only; no observed bound should be promoted
to Lean without proof.

## Suggested module sequence

```text
LPFPrimeSourceSingleOwner.lean
LPFPrimeSourceSingleOwnerFactorization.lean
LPFPrimeSourceSingleOwnerSquareProjection.lean
LPFPrimeSourceTerminalMap.lean
```

The important next question is whether the terminal-source map admits a
symbolic bounded-preimage or owner-credit theorem strong enough to complement
the already exact multi-owner overlap credit.
