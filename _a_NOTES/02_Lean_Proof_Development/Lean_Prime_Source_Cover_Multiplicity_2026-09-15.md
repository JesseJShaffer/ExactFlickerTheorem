# 5UP Lean Recommendations — Prime-Source Cover Multiplicity

**Checkpoint date:** 2026-09-15

The EVEN + ODD-prime signature audit completed with:

```text
Targets audited:                    5
Identity failures:                  0
Library found:                      True
Library modulo files found:         446
Missing required odd active moduli: 0
Library sample file failures:       0
```

This validates the finite implementation of the two-layer coordinate system
and confirms that the existing sorted modular library supplies the complete
active odd-prime rows for the `M=5,000,000` case.

## Exact next identity

Restrict to odd prime sources `P<=M` and set `Q=2M-P`.

For each source let `m(P)` be the number of active odd prime generators
dividing `Q`.

Define:

```text
K     = number of prime sources
I     = sum m(P)
Prior = sum max(m(P)-1,0)
G     = number of prime complements
```

Then pointwise:

```text
1 + max(m-1,0) = m + 1[m=0]
```

and therefore:

```text
K + Prior = I + G.
```

This is the exact prime-source conditioned counterpart of the project's
generic obstruction-multiplicity identity.

## Why this is useful

The two-layer parity quotient has removed the `p=2` issue.  Lower cardinal
values are already prime sources.  All remaining cover mass is carried by
the complement-owner congruences

```text
P ≡ 2M (mod r).
```

The proof problem is now to show that these classes cannot first-own every
prime source.

The audit splits raw incidence from first ownership.  The difference

```text
rawHits_r - firstOwned_r
```

is exact prior-overlap credit.

## Coalesced stages

If `r|M`, then the source class is `P≡0 (mod r)`.  Among prime sources this
contains only `P=r`.

Thus the coalesced raw class is a singleton on the nontrivial branch.  This is
a strong exact theorem and should be formalized.

## Hard complement class

Sources whose complement has active multiplicity at least two automatically
supply overlap credit.

The difficult bad sources are those with active multiplicity exactly one.
The new audit classifies them by:

```text
PRIME_POWER
SEMIPRIME
HIGHER_OMEGA
```

and records their Procession-of-Squares coordinates.

That is the correct location for the next square/partition comparison.

## Lean order

```text
LPFPrimeSourceSpace.lean
LPFPrimeSourceRawIncidence.lean
LPFPrimeSourceFirstOwner.lean
LPFPrimeSourceMultiplicity.lean
LPFPrimeSourceCoalescedSingleton.lean
LPFPrimeSourceShapeSplit.lean
```

No observed finite ratio should be encoded as an all-M theorem.
