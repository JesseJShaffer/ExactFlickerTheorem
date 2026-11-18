# 5UP Lean Coordination — Prime Births and Reflected Owner Transitions

**Checkpoint date:** 2026-09-15

The user clarified an important interpretation of the forward Prime Modulo
Signature:

> when the forward modulo has no zero in any previously introduced prime row,
> the cardinal value is a new prime and introduces a new source-zero row.

This is exact arithmetic, not heuristic.

For `n>1`:

```text
(no earlier prime divides n)  <->  Nat.Prime n.
```

That should be formalized as the birth rule of the Prime Modulo Signature.

For fixed even `E`, a bad prime birth `P` has a reflected first owner
`r=lpf(E-P)`.  Two odd prime births with the same reflected owner satisfy

```text
2*r | (P2-P1).
```

For consecutive prime births with prime gap `g`:

```text
same owner r  ->  r | g/2.
```

If `r|E`, the corresponding prime-source class is a singleton, so such an
owner cannot repeat on two distinct births.

Hence define:

```text
RepeatCandidates(E,g)
  = {r odd prime : r | g/2 and r ∤ E}.
```

If this set is empty, two adjacent bad prime births must have different first
owners.

Recommended Lean targets:

```text
prime_iff_noEarlierPrimeZero
sameReflectedOddOwner_two_mul_dvd_sourceDifference
adjacentBirth_repeatOwner_dvd_halfGap
coalescedPrimeSourceOwner_singleton
adjacentBirth_owner_ne_of_noRepeatCandidate
```

This plugs the forward Prime Modulo birth mechanism directly into the fixed-E
reflected-owner cover.  It should be treated as an exact transition constraint
and combined with the already-developed overlap-credit and canonical-anchor
machinery, not with a finite prime-gap maximum.
