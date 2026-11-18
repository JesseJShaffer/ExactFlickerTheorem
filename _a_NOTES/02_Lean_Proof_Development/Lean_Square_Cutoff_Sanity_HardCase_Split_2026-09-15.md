# 5UP Lean Recommendations — Square-Cutoff Sanity Check and Hard-Case Split

**Checkpoint date:** 2026-09-15

## Main finite result

The deterministic square-cutoff adversarial audit reached 134 targets through
approximately `10^8` with:

```text
0 identity failures
0 square-margin failures
0 prime-midpoint margin failures
worst tail/reserve = 0.75 at M=166
```

The large-scale displayed ratios are around one half, not close to the failure
boundary `1`.  This is useful evidence, not a uniform theorem.

## Prime-midpoint branch should be removed from the hard proof

For `E=2M`, if `M` is prime then

```text
E = M + M
```

is already a Goldbach representation.

The useful formal split is therefore

```text
M = 2
Nat.Prime M
Composite M.
```

Do not formulate this as “the exact midpoint is the only representation.”
That is false in general; for example `10=5+5=3+7`.

For odd prime `M`, `E=2M` does have exactly the positive divisors
`{1,2,M,2M}`, but the divisor classification is unnecessary for the proof.
The direct prime-midpoint witness is stronger and simpler.

## Formal simplification after removing prime M

On the hard branch `Composite M`:

* if `M` is odd, the offset `R=0` has composite endpoint `M` and is removed by
  the square cutoff;
* if `M` is even, `R=0` is parity-inadmissible for an odd+odd pair.

Thus every square-cutoff survivor in the hard branch has two distinct
endpoints `x<M<2M-x`.  This removes the midpoint duplicate-endpoint correction
from the difficult branch.

## Correct adversarial family

Prime midpoints are maximally noncoalesced but mathematically trivial because
of `M+M`.

The better nontrivial stress family is a **rough composite midpoint**:

```text
M=q^2
```

or

```text
M=q*r,  q≈r,
```

with `q,r` prime.  Then `lpf(M)` is close to `sqrt(M)`, so almost every small
odd generator remains in the two-residue noncoalesced case, but the midpoint
itself is not a prime witness.

This is the family the next finite audit should emphasize.

## Procession comparison at the square cutoff

For every tail endpoint

```text
n=p*q,
sqrt(M)<p<=q<2p,
```

the Unit Procession and Procession of Squares coincide:

```text
Unit:    (n, lpf(n), n/lpf(n)) = (n,p,q)
Squares: (n, Ysq, Zsq)         = (n,p,q).
```

The Omega Procession is also fixed:

```text
Omega(n)=2,
omega(n)=1 for p=q,
omega(n)=2 for p<q.
```

The Inverse Procession simply records `(n,q,p)`.

The most useful additional coordinate is the Modular Procession of the
reflected lower endpoint

```text
x=2M-p*q.
```

For a `CS` tail failure, `x` is composite, so if

```text
r=lpf(x),
```

then

```text
r < sqrt(M)
p*q ≡ 2M (mod r).
```

For fixed `p` and `r`, this forces `q` into one residue class modulo `r`.
That is a concrete bridge back to the canonical interval/remainder machinery.

## Partition Procession role

A fracture does not change the **global** full-half square-cutoff counts; it
changes placement/localization and search order.

Therefore do not use Partition Procession to replace the current global sanity
check.  Use it if the remaining proof is localized: compare the concentration
of `CS` balanced-semiprime obstructions in exact rational windows around
several mirrored fractures.  A favorable-fracture theorem would then be an
alternative to proving the midpoint-localized remainder bound.

## Scale recommendation

Do not jump immediately to a huge dense scan above `10^8`.

First:

1. remove prime midpoints from the adversarial pool;
2. stress prime squares and balanced-semiprime midpoints through `10^8`;
3. examine the worst normalized `Tail/Reserve`, not raw margin;
4. only if the normalized ratio rises materially with scale, move to a
   segmented `10^9`/`10^10` audit.

If the rough-composite family remains comfortably below `1`, proof work is
more valuable than another decade of sparse numerical data.

## Lean theorem sequence

```text
prime_midpoint_goldbach
composite_midpoint_zero_not_squareReserve
squareTail_unit_eq_squareProcession
squareTail_Omega_eq_two
CS_owner_congruence
```

The last theorem should state the exact congruence

```text
p*q ≡ 2*M [MOD r]
```

for `r=lpf(2*M-p*q)` on the `CS` tail.
