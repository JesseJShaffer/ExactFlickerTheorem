# 5UP Lean / Research Checkpoint — Totient and Prime-Birth Bridge

**Checkpoint date:** 2026-09-15

## 1. Standard Totient Procession

The existing 5UP Totient Procession is

```text
X = N
Y = phi(N)
Z = N / phi(N)
```

with the ratio stored exactly.

For every integer `N >= 2`:

```text
Nat.Prime N  <->  phi(N) = N - 1.
```

Thus the Totient Procession contains an exact prime-birth detector:

```text
prime birth at N  <->  Y = X - 1.
```

This is an exact classification theorem, but by itself it is not yet a
next-prime prediction mechanism: computing `phi(N)` exactly may already use
the prime-factor structure of `N`.

## 2. Stronger prior-prime formulation

Let `p` be the current prime and let

```text
W(p) = product of all primes q <= p.
```

For

```text
p < n < p^2
```

we have:

```text
Nat.Prime n  <->  gcd(n, W(p)) = 1.
```

Reason: a composite `n < p^2` must have a prime divisor `< p`.

For `p > 2`, the next prime is below `2p`, and `2p < p^2`.
Therefore the next prime is exactly the first integer after `p` lying in the
reduced residue system modulo `W(p)`:

```text
p_next = min { n > p : gcd(n, W(p)) = 1 }.
```

This is the Prime Modulo Signature compressed into one primorial/totient
object.

Euler's totient gives the number of admissible residue classes:

```text
phi(W(p)) = product_{q <= p} (q - 1).
```

The **locations** of those classes, not the count alone, determine the next
prime.

## 3. Paired / Goldbach target-phase version

At fixed even target `E`, let the active wheel be

```text
W_z = product of active odd primes r <= z.
```

A prime-source residue must satisfy

```text
P != 0 mod r.
```

A reflected survivor must also satisfy

```text
P != E mod r.
```

Hence the exact number of allowed residues modulo each prime row is:

```text
r - 1    if r | E
r - 2    if r ∤ E.
```

Therefore the paired survivor count over a complete CRT block is

```text
product_{r | W_z}
  (r - 1 if r | E else r - 2).
```

Relative to the ordinary totient capacity

```text
phi(W_z) = product (r - 1),
```

the exact paired survival fraction is

```text
product_{r ∤ E} (r - 2)/(r - 1).
```

This is the Totient normalization of the existing paired-wheel formula.

## 4. Diagonal/new-row rule

At a new prime birth `P`, the newly introduced row can hit the reflected
endpoint only when

```text
P | (E - P)  <->  P | E.
```

For `P > sqrt(E)`, any composite reflection has first owner

```text
r = lpf(E-P) < sqrt(E) < P,
```

so the reflected obstruction must come from an already-born prime row and
that owner cannot divide `E`.

## 5. Omega Procession role

Use Omega as the multiplicity layer rather than as the primary next-prime
locator:

```text
Prime N              -> Omega(N) = omega(N) = 1
single-owner Q       -> one distinct active owner, possibly repeated power
multi-owner Q        -> overlap credit from multiple distinct prime factors
```

For the current proof architecture, Totient/Prime-Modulo should control
**admissible locations**, while Omega controls **factor/owner multiplicity**.

## 6. Terminology caution: "Unique Totient"

The current project material does not define a separately named
`Unique Totient Procession`.

There are two distinct notions that should not be conflated:

1. **Unique/maximal totient prime event:** `phi(N)=N-1`.  
   This is exactly primality and is useful.

2. **A totient value with a unique preimage:** only one `N` satisfies
   `phi(N)=m`.  
   This is a different number-theoretic question and should not be used as a
   proof premise here.

If the intended project term "Unique Totient" means retaining the **unique
reduced-residue locations** rather than only the scalar count `phi(W)`, then
that is exactly the structure to integrate with Prime Modulo Signature.

## 7. Lean targets

Suggested auxiliary theorem layer:

```text
prime_iff_totient_eq_pred
primeBelowSquare_iff_coprime_primorial
nextPrime_eq_first_primorial_survivor

pairedTotient_localCard
pairedTotient_blockCard
pairedTotient_relativeDensity

primeBirth_selfReflectedHit_iff_dvd_target
upperPrimeBirth_reflection_usesEarlierRow
```

The next-prime/primorial results are auxiliary and should not replace the
current Goldbach noncoverage target.

## 8. Current research direction

Combine:

```text
forward prime births
+ exact target-phase reflected hits
+ totient/reduced-residue capacity
+ Omega owner multiplicity credit
+ gap-constrained owner transitions
+ monotone canonical-anchor escalation
```

The missing theorem remains a deterministic noncoverage statement, not a
finite density estimate.
