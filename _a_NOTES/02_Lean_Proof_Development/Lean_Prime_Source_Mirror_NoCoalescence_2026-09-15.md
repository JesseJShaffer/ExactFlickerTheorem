# 5UP Lean Recommendations — Prime-Source Mirror / No-Coalescence Split

**Checkpoint date:** 2026-09-15

## 1. Prime-wave source zero

For a prime `p`, the multiples of `p` around the source are

```text
0, p, 2p.
```

Thus reflection of the next zero `2p` across the source `p` is exactly `0`,
not `1` in the raw X-coordinate.

Equivalently:

```text
0 < n < 2p and p | n  ->  n=p.
```

Since endpoint equality `n=p` is not a composite obstruction, the new
`p`-wave contributes **no genuine p-obstruction on the positive interval
1..2p-1**.  Its first genuine composite shadow is at `2p`.

The existing Lean branch already distinguishes raw divisibility from endpoint
equality, so this should be stated as a theorem rather than as a heuristic
"void".

## 2. Mirror law for older prime waves

For primes `q<p` and an offset `d` about the prime source `p`:

```text
q | p-d  <->  d ≡  p (mod q)
q | p+d  <->  d ≡ -p (mod q).
```

Therefore the pre-source and post-source zero locations are exact reflected
residue classes.  The pattern is mirrored/phase-reversed, not literally the
same residue sequence.

Suggested lemmas:

```text
primeSource_left_zero_iff
primeSource_right_zero_iff
primeSource_forbidden_residues_eq_pm
primeSource_own_wave_no_strict_obstruction_before_two_mul
```

## 3. Prime midpoint branch

If midpoint `M` is prime, then

```text
2M=M+M
```

is an immediate Goldbach witness.  This is the correct use of the source-zero
fact in the global proof.

The fact that `2M` has divisors `{1,2,M,2M}` for odd prime `M` is compatible
with this branch but is not needed for the proof.

## 4. Important new hard-family split

After quotienting parity, an odd active prime `q` has one forbidden residue
class exactly when `q|M`; otherwise it has two.

The prime midpoint has two classes at every earlier odd prime but is trivial.
The nontrivial composite family with the same maximal two-class behavior is:

```text
M = 2^a
```

or

```text
M = 2^a * p,
```

where `p` is odd prime and `p > sqrt(2M)`.

Reason: if the odd part of composite `M` had at least two prime factors, its
least odd prime divisor would be at most `sqrt(M) < sqrt(2M)` and would be an
active coalesced generator.

This family deserves priority because the previous worst square-cutoff ratio
occurred at

```text
M=166=2*83,
```

which is exactly of this form.

Suggested theorem:

```text
no_active_odd_divisor_iff_oddPart_eq_one_or_largePrime
```

with the precise natural-number hypotheses written explicitly.

## 5. Relation to the classical parity problem

The source-void and reflected-signature laws do not by themselves solve the
classical sieve parity problem.  What they do provide is exact deterministic
structure that ordinary marginal-density arguments discard:

* source equality is removed from composite obstruction;
* left/right zeros are paired as signed residue classes;
* LPF ownership makes first obstruction disjoint;
* divisors of the midpoint coalesce the two signed classes.

The remaining theorem is still a paired noncoverage inequality.

## 6. Next empirical control

Before increasing the numeric ceiling above `10^8`, stress the exact
no-active-odd-coalescence family `2^a*p` and powers of two at the existing
scale.  If that family remains bounded away from `Tail/Reserve=1`, further
scale is lower value than proving the source-mirror and no-coalescence lemmas.

## 7. Partition Procession

Prime-centered fractures are now mathematically meaningful: at an anchor
which is itself prime, the anchor's own modular wave has a source equality,
not a composite obstruction.  But a favorable prime anchor alone does not
prove the reflected endpoint prime.

Use Partition Procession as a localization tool after the exact source-mirror
lemmas are formalized, not as a substitute for the paired noncoverage bound.
