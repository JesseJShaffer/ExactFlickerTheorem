# 5UP Lean Recommendations — EVEN + ODD-Prime Signature Two-Layer

**Checkpoint date:** 2026-09-15  
**Status:** exact-coordinate research fork after the no-coalescence and square-cutoff audits.

## Core change of coordinates

For every odd cardinal value,

```text
X = 2U+1.
```

For a Goldbach target `E=2M`, odd endpoints

```text
P=2U+1
Q=2V+1
```

satisfy

```text
P+Q=2M  <->  U+V=M-1.
```

Thus the modulo-2 / EVEN signature supplies the additive layer exactly:

```text
(U,1)+(V,1)=(M,0).
```

No parity approximation remains after this quotient.

## Odd-prime source class

For odd prime `r`,

```text
H_r=(r-1)/2
```

and

```text
r | (2U+1) <-> U ≡ H_r (mod r).
```

The source `U=H_r` is the prime `X=r`, so it is equality rather than a composite obstruction.

After the EVEN layer removes even X-values, the next genuine r-owned
cardinal value is

```text
X=3r.
```

This is the exact form of the user's source-void observation.

## Reflected Goldbach class

With `V=M-1-U`, the upper endpoint is struck by `r` iff

```text
U ≡ M-1-H_r (mod r).
```

Therefore the two odd-prime classes are exact reflections on the U-lattice and
coalesce iff `r|M`.

## Prime-source reduction

If the lower endpoint `P` is prime, only its complement can obstruct the pair.

For owner `r`:

```text
r | (2M-P) <-> P ≡ 2M (mod r).
```

If `r|2M`, then among prime sources the class contains only `P=r`.

This singleton coalesced-source theorem should be formalized because it is
stronger than the ordinary candidate-space one/two-residue count.

## Counterexample form

A counterexample at `2M` would require every odd prime source `P<=M` to be
covered by one of the complement-owner classes.

The open theorem is therefore a deterministic noncoverage statement about the
prime-source signature set.

## Recommended Lean modules

```text
LPFEvenSignature.lean
LPFOddHalfCoordinate.lean
LPFPrimeSourceVoid.lean
LPFPrimeSourceComplementCover.lean
LPFPrimeSourceParityBridge.lean
```

Suggested theorem order:

```text
evenSignature_odd_add_odd
oddGoldbach_iff_halfCoordinates
oddPrime_dvd_oddCardinal_iff
oddPrime_first_strict_hit_eq_three_mul
oddHalf_classes_coalesce_iff_dvd_midpoint
primeSource_complement_dvd_iff
primeSource_coalesced_class_singleton
primeSource_firstOwner_partition
```

Do not replace the frozen compiled reserve branch until the parity/source bridge
is proved without `sorry`, project axioms, or computational reflection.
