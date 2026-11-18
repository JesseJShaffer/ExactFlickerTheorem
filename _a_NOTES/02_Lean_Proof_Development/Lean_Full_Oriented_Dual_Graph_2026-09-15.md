# 5UP Lean / Research Checkpoint — Full Dual M1 Graph

**Checkpoint date:** 2026-09-15

The full-oriented audit removed the artificial midpoint boundary:

```text
17,631 old lower-half boundary edges
  -> 2,410 GOOD
  -> 15,220 MULTI
  -> 1 PRIME_POWER
  -> 0 fixed-large
```

The old 293 augmented-capacity violations likewise continued in the full
oriented domain:

```text
23 -> GOOD
270 -> MULTI
```

These are finite observations only.

## Exact dual graph construction

For every non-prime-power M1 source `P`:

```text
E-P = A*S
P+S = q0+H
q0 <= min(P,S)
max(P,S) <= H
q0 < H.
```

Create strict M1 transition edges:

```text
P -> q0   if q0 != P and q0 is M1
P -> H    if H  != P and H  is M1.
```

Because `q0<H`, both outputs cannot equal `P`.  Thus every M1 source has at
least one non-self canonical output.

## Why alternating-cycle detection matters

Under a hypothetical Goldbach counterexample, a non-self canonical output
cannot be GOOD.

Suppose the full strict dual-M1 graph were acyclic for every E.  If an M1
source's canonical closure never reached MULTI or PRIME_POWER, then every
non-self output needed to continue would remain M1.  In a finite DAG this
would force an infinite directed path, impossible.

So a universal acyclicity theorem would give the reduction:

```text
counterexample M1 source
    -> reaches MULTI or PRIME_POWER
```

without treating fixed-small or fixed-large states as terminal, because when
one branch is fixed the other branch is necessarily non-self.

The next audit therefore tests the full alternating q0/H graph for directed
cycles.  It also logs candidate numeric potentials on every strict M1->M1
transition to search for a well-founded quantity.

## Already exact and suitable for Lean

Global translated-target / canonical-pair injectivity extends to the full
oriented M1 domain:

```text
P -> T=P+S=q0+H
```

is injective at fixed E, because

```text
E-T=(A-1)S < E
```

has the unique prime divisor `S>sqrt(E)`, recovering `S`, then `P=T-S`.

Suggested targets:

```text
fullTranslation_injective
fullCanonicalPair_injective
canonicalOutputs_not_both_fixed
strictDualM1Transition
```

Only pursue:

```text
strictDualM1_acyclic
counterexample_M1_reaches_multi_or_primePower
```

if the graph audit supports acyclicity and a proof invariant is identified.
