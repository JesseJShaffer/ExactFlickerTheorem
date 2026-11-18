# 5UP Lean Coordination — Canonical Anchor Escalation

**Checkpoint date:** 2026-09-15

The linked-return audit completed with zero identity failures.  Its finite
owner split is useful diagnostically but is not a theorem:

```text
same return owner d=r       ~31.19%
return owner d<r            ~46.30%
return owner d>r            ~22.52%
```

The more robust next theorem comes from canonical-anchor monotonicity.

For every non-prime-power M1 bridge:

```text
T=P+S=H+q0
```

with `q0 <= min(P,S)`.  Hence:

```text
H-P=S-q0 >= 0.
```

So `P -> H` never moves downward, and

```text
H=P iff q0=S.
```

When `P<H<M` and `H` remains in the same non-prime-power M1 source class,
iteration is strictly increasing and bounded by `M`.  Therefore nontrivial
cycles are impossible without using a numerical chain-length bound.

Under a hypothetical counterexample the possible sinks are:

```text
MULTI
PRIME_POWER
BOUNDARY
FIXED
```

because a `GOOD` sink would itself give Goldbach for `E`.

Recommended formal lemmas:

```text
canonicalAnchor_sub_source_eq_terminal_sub_partner
source_le_canonicalAnchor
canonicalAnchor_eq_source_iff
canonicalEscalation_strict
canonicalEscalation_no_nontrivial_cycle
```

Canonical-anchor collisions should be kept as credit rather than treated as
loss: translated targets are globally injective, and inside one fixed anchor
fiber the corresponding `q0` values are distinct prime-anchor inventory
entries.
