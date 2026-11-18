# 5UP Lean Coordination — Global Translation Injectivity and Extremal Anchor Bridge

**Checkpoint date:** 2026-09-15

## Confirmed workspace alignment

The new Lean checkpoint `Checkpoint-Sept15_1758` contains
`LPFPrimeAnchorTranslation.lean`.  The corrected translation injectivity proof
uses direct natural-number cancellation:

```lean
exact Nat.add_left_cancel hab
```

The prime-source translation audit at `M=5,000,000` returned:

```text
119,024 non-prime-power bridge edges
119,024 distinct translated even targets
maximum translated-target multiplicity = 1
identity failures = 0
```

## This multiplicity-one result has an exact proof

For a bridge edge,

```text
E-P = A*S
T = P+S
```

with `S` prime and `S > sqrt(E)`.  Hence

```text
E-T = (A-1)*S.
```

Suppose two bridge edges map to the same `T`.  Then their terminal primes
`S₁,S₂` both divide `D=E-T`, where `0<D<E`.

If `S₁ != S₂`, primality gives

```text
S₁*S₂ | D.
```

But

```text
S₁*S₂ > E > D,
```

contradiction.  Therefore `S₁=S₂`, and then `P₁=T-S₁=T-S₂=P₂`.

So the bridge map is globally injective, not merely injective after fixing the
terminal prime.

Suggested Lean theorem:

```text
singleOwner_translation_injective
```

The clean supporting lemma is:

```text
atMostOnePrimeDivisor_gt_sqrt
```

for positive `D<E`.

## Extremal compatibility

For any strict bridge pair `(P,S)` for `T`, let

```text
h = min P S
H = max P S.
```

If `q0` is the least strict Goldbach partner of `T`, then `q0 <= h`; therefore

```text
T-q0 >= H.
```

So replacing the bridge pair by the canonical extremal pair cannot shrink the
large prime anchor or its `oddPrimeAnchors` inventory.

This is the formal link from the research-side bridge to
`LPFPrimeAnchorTranslation.lean`.

## Formal order

Keep the developer's current order unchanged, but insert the two bridge lemmas
after the single-active-owner classification:

```text
singleOwner_translation_injective
bridge_extremal_anchor_card_ge
```

Neither theorem is the final noncoverage inequality, but both are exact and
remove finite-collision uncertainty from the bridge.
