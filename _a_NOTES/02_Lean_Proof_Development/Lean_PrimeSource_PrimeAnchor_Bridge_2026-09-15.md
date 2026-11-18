# 5UP Lean Coordination — Prime-Source / Prime-Anchor Bridge

**Checkpoint date:** 2026-09-15

The developer's current formal order is retained:

1. rebuild `LPFPrimeAnchorTranslation.lean`;
2. finish midpoint parity;
3. formalize stage-two parity reduction;
4. formalize Even-signature carry and prime-source reflection;
5. formalize the single-active-owner factorization;
6. attack uniform noncoverage only after those exact bridges compile.

## New exact bridge worth preserving

For a non-prime-power single-active-owner source:

```text
E - P = r^a*S
```

with `P,S` prime and `r^a >= 3`.

Set

```text
T = P+S.
```

Then:

```text
T is an even Goldbach target
E-T = (r^a-1)*S
2*S | E-T
T < 2E/3.
```

Thus every M1 failure at the fixed target `E` canonically produces a successful
lower even target carried by the prime-anchor pair `(P,S)`.

This is a formal bridge between the two complementary coordinate systems the
developer identified.  It is not yet a noncoverage theorem.

## Lean theorem candidates

```text
singleOwner_translatedTarget_goldbach
singleOwner_translationDistance
singleOwner_two_mul_terminal_dvd_translation
singleOwner_translatedTarget_lt_twoThirds
fixedTerminal_translation_injective
```

Keep all empirical collision counts out of the proof kernel.
