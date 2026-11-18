# 5UP Lean Recommendations — Tail Cutoff Exact Frontier

**Checkpoint date:** 2026-09-15  
**Status:** Post coarse-cutoff audit; exact frontier research initiated.

## Confirmed finite result

The coarse tail-cutoff audit produced:

```text
34 targets
0 identity failures
34/34 failures of the z=2 strict endpoint-upper bound
34/34 targets with some tested sufficient variable cutoff
```

This validates the earlier diagnosis that the `z=2` specialization is not the
uniform lemma to pursue.

## Important interpretation correction

The large-target first-tested cutoffs

```text
881, 1151, 1973, 2239, 3347, 10601
```

are all essentially the prime immediately below

```text
3/4 * sqrt(2*M).
```

This is not yet evidence for a `3/4` theorem.  The coarse script tested
`1/2*sqrt(2M)` and `3/4*sqrt(2M)` with no intermediate square-root fractions.

The next audit therefore scans every actual odd LPF owner prime and finds the
exact first cutoff where the conservative margin becomes positive.

## Exact new ledger

For owner prime `p`:

```text
E_p = endpoint values first owned by p
H_p = offsets first lost at p
Credit_p = E_p - H_p
```

There is a direct injection

```text
first-loss offsets at p -> endpoint values owned by p,
```

so the formal target is

```text
H_p <= E_p.
```

With

```text
Margin = Reserve - TailEndpointUpper,
```

the exact recurrence is

```text
Margin_after = Margin_before + Credit_p.
```

Hence Margin is nondecreasing.

## Square transition to test

The coarse `3/4*sqrt(2M)` cutoff equals approximately

```text
1.06066 * sqrt(M),
```

which is already beyond the lower-end square threshold.

The exact frontier run records whether the true crossing occurs:

```text
before sqrt(M),
at sqrt(M),
or after sqrt(M).
```

This is the next decisive theorem-discovery coordinate.

## Formal modules if identities pass

```text
LPFTailEndpointOwner.lean
LPFTailFirstLossInjection.lean
LPFTailCutoffMargin.lean
LPFTailSquareTransition.lean
```

Do not modify the frozen successful branch yet.

## Caution

At the final active prime stage:

```text
Tail = 0
Reserve = Goldbach pair count
Margin = Goldbach pair count.
```

Therefore monotonicity is structural machinery, not a proof of positivity.

The missing theorem remains a nonterminal lower bound on cumulative owner
credit, or an equivalent upper bound on the localized tail.

## Requested terminal report

```text
Targets audited:
Identity failures:
Crossings at/before sqrt(M):
Crossings after sqrt(M):
Largest observed p*/sqrt(M):
```
