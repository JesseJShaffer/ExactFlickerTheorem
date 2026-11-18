# 5UP Lean Recommendations — M1 Terminal Chain / Affine Transport

**Checkpoint date:** 2026-09-15

The single-active-owner audit at `M=5,000,000` returned zero identity failures
and showed that 119,024 of 119,026 single-owner complements have the exact form

```text
Q = r^a * S
```

with `S` prime.  Only two were pure prime powers.

## Exact theorem target

For every non-prime-power M1 source:

```text
P + r^a*S = E
r^a >= 3
sqrt(E) < S < M.
```

Therefore:

```text
S < E / r^a <= E/3.
```

So the terminal map compresses every M1 edge into the exact source region

```text
S/E < 1/3.
```

This is an exact Partition-Procession localization, not an empirical density.

## Do not claim universal acyclicity

Although the `M=5,000,000` run observed zero cycles, the terminal map can have
cycles.  The smallest simple self-loop example is

```text
E=20
M=10
P=5
20-5 = 3*5
```

hence `5 -> 5`.

Acyclicity therefore requires additional hypotheses and should not be used as
an unconditional proof step.

## Suggested Lean modules

```text
LPFPrimeSourceTerminalAffine.lean
LPFPrimeSourceTerminalCompression.lean
LPFPrimeSourceTerminalCycle.lean
```

Suggested lemmas:

```text
singleOwner_affine_relation
singleOwner_terminal_prime
singleOwner_terminal_lt_midpoint
singleOwner_terminal_lt_oneThird
terminal_selfLoop_iff
```

The chain audit is intended to discover whether a stronger invariant survives
the explicit cycle counterexamples.  Finite chain-length statistics are not
proof premises.
