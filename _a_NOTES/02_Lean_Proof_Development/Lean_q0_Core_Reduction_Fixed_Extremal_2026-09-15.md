# 5UP Lean Coordination — q0 Core Reduction / Fixed = Extremal

**Checkpoint date:** 2026-09-15

The small-partner audit completed with zero identity failures and exposed a
very strong finite compression:

```text
119,024 canonical M1 edges
74 distinct immediate q0 prime sources
118,950 q0 collision excess
```

This compression is empirical and must not be used as a uniform bound.

The exact structural result is the fixed-point characterization.

For:

```text
P + S = H + q0
```

we have:

```text
q0=P <-> H=S.
```

Since q0 is the least strict Goldbach partner of the translated target and
`(S,P)` is already a strict pair, this is exactly the case that the original
bridge pair is already canonical/extremal.

Thus q0 fixed points are not arbitrary cycles. They are the
`already-extremal M1` class.

Every nonfixed M1 q0 step strictly decreases the prime-source coordinate, so
there are no nontrivial q0 cycles.

Under a hypothetical Goldbach counterexample:

```text
GOOD q0 terminal is impossible.
```

Hence the hard M1 branch reduces to:

```text
MULTI / PRIME_POWER / FIXED_EXTREMAL.
```

That trichotomy is now preferable to the falsified basin-capacity
inequalities.

Recommended Lean targets:

```text
canonicalSmallPartner_le_source
canonicalSmallPartner_eq_source_iff_anchor_eq_terminal
canonicalSmallPartner_eq_source_iff_bridge_extremal
canonicalSmallPartner_strictDescent
canonicalSmallPartner_no_nontrivial_cycle
counterexample_smallPartner_terminal_trichotomy
```

The next numerical audit should deduplicate the 74-node q0 core, identify its
fixed/extremal sinks, and inspect how the 293 H-basin capacity violations map
into that core.
