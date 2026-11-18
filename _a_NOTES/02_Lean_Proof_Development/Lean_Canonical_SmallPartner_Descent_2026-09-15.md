# 5UP Lean Coordination — Small-Partner Descent After Basin-Capacity Failure

**Checkpoint date:** 2026-09-15

The basin-capacity audit falsified both candidate local inequalities:

```text
pure owner-capacity violations = 1,976
augmented-capacity violations = 293
```

The augmented failures split:

```text
BOUNDARY_COMPOSITE = 254
MULTI              = 39
```

Therefore neither inequality should be promoted to Lean.

The concentration at the boundary points to a structural omission in the
H-only forest: every canonical edge also creates the least strict prime
partner `q0`.

For:

```text
P+S = H+q0
```

we have exactly:

```text
q0 <= min(P,S) <= P.
```

Thus the canonical construction has two ordered outputs:

```text
H  >= P    (upward branch)
q0 <= P    (downward branch)
```

and `q0<M` on the non-prime-power M1 bridge.

If `q0<P` and remains M1, it gives a strict descent.  Hence the q0 branch has
no nontrivial cycles.  A fixed point satisfies:

```text
q0=P <-> H=S.
```

Under a hypothetical Goldbach counterexample, `q0` cannot be GOOD for the
original target E, so the boundary-free q0 descent must terminate in:

```text
MULTI / PRIME_POWER / FIXED.
```

This is now the preferred next theorem-discovery path.

Suggested Lean targets:

```text
canonicalSmallPartner_le_source
canonicalSmallPartner_lt_midpoint
canonicalSmallPartner_eq_source_iff_anchor_eq_terminal
canonicalSmallPartner_strictDescent
canonicalSmallPartner_no_nontrivial_cycle
counterexample_smallPartner_not_good
```

The accompanying audit also inspects the 293 augmented-capacity violating
H-basins and measures the distinct q0 obligations discarded by the H-only
forest.  Those counts remain diagnostic until a global deduplication theorem
is proved.
