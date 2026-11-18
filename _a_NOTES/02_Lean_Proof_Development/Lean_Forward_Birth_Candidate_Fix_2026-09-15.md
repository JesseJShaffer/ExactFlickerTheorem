# 5UP Lean / Research Checkpoint — Forward Birth Candidate Fix

**Checkpoint date:** 2026-09-15

The first `MUR_Forward_Birth_Reflected_Owner` run reported 17,443 failures,
but inspection shows the core spacing theorem itself did **not** fail.

The uploaded `owner_spacing_summary.csv` reports `SpacingFailures = 0` for
the owner fibers inspected.  The failure file begins with repeated examples
such as:

```text
P1=199, P2=211, gap=12, owner=3
SAME_OWNER_NOT_IN_REPEAT_CANDIDATES
```

For `gap=12`, the half-gap is `6`, whose odd prime factor is `3`.  Therefore
owner `3` absolutely should be in the repeat-candidate set.

The defect was in the Python helper `odd_prime_factors`: it did not remove
the power of `2` before trial division.  Thus values such as `6` and `10`
could incorrectly return no odd factor.

The theorem target remains valid:

```text
same reflected odd owner r
    -> r | (P2-P1)
    -> 2*r | (P2-P1)

for adjacent prime births with gap g:
    -> r | g/2
```

The v2 script fixes only the candidate factorization logic and adds
`failure_type_summary.csv`.

Do not use the v1 counts

```text
Forced owner-change edges
Forced owner-change edges (both bad)
Forced-change violations
```

until the v2 rerun completes.

The following v1 quantities are not affected by this factorization bug:

```text
Prime births
Adjacent birth edges
Adjacent both-bad edges
Same-owner adjacent bad edges
Distinct first owners
Longest all-bad prime-birth run
Longest M1-only prime-birth run
```

and the complete owner-fiber spacing audit showed zero spacing failures.
