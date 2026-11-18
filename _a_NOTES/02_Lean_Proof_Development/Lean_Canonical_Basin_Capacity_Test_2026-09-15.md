# 5UP Lean Coordination — Basin Capacity Test

**Checkpoint date:** 2026-09-15

The deduplicated canonical-forest audit is internally consistent:

```text
119,024 domain nodes
101,585 distinct one-step images
17,439 canonical merge credit
89,542 domain roots
72,103 unique terminal sinks
89,542 = 72,103 + 17,439
```

The 100,251 deduplicated terminal owner-overlap units split as:

```text
82,968 at unique MULTI sinks
17,283 at unique BOUNDARY_COMPOSITE sinks.
```

Good and boundary-good sinks contribute no owner-overlap credit.

The next theorem-discovery question is LOCAL rather than aggregate.

For a terminal basin:

```text
b = number of domain roots
m = active owner multiplicity of the terminal composite
```

then:

```text
basin merge credit = b - 1
terminal overlap credit = m - 1.
```

So:

```text
b <= m
```

is exactly the local statement that terminal owner overlap can absorb every
branch merge in that basin.

The new audit tests this without assuming it.  It also tests the weaker
charging inequality:

```text
b - 1 <= (m - 1) + ownerEliminationsInBasin.
```

If the pure inequality fails but the augmented one survives, the next proof
target is a merge-to-(overlap-or-elimination) charging lemma.

If both fail, do not promote either to Lean; inspect the violating basins for
the next structural invariant.

The audit additionally computes a root-owner-history matching into the
terminal owner set as exploratory evidence only.
