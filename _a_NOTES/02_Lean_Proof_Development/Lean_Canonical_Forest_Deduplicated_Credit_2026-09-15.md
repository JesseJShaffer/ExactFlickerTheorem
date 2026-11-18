# 5UP Lean Coordination — Canonical Forest / Deduplicated Credit

**Checkpoint date:** 2026-09-15

The canonical owner-persistence audit completed with zero identity failures.
Its strongest exact result is:

```text
internal M1 destination has same unique owner r
  <-> original owner r persists
  <-> 2*r | (S-q0).
```

The finite run had 35,007 internal M1 continuation edges, split into 5,705
same-owner and 29,302 changed-owner edges; every one of those 29,302 changes
was forced by the exact nondivisibility criterion.  Frequencies are not
theorem inputs.

## Accounting correction

The previous `terminal_sink_credit.csv` accumulated `m-1` per incoming
canonical edge.  That is useful as a weighted diagnostic, but the same
terminal composite can receive multiple canonical edges.

For a proof resource ledger, owner-overlap credit must be counted once per
unique terminal composite.

The new audit therefore separates:

```text
canonical merge credit
deduplicated terminal owner overlap credit
start-weighted terminal owner overlap credit
```

and never substitutes the weighted quantity for an independent resource.

## Forest identity

For the strict canonical functional forest:

```text
mergeCredit = |Domain| - |Image|
roots = uniqueTerminalSinks + mergeCredit.
```

This is an abstract finite-graph identity suitable for Lean.

## Omega role

For each unique terminal composite, record:

```text
omega(Q)  = number of distinct prime factors
Omega(Q)  = number of prime factors with multiplicity
```

as ancillary diagnostics.  The proof-relevant overlap value remains the
number of distinct active owners minus one.

## Next formal targets

```text
canonicalMap_mergeCredit_card
functionalForest_roots_eq_sinks_add_mergeCredit
terminalOwnerCredit_deduplicated
persistentPredecessorOwner_mem_terminalOwners
```
