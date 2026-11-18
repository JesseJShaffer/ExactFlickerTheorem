# R004 Native Lean handoff — canonical countercase Set/Finset bridge

Status: staged new source; no host compilation, no `#print axioms` replay for new adapter.
Registry parent SHA256 `5c419bbaaa2afe4b1378db25cb06b15b51484c55cc5eb5cd6d8fc3d90e465567`; R004 registry SHA256 `b81ed84bffd9e81fac4a64066eb510816b5763310eb53910afb4a41d0d04151f`.

## Existing native interfaces to reuse, not replace

- `UnitProgression.goldbachSet` via native prime predicate `isUnit_inv` with imported equivalence to `Nat.Prime`.
- V71 C9 `v71GoldbachCountercaseSet`, `v71EvenGoldbachCountercaseSet`, accepted only in its pinned isolated C9 host run (151 core/four consumer permitted-foundation reports).
- S02-08D2 `goldbachZeroMultiplicitySet` and reflected witness-cardinality equality, static reviewed.
- S02-08D3 `goldbach_incidence_balance_explicit` on M−1 offset rows, static reviewed. Do **not** identify that cardinal with odd-only MUR rows.
- V71 C10 upper caps, isolated host accepted, 168 core/four consumer; C11 floors planned in last read ledger.

## Ordered host proof sequence

1. Import Mathlib, compile the new definitions in a namespaced standalone module; preserve all protected native files.
2. Prove `oddWitnessFinset` membership iff `oddWitnessSet` with M≥3 and explicit parity.
3. Prove odd-only completeness for 2M≥6 and separate 4=2+2.
4. Prove Set image of `midpointCountercase` under doubling equals `evenCountercase`.
5. Prove the `fullEvenCountercase`/`evenCountercase` equality and membership iff Goldbach negation.
6. Import pinned accepted C9, map the standalone countercase defs to native C9 Set APIs and the native `UnitProgression.goldbachSet`; use downstream consumer.
7. Import D2/D3 only where source signatures have been verified in actual kernel context; prove exact row-domain restriction before using incidence cardinals.
8. `#print axioms` every newly proved theorem; check only permitted foundations; log compilation, SHA256, memory and import paths. Uninstalled until main-chain acceptance.
9. Keep full universal strict positive reserve as a separately named open hypothesis/goal, not a disguised theorem or ad hoc axiom.

## Required final theorem statements, NOT yet implemented

- `midCountercase_iff_native`, `evenCountercase_iff_native`, `fullCountercase_empty_iff_goldbach`, `finite_plus_eventual_cover`, `goldbach_of_uniform_native_margin`.
- Alternative: a certified `E∈fullEvenCountercase` would disprove Goldbach but must be verified independently.

## R004 proof status

All these proposed theorem names are `STAGED_SPECIFICATION`, not accepted Lean declarations. The draft contains definitions and an explicit obligation list but no invented proofs.
