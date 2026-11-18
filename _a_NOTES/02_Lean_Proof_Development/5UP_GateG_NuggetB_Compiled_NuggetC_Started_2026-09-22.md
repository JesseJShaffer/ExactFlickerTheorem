# 5UP-MUR-Space — Nugget B compiled; Nugget C started

**Local date:** 2026-09-22 (America/Phoenix)

## Evidence from Director

`FiveUP.UnitModular.firstOwner_not_dvd_complement_of_not_dvd_target`
reports axiom dependencies `[propext, choice, Quot.sound]`.

`Build completed successfully (9031 jobs).`

This is the user-reported successful targeted `lake build` of
`UnitModularComplementaryDivisibility.lean` in the GateG development fork.
No independent Lean build has been performed in the assistant environment.
The 9031 targeted job count should not be confused with an independently
verified complete default-target V8.2 build.

## Mathematical result retained

Given an actual lower owner `p` and cofactor `z`, the complementary
endpoint is `y=2*M-p*z`. With `z` in the bounded physical lower-owner
fiber, Nugget B formalizes same-endpoint cofactor divisibility,
complementary endpoint residue matching, shared-divisor restriction
`q | 2*M`, and the exceptional `p=q` case.

## Nugget C — reflected endpoint set matching

New additive module `UnitModularComplementaryOwnerMatching.lean`:

- reflect `x ↦ 2*M-x` only on bounded physical owner fibers;
- prove the full lower owner endpoint set reflects exactly onto its
  complementary upper endpoint set and back;
- construct an actual finite graph of physical complementary pairs;
- preserve disjointness when viewed from the complementary side;
- introduce a separate upper first-owner coordinate `q` and connect
  paired owner fibers to the existing cross-endpoint divisibility;
- retain the distinction between endpoint owners and pair-first-hit stage.

Nugget C is authored, **not yet locally Lean-built**. Do not merge the
branch wholesale into the V8.2 primary kernel or change the signed
physical MUR ledger. Mathematical goal: a reusable arithmetic matching
nugget, not a prescribed discrepancy or saturation route.
