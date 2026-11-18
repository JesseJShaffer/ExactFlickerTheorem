# 5UP-MUR-Space — Joint-owner arithmetic theorem checkpoint

**Local project date:** 2026-09-22 (AZ). **Active development fork:** `~/FiberSpace_GateG`.

## Evidence at hand

The Director reports successful compilation of Nugget C (`UnitModularComplementaryOwnerMatching.lean`): `Build completed successfully (9032 jobs)`, and its final theorem `pairedFirstOwner_double_hit_dvd_target` reports `[propext, choice, Quot.sound]`. Nugget B also has a successful 9031-job target build; Nugget A was repaired and compiled in the prior V4 checkpoint. Job counts vary with the selected Lake targets; do not treat them as a monotonic revision indicator.

## New additive source package

- `UnitModularJointOwnerPartition.lean`: exact candidate coverage and pairwise disjoint owner cells.
- `UnitModularJointOwnerCofactor.lean`: owner/cofactor image equivalence, two-cofactor arithmetic, matched-pair membership criterion and global finite set equality.

These are **proof candidates pending the user's actual Lean build**, not independently certified results. The source contains no proof escape or new axiom declaration; static inspection alone does not establish type-checking.

## Semantics

For each admissible offset `R`, the endpoints are `x=M-R`, `y=M+R`, `x+y=2*M`, with first owners `p` and `q` and Unit cofactors `z,w` such that `x=p*z` and `y=q*w`. Both endpoints are at least 3, so both first owners exist. Primality of each endpoint corresponds to its cofactor being 1. The joint labels are NOT the physical pair's first obstructing MUR stage, and no source-prime OMC restriction is introduced.

The global matched-pair identity is conditional on the existing physical candidate domain and yields an exact arithmetic *classification*. It does not assert or assume nonemptiness. A later argument may seek an arithmetic reason one cell contributes a cofactor-one pair, or integrate the classification with the existing physical sieve; neither route is prejudged.

## Preservation and acceptance

Keep all compiled A–C sources and existing FiberSpace modules unchanged. Build the partition target first, then the cofactor target, inspect axiom outputs, then perform a full development-fork build. Only after that consider individual-module promotion into a V8.2 test copy using the primary kernel's pinned dependencies; do not replace its entire source tree or manifest.
