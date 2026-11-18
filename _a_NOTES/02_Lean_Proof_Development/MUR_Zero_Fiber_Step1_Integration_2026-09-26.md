# Step 1: one zero-fiber set interface

Target: `FiberSpace-Sept26_V1`.

The Track B bridge and `MURZeroFiberPhysicalSets.lean` declared the same set
names in `FiveUP.UnitModular` through independent import paths. This revision
retains the MUR physical sets as the canonical definitions. It changes only
`AntiShieldCountercaseZeroFiberAnchorBridge.lean`:

- Imports `MURZeroFiberPhysicalSets`.
- Removes duplicate declarations of `lowerPrimeCandidates`,
  `activePrimeDivisors`, `upperZeroFiber`, `zeroFiberSurvivors`, and
  their duplicate membership theorems.
- Defines the Track B compatibility name `upperZeroCover M` as
  `zeroFiberBlocked M`, with an explicit equality theorem.
- Retains the bridge's arbitrary-anchor, QR, exponential-ray, and
  paired-safe statements.

The companion Lean file imports `MURZeroFiberCountercase` and the revised
AntiShield bridge together, checks that the cover is the canonical blocked
union, and derives the Goldbach-empty cover statement from the existing
survivor identity. Its `#print axioms` reports dependencies for the bridge
theorem.

## Run in the local project

Keep the three companion files together, then run:

```bash
bash run_mur_zero_fiber_step1_2026-09-26.sh /path/to/FiberSpace-Sept26_V1
```

The script backs up the original bridge in a timestamped `step1_runs`
directory, installs the versioned replacement under the Lean module name,
and runs `lake lean` on the combined-import smoke file. It records the
compiler output, SHA-256 of the installed bridge, and exit status. A failed
check leaves the backup available for restoration.

## Verification status

The shell script passes `bash -n`, and the patch has no `sorry`,
`admit`, or axiom declaration. Lean is not installed in this workspace,
so the combined-import check remains to be run on the local project.
The supplied V1 build log covers the two original branches as separate
targets; it is not a build result for this revision.
