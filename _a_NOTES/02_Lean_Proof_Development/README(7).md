# Shield completion batch v1 — 2026-09-24

Status: source implementations prepared and statically reviewed; **not compiled here**.
Run against the pinned FiberSpace-Sept23_V3 checkout. No numerical sweep is needed.

## Run

From any directory after extracting this package:

```bash
bash /absolute/path/to/Shield-Completion-v1-2026-09-24/run_shield.sh \
  /absolute/path/to/FiberSpace-Sept23_V3
```

For example, from the package directory:

```bash
bash run_shield.sh "/your/path/to/FiberSpace-Sept23_V3"
```

Use the directory containing `lean-toolchain` and `lakefile.toml`, not its parent.
The launcher works independently of the terminal's current directory. It checks
package checksums, records dependency source hashes, requires the pinned toolchain,
builds existing dependency targets and compiles this batch in an isolated overlay.
It does not copy source into your kernel or run `lake update`. Existing dependency
build outputs may be refreshed by `lake build`.

Upload the final `.tar.gz` printed after success **or failure**. It includes sources,
compiler logs, theorem/axiom audit, hashes and status. Stop at a failed compilation;
return the diagnostic archive. No rerun of the research sweeps is required.

## Files and scope

| File | Work supplied |
|---|---|
| AntiShieldStructuralSlotConstruction.lean | Removes local non-strict endpoint hits; constructs proper slots; proves tail cover, endpoint accounting, anchor overlap accounting and capacity certificate. |
| AntiShieldConditionalCRTPlacement.lean | Exact shifted prefix/floor counts with start phase retained; separate base corrections; strict placed capacity implies a survivor in the same window. |
| AntiShieldStructuralNonSaturation.lean | Exact credited strictness criterion and survivor lower bound; conditional Goldbach gate and strict improvement when credits are positive. |
| AntiShieldGateGGoldbachBridge.lean | Produces actual prime summands; connects a uniform budget hypothesis and finite remainder to every even target, treating target 4 separately. |
| ShieldCompletionRegression.lean | Triple incidence, uncredited non-anchor overlap, endpoint-before-overlap fixture, empty prefix and empty window. |

Three prerequisites are bundled: `AntiShieldRawBaseEnvelope`,
`AntiShieldTailRawFirstMoment`, `AntiShieldCRTResidueCapacity`. The first two retain
V3 declarations and add the helper lemmas supplied in the earlier AntiShield batch.
The CRT prerequisite is carried forward unchanged from that batch. Its local build
is also pending. Original kernel files remain untouched by this launcher.

This batch is independent of the recent modular-operations package. It uses the
V3 physical offset population, active stage inventory and strict properness rules.
It does not require the unintegrated Bonferroni module.

## Exact improvement

For U = the base envelope, raw tail slots A_p = U intersect rawHits_p and proper
slots S_p = A_p minus endpointCorrection_p, select an active tail anchor a.

B_a = |S_a| + sum over p != a of |S_p minus S_a|.
O_a = sum over p != a of |S_p intersect S_a|.
D = sum over p of |A_p intersect endpointCorrection_p|.

The source proofs establish the intended identities and implications:

    B1 = B_a + O_a + D
    |T| <= B_a <= B1
    B1 < |H| + O_a + D  iff  B_a < |H|
    B_a < |H|  implies  G >= |H| - B_a > 0

These constructors use the base envelope and local incidences, not final survivor
membership. Non-anchor overlaps remain overcounted, so B_a is an upper bound.
Raw-but-not-strict corrections must be removed before overlap credit is applied.
The generic regression fixture for the supplied target-60 slots yields capacity 3
and overlap credit 1; it does not itself prove those slots equal the V3 sets at 60.

## What remains

The mathematical target is to establish an appropriate cutoff/placement giving
strict capacity for every required target. This batch formalizes the improved
capacity and its consequences. It does **not** supply an unconditional uniform
strictness theorem. `ShieldBudgetAt` is a predicate; the uniform bridge takes an
explicit `hlarge` hypothesis. There are no added axioms, `sorry`, `admit`, or
`native_decide` calls in the delivered source.

The arithmetic residue-count representation is an exact specification; it is not
an instruction to enumerate a huge primorial-sized wheel on your computer.
Window length here is a local offset interval length. It is distinct from
K_min(E), the witness radius, and L(p), the consecutive-target coverage span.
