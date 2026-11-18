# 5UP / FiberSpace — Canonical Research API Development and Lean Installation Standard

**Standard ID:** `5UP-LEAN-API-DEV-STD-001`  
**Revision:** `2.0`, October 10, 2026  
**Status:** Proposed design; **no code modifications or installation have been made by this document.**  
**Supersedes:** `5UP_Lean_API_Canonical_Development_and_Installation_Standard_2026-10-10.md` (revision 1.0, which proposed multiple workspaces).  
**Current baseline:** Native API 0.4.8 accepted, 32 operations, PrimeEX and optimized Track C GPF.  
**Canonical project root:** `~/Fork/FiberSpaceCombined`.

## 1. Requirement / governing principle

**One Git repository. One Lean kernel. One research API. Checkpoint only when the maintainer chooses.**

Adding, modifying or compiling unrelated Lean modules **must not disable existing API operations**. If a change affects an existing operation's transitive Lean dependencies, recompile and validate **only that operation's dependency closure** (including any shared service infrastructure actually required), not arbitrary other kernel modules.

The API must keep operating during routine research, including when new *unimported* research modules fail compilation. A failed new operation should not disable unrelated, already working operations. This is the purpose of the research API.

A complete regression and global receipt are suitable for optional named checkpoints, not for every edit or routine startup.

## 2. Root cause in accepted 0.4.8 implementation (verified from release source)

In `release_v048.py`, the generated v0.4.8 `murhpc_native_api.integrity.verify_installation(project)` checks:

- A passed v0.4.8 receipt, accepted v0.4.7 lineage, full operation roster, and resource limits.
- Hashes of pinned Lean source files and controls.
- Reviewed dependency state.
- **Every artifact listed in the accepted receipt, including at least 440 compiled artifacts.** An unrelated but legitimate Lean rebuild can change a pinned `.olean` and cause the client to reject *the entire API*.

This is an artificial release-integrity constraint, **not a fundamental limitation of Lean**. Lake already understands imported dependencies and incremental compilation: see the official [Lake reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) and its `imports`, `transImports`, `depHash`, and `depTrace` module facets.

**Do not simply delete all validation:** distinguish a running development API from a reproducible accepted checkpoint.

## 3. Directory structure: one tree, staging is a subdirectory

```text
~/Fork/FiberSpaceCombined/
  .git/                       # existing Git and checkpoint mechanism
  API/
    Lean/                     # existing API source
    Python/                   # existing Python source/package (if present)
    Staging/                  # proposed: candidate API handler/source, not in active service imports
  Research/
    Staging/                  # proposed: new Lean research and experiments
      <Feature>/
        <Module>.lean
        <Module>Audit.lean
        NOTES.md
  TrackC/ ...                 # existing kernel structure, unchanged
  lakefile.toml
  lake-manifest.json
  .lake/                      # shared incremental build artifacts
```

Use actual existing import paths, not the illustration above, when implementing. `Research/Staging` and `API/Staging` may require Lake root/glob configuration if these paths are importable modules. Adding files to `Research/Staging` must **not** auto-import them into the active API service or alter default API targets. Avoid changing Lake configuration solely to add an independent file when the existing module globs suffice.

## 4. Dependency-scoped validation contract

| Change | Existing API behavior | Validation required |
|---|---|---|
| New, unimported research `.lean` file | All 32 existing functions stay available | Compile new module if needed; **zero API regression** |
| Existing, unimported research `.lean` file modified | Existing functions stay available | Compile modified module as needed |
| Module in a single handler's dependency closure changes | Unaffected functions continue; affected function is rebuilt/tested | Rebuild imports for affected handler; focused API test |
| Shared dependency imported by multiple handlers changes | Only those consuming handlers require revalidation | Rebuild/test all affected handlers; common protocol smoke if relevant |
| New operation in `API/Staging` | All existing operations remain available during development | Compile new handler and its closure, verify schema and selected edge cases; activate only on pass |
| Transport, dispatcher, protocol, process monitor changes | Broad impact likely | All 32-operation compatibility smoke; expanded regression if warranted |
| Lean toolchain, Lake config, mathlib or shared runtime changes | Broad impact possible | Rebuild entire affected imported closure; broader tests/selected checkpoint acceptance |
| Explicit Git checkpoint / accepted release | User-controlled | Run relevant full regression, record version and manifest, checkpoint in Git |

**Non-negotiable:** a transitive dependency includes all imports used by the handler, not just directly edited files. Toolchain, build flags, dynamic libraries, and compiler plugins can also be dependencies. A change outside that closure does not need to be checked for the operation.

## 5. Two implementation levels — start with the simpler one

### Phase A — Minimal fix; first priority

Patch the installed development client so normal `NativeLeanHPC(project)` use is **not contingent on the global 0.4.8 receipt artifact inventory**. Preserve:

- Existing JSON-lines protocol and full response schema checks.
- Per-call timeout, request IDs and strict numeric conversion.
- Six CPU affinity limit, 12,000,000,000-byte aggregate process RSS and four-hour process lifetime; no fallbacks to Python arithmetic.
- Project/Lean-toolchain/environment sanity and successful service startup/health check.
- Optional explicit `verify_checkpoint()` to compare a named Git checkpoint and stored receipts when requested; never run this as an automatic dependency of ordinary research API calls.

Target **only the imported service dependency closure** when building for API work. A source edit that is not imported by the active service cannot make ordinary API startup fail a global hash gate. For changes inside the current service closure, verify a successful targeted build before using the changed implementation. Report a meaningful error for affected operations rather than a global `receipt changed` error.

The existing `MURHPCNativeAPIService.lean` is a **monolithic 32-operation module**. A single service process shares its module imports, so a failing imported module can still block the entire service. Phase A therefore guarantees uninterrupted API availability for unrelated/unimported research changes but does **not** promise operation-by-operation failure isolation for edits inside that common import closure.

### Phase B — Only if needed: operation-level failure isolation

If research increasingly modifies shared API imports and must keep *unaffected* endpoints alive during failed builds, split the API into minimal independently buildable handler groups or Lean worker services, with a **single Python API facade** routing operations. This is *not* a second kernel, Git history or environment: all code lives in the same `FiberSpaceCombined` project and uses its own module import closures.

Keep the dispatcher/transport thin and stable. A candidate handler is built in `API/Staging` and only registered after it compiles, returns a valid schema, and passes its own functional tests. A failed candidate never replaces a working handler; old handler availability is preserved. If a shared dependency is broken, every handler actually importing it can be affected; do not claim those handlers are isolated.

**Do not build Phase B unless Phase A proves insufficient.** This standard intentionally rejects a mandatory second worktree, parallel kernel, mandatory production lane or repeated global release ceremony.

## 6. Normal development process

1. Edit or create a Lean file in the existing repository.
2. Build the file/module and its transitive imports using the existing Lake project (`lake env lean <file>` for standalone checking; an appropriate `lake build <module-target>` when a reusable `.olean` is required). **Do not rebuild every module by default.**
3. If the changed module is unrelated to the active API import closure: continue existing Python API calls without a receipt or checkpoint update.
4. If it changes an API handler or imported dependencies: rebuild the affected targets and run the affected operations' exact functional tests. Run a broader compatibility smoke only when shared service code changed.
5. When introducing a new callable function: implement it in a staged handler, add protocol/schema validation, run focused native tests, and register it into the active service only after passing.
6. If an API-dependent build fails: do not silently execute stale `.olean` code as though it represents the new Lean source. Keep the previous working handler explicitly identified as **last-known-good**, or mark affected operations unavailable until repaired. Leave unrelated handlers operational where their dependency closures permit it.
7. Create a Git checkpoint and optional full receipt *when desired*, not automatically because a research source file exists.

## 7. How to implement Phase A without destabilizing accepted v0.4.8

A one-time, guarded API policy change is necessary because the accepted 0.4.8 installed wheel currently enforces the global receipt policy. **The new behavior is a design proposal, not already installed.**

Engineering checklist:

1. Identify the active wheel's `murhpc_native_api.integrity.verify_installation` hook and the `NativeLeanHPC` startup path, using the **actual installed 0.4.8 wheel**, not old 0.4.7 examples.
2. Replace the default global artifact checks with an explicit *research mode* runtime readiness check (project path, toolchain/manifest compatibility, needed service `.olean` or target availability, protocol health, and process caps). Keep full checksum verification as a separate **on-demand checkpoint-audit command**. Decide whether to make research mode the default only after it passes the following gates.
3. Retain original v0.4.8 wheel/source and one rollback command in Git or saved artifacts.
4. Test these six cases on the user's host:
   - Current installed v0.4.8 API still passes its existing `health`, PrimeEX and GPF response checks.
   - Add a new unused Lean source: API remains callable.
   - Compile an unrelated Lean source: API remains callable even if its `.olean` or `.ilean` changes.
   - Introduce a deliberate compile error **only in a non-imported staging module**: API remains callable, without bypassing import errors elsewhere.
   - Modify an actual API-imported module: targeted build and functional check detect and handle the change.
   - Malformed protocol, timeouts and excessive resource use continue to fail closed.
5. Compare changes against the accepted 0.4.8 baseline, then install the corrected **research API policy**. There is no need to rerun the 1,883-assertion suite for each subsequent unimported research file.

**No experimental workaround:** Never spoof source hashes, tamper with the existing accepted receipt to force normal research traffic, remove the CPU/RSS limits, or claim that stale compiled code corresponds to newer uncompiled Lean source.

## 8. Acceptance criteria for this policy change

- One repository and one kernel; no separate mandatory branches or cloned build chains.
- Existing API continues to function after unrelated Lean source additions, modifications and builds.
- API reports its actual active service/import-checkpoint identity and does not silently use stale artifacts.
- Targeted recompilation and schema checks for only affected handlers, acknowledging current monolithic-service coupling.
- One-time runtime policy migration verified by the six focused tests in §7.
- Git checkpoints remain entirely user-controlled; complete release/receipt validation remains opt-in.
- Existing Lean4 proof standards: no `sorry`, `admit`, custom axioms or `native_decide` for research proofs. Preserve expected Mathlib foundational axioms.

## 9. Explicit rejection of the earlier recommendation

This revision **supersedes** the earlier recommendation to maintain a frozen accepted API beside a second Research worktree and third Release-Stage worktree. That architecture solves a different multi-user deployment problem. For 5UP's single-maintainer, continuously mutable mathematical research kernel, it is unnecessary overhead. The desired separation is **between dependency scopes and between active/staged API handlers, within one kernel**, not between entire kernels.

**Bottom line:** new Lean code must not disable unrelated existing API functions. The current 0.4.8 *global integrity gate* is the part to change first; Lean/Lake's dependency-aware build behavior is the foundation for doing so.
