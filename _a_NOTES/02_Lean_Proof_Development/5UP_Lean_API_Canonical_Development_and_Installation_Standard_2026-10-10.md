# 5UP / FiberSpace — Canonical Lean Development, Staging, and Research API Installation Standard

**Document ID:** `5UP-LEAN-API-DEV-STD-001`  
**Edition:** 1.0, October 10, 2026  
**Status:** Proposed canonical operating standard, effective for new work once adopted. **This document does not install or modify software.**  
**Accepted production baseline:** `murhpc-native-api` Python v0.4.8, 32 operations, PrimeEX PEX1–PEX8, Track C cofactor-first GPF optimization, two-witness floor.  
**Current host production kernel:** `~/Fork/FiberSpaceCombined`  
**Policy owner:** 5UP project maintainer.

## Executive decision

**Lean development must never require repeated production API reacceptance.** Keep the accepted v0.4.8 API as a *certified reference service* and perform all routine new Lean development in a physically separate *mutable research workspace*. Introduce a *development API adapter* for experimental Lean functionality, and use a *release staging workspace* for integration. Revalidate the entire installed API **only when promoting an intentional public API or production dependency change**, not every time a theorem is added.

This is not a recommendation to weaken the accepted release checks. It separates their appropriate scope: **strict, frozen production certification** versus **rapid, explicitly non-certified research development**.

## 1. What broke, what did not, and what is evidenced

### 1.1 Actual v0.4.8 client behavior, confirmed from release source

The installed v0.4.8 package has a `verify_installation(project)` entrypoint. The source in the accepted release bundle:

- Requires `MURHPCNativeAPIReceipt_v048.json` with status `PASS`, API version `0.4.8`, and the **original absolute project path**.
- Checks the accepted v0.4.7 lineage receipt, the full **32-operation inventory**, and the research resource limits.
- Checks SHA-256 hashes of previously pinned Lean sources, controls, new sources, and v0.4.8 additions.
- Checks dependency versions and reviewed modifications.
- Checks **all compiled artifacts enumerated in the accepted release receipt** (the release code requires at least 440 entries). These include `.olean` files; the older integrity layer also recorded `.ir`, `.sig`, `.private`, and `.server` artifacts where present.
- Rejects a changed pinned item **before** permitting a normal API session.

These checks were reasonable for producing a reproducible acceptance receipt. They are **too broad when the same directory is also the active Lean research laboratory**.

### 1.2 The distinction that matters

**Adding an independent `.lean` file is not intrinsically a breaking change.** A file that is not imported by the production service and does not alter a pinned dependency, source, build configuration, or pinned artifact may coexist with the accepted API. But in practice a researcher will edit imports, expand the kernel, build modules and regenerate `.olean` files. Any resulting hash drift in the accepted receipt can prevent the client from starting.

**Lean itself is not blocking the API.** The block comes from the *application's integrity guard*, coupled with an *overly shared development/production workspace*. Rewriting hashes after each change would mask that boundary and destroy the meaning of the accepted receipt. Do **not** do that.

### 1.3 What the October 10 acceptance does and does not certify

The v0.4.8 production release passed: 1,883 historical assertions; 17 direct PrimeEX cases; 32-operation production checks; six GPF and four PrimeEX axiom reports; installed-client checks; and a saved rollback. This certifies **that release**. It does not certify future unpublished Lean code. There is no need to repeat all these tests for a new independent research lemma.

**Version detail:** The installed Python distribution is v0.4.8; the underlying Lean service's internal protocol/version identifier remained v0.4.6 by design. Code should distinguish *distribution version*, *service protocol version*, and *research workspace revision*, and must not use one string as a substitute for all three.

## 2. Three separate environments (target architecture)

| Lane | Intended location | Purpose | Changes allowed | Client contract |
|---|---|---|---|---|
| **A — CERTIFIED** | **Current:** `~/Fork/FiberSpaceCombined` | Frozen, accepted research reference API | No routine source edits or recompilation; release promotion only | Existing `NativeLeanHPC` v0.4.8 with full receipt/hash checks |
| **B — RESEARCH** | **Proposed:** `~/Fork/FiberSpaceCombined-Research` | Add Lean theorems, scripts, exploratory API handlers, temporary files | Yes, frequent and inexpensive | Native Lean development tools; future `DevNativeLeanHPC` adapter with explicit `mode=development` |
| **C — RELEASE-STAGE** | **Proposed:** `~/Fork/FiberSpaceCombined-API-Stage` | Candidate public API integration, differential and regression testing | Changes limited to reviewed candidate | Candidate wheel/client with candidate manifest, not an accepted production receipt |

**Critical rule:** A mere subfolder `Research/Staging/` *inside the accepted Lake workspace is not sufficient isolation* if building it rewrites accepted `.lake/build/...` artifacts or modifies tracked imports/configuration. An entirely separate **worktree plus separate Lake build directory** is the safe default.

The immediate pragmatic layout leaves your **already-working production API** at its present absolute path, because its receipt currently binds that path. Do not relocate production just to obtain separation.

### 2.1 Data flow

```text
                      accepted v0.4.8 release
                ~/Fork/FiberSpaceCombined
                (immutable, strict receipt)
                             |
                    stable Python API calls
                             |
            research Python scripts and audits
                             |
                new conjectures / proof ideas
                             v
          ~/Fork/FiberSpaceCombined-Research
          (mutable Lean sources and own .lake)
                             |
         compile / test / experimental API handler
                             v
          ~/Fork/FiberSpaceCombined-API-Stage
          (candidate service and client; differential)
                             |
                    formal release decision
                             v
                NEW accepted API release
              (transactional promotion + rollback)
```

**Research should still be possible if the development service has a compile error**: the certified API is a separate running-capable installation.

## 3. Safe immediate staging setup — without modifying v0.4.8

### 3.1 Read-only host inventory, FIRST

Run these from a terminal. They do not change the accepted sources.

```bash
PROD="$HOME/Fork/FiberSpaceCombined"
DEV="$HOME/Fork/FiberSpaceCombined-Research"

# Confirm the host paths, revision and cleanliness before choosing a staging method.
git -C "$PROD" rev-parse --show-toplevel
git -C "$PROD" status --short
git -C "$PROD" rev-parse HEAD
git -C "$PROD" worktree list

du -sh "$PROD/.lake" 2>/dev/null || true
df -h "$HOME/Fork"

python3 -m pip show murhpc-native-api
ls -l "$PROD/MURHPCNativeAPIReceipt_v048.json"
```

**Important:** The release installer may have changed the accepted Lean service *without creating a Git commit*. Thus `HEAD` **must not be presumed to equal the complete accepted v0.4.8 snapshot**. Compare the working tree with `HEAD` first and preserve the modified source in a reviewed, committed snapshot or explicitly transport it to development. Do not treat a clean Git checkout of an older commit as the accepted v0.4.8 source merely because it uses the same repository.

### 3.2 Preferred method: a Git worktree

**Only after ensuring that the desired v0.4.8 Lean sources are committed or otherwise available in the selected Git revision** and that the new folder/branch do not already exist:

```bash
PROD="$HOME/Fork/FiberSpaceCombined"
DEV="$HOME/Fork/FiberSpaceCombined-Research"

# Example only: choose the exact reviewed commit; HEAD may not include release changes.
BASE_COMMIT="<REVIEWED_COMMIT_CONTAINING_THE_REQUIRED_LEAN_SOURCES>"
git -C "$PROD" worktree add -b research/after-v048 "$DEV" "$BASE_COMMIT"

# All compilation after this point must be performed in the development root.
cd "$DEV"
git rev-parse --show-toplevel
lake --version
```

**Why this works:** Git worktrees have separate working trees, and Lake uses workspace-specific sources and compiled libraries. **Worktrees do not automatically copy ignored `.lake/packages` dependencies or `.lake/build` artifacts.** Prepare dependencies/build in the new worktree using the *pinned* `lake-manifest.json` and the matching `lean-toolchain`. Do not casually run a dependency *update* that changes revisions. Check disk space and cache availability before initiating a large build. Git reference: https://git-scm.com/docs/git-worktree; Lake reference: https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/.

**If the accepted source is not committed yet:** First create a reviewed, reproducible Git checkpoint or use a carefully audited copy/snapshot workflow in an independent directory. Do **not** move or rename the certified root, and do **not** run `git reset --hard` in it. The exact migration depends on your Git state; record that state before choosing the method.

### 3.3 Directory convention in RESEARCH, not CERTIFIED

```text
FiberSpaceCombined-Research/
  Research/
    Staging/
      <Feature>/
        <NewLemma>.lean
        <Feature>Smoke.lean
        RESEARCH_NOTES.md
        audit.json
  API/
    Lean/
      MURHPCNativeAPIServiceDev.lean     # proposed; optional experimental service
  .lake/                                 # independent generated build products
```

A staging module should be importable using the research workspace's actual Lean module paths. **Do not place new source directly in `.lake/build`.** Keep the import graph explicit, and choose names that cannot accidentally shadow library modules.

### 3.4 First day-to-day research loop, available now

1. **Read** stable data using the installed v0.4.8 client against the frozen production root.
2. **Write** a new Lean module in the separate RESEARCH worktree.
3. **Compile/check** that module **from RESEARCH**; never run the build from the CERTIFIED root.
4. Record which new lemmas, assumptions, and imports were added.
5. Repeat without recertifying the production API.

Reference API call, retaining the current accepted contract:

```python
from pathlib import Path
from murhpc_native_api import NativeLeanHPC

CERTIFIED = Path.home() / "Fork/FiberSpaceCombined"
with NativeLeanHPC(CERTIFIED, timeout=120) as api:
    health = api.health()
    assert len(health["operations"]) == 32
    # Invoke accepted, existing operations for the research scripts.
```

Lean compilation example, performed from RESEARCH (adjust `--root` / import path to your actual Lake module layout):

```bash
cd ~/Fork/FiberSpaceCombined-Research
lake env lean Research/Staging/Example/NewLemma.lean
```

That command **checks the Lean source**, but it is not necessarily a full library build or an `.olean` producer. If the new file is imported by other Lean modules, build its library target in the development worktree so the required `.olean` files exist. Any build or imports remain **outside** the certified directory.

## 4. Research API access when NEW Lean functions are needed

There are two different tasks that must not be confused:

- **Use the API to support creation of new Lean proofs:** This already works. Python calls the stable certified v0.4.8 service; newly authored Lean code lives in RESEARCH.
- **Call a brand-new Lean theorem/computation through the API before it is accepted:** This needs a separately launched **development Lean service** and a lightweight research client. The accepted v0.4.8 client **does not yet implement this mode**. Do not expect changing `project=` to a new root to bypass its strict receipt validation.

### 4.1 Required future development adapter (bounded one-time engineering task)

Proposed interface (NOT an installed function today):

```python
# PROPOSED API, not yet part of 0.4.8
from murhpc_dev_api import DevNativeLeanHPC

with DevNativeLeanHPC(
    project="~/Fork/FiberSpaceCombined-Research",
    service="API/Lean/MURHPCNativeAPIServiceDev.lean",
    timeout=120,
) as api:
    print(api.health())
    print(api.request("research_new_operation", n="180"))
```

The development client should **reuse** the proven JSON-lines transport, timeouts, request IDs, decimal encoding, and process-group resource enforcement from the installed API, but it must **not require the production receipt or globally pinned `.olean` hashes** in the mutable research directory.

It must instead enforce a small, meaningful development safety contract:

1. Explicit opt-in: `mode="development"` or a separate `DevNativeLeanHPC` class; no silent fallback.
2. An allowlisted Lean service path within the selected research root; disallow path traversal and symlinks that leave it.
3. The same machine caps: **6 CPUs, 12 GB aggregate Lean-process RSS, 4 hours maximum per run**, with per-request timeout.
4. Correct JSON-lines framing, request ID matching, canonical decimal inputs, typed response validation, error propagation.
5. Exact development health fields: protocol identifier, service identity, operation inventory, workspace revision/source digest, and **`certified: false`**.
6. No network or hidden Python arithmetic fallback; test outputs originate from the running Lean service.
7. Startup verifies that the selected service compiles/loads from the **intended RESEARCH environment**, not the production import graph. Prefer dedicated build outputs and an explicit, checked module path.
8. Development run report records the service hash, Git state, toolchain, dependency manifest digest, actual limits, tests executed and their results.
9. No release receipt is written or altered. No production `.olean` files are touched.

**Do not implement development mode by monkeypatching `verify_installation()` on the accepted client.** Build a separate adapter entrypoint with an explicit trust label.

### 4.2 How to decide whether to add an operation

Expose a native Lean operation in RESEARCH if repeated Python experiments actually need it. Do not require new API endpoints for lemmas that Python never queries. A developer may expand the prototype operations freely; the production contract changes only when an endpoint is selected for promotion.

New API functions should document the exact native Lean declaration called, input domain, output shape, arithmetic convention (e.g. **GPF**, not silently LPF), and expected computational complexity. Preserve the project's native Wave/Shear/5iBER semantics; do not add a CRT interpretation without an explicit research decision.

## 5. Change classification and minimum appropriate test gate

| Change | Location | Immediate testing | Production reacceptance? |
|---|---|---|---|
| New independent `.lean` lemma, no production imports changed | RESEARCH | Lean compile + its own targeted proof check | **No** |
| Editing a research Lean module or adding imports | RESEARCH | Compile affected module/import closure; targeted smoke | **No** |
| Experimental operation exposing an existing native function | RESEARCH DEV API | Development service build, strict protocol smoke and feature tests | **No** |
| Changing a source imported by the production service | RESEARCH → RELEASE-STAGE | Affected Lean build + exact original-vs-candidate tests | **Only upon promotion** |
| Adding/changing an **accepted public operation** or its response contract | RELEASE-STAGE | Contract tests, full operation differential, targeted regressions | **Yes, once at release** |
| Changing the toolchain, dependency pins or audited trust boundary | RELEASE-STAGE | Relevant rebuild/axioms, dependency check, broader regression | **Yes, once at release** |
| Promoting an approved new v0.4.x production release | CERTIFIED via guarded installer | Full regression, axiom audits, installed-client verification, rollback evidence | **Yes** |

A `lake build` in the CERTIFIED root is a release-engineering action, **not** a normal research command. Adding files in the CERTIFIED root is discouraged even when those files would not invalidate pins, because it invites accidental shared build products.

## 6. Formal Lean research installation procedure (standard operating procedure)

For every ordinary Lean research module:

**R1. Open research ticket/checkpoint.** State objective and whether output is a new Lean theorem, a native executable function, or a public API endpoint. Do not silently broaden scope.

**R2. Verify workspace identity.** Ensure `pwd` and `git rev-parse --show-toplevel` resolve to RESEARCH, not the accepted `~/Fork/FiberSpaceCombined` root. Verify active Lean toolchain and pinned dependencies.

**R3. Stage additively.** Create `Research/Staging/<Feature>/...`. For existing imports, use a feature-local branch with a short change list; leave accepted modules untouched until release-stage promotion.

**R4. Compile minimal closure.** Use Lean or a targeted Lake build in the RESEARCH workspace. Prove the new definitions or bridges without `sorry`, `admit`, `native_decide`, `decide` as a proof shortcut, or custom axioms, according to the project's proof policy. `#print axioms` the critical theorems. Diagnostic execution is separate from kernel-checked proof evidence.

**R5. Run only needed functional probes.** For a pure theorem, Lean compile/axiom review may be enough. For a new native operation, run targeted Lean API inputs, boundary cases, and required equivalence or round-trip tests. Never start the 1,883-case production regression merely because a research module was added.

**R6. Keep a lightweight research receipt.** Record source/commit hash, Lean revision, test command, status, and any unproven assumptions. Label it `RESEARCH_UNACCEPTED` or `DEV_VALIDATED`, **not `PASS_V048_INSTALLED`**.

**R7. Promote deliberately.** When research is stable and actually needs to become public, create a RELEASE-STAGE candidate and execute section 7. Otherwise keep it as a research module indefinitely.

## 7. Production API upgrade: one controlled acceptance, not a regression loop

Trigger a production release only for an intentional public API change, production implementation change, dependency/toolchain change, or selected proof integration requiring it.

**P1. Freeze the candidate.** Record the old accepted receipt, exact Git SHA/source manifest, accepted operation inventory, and explicit patch list. Candidate builds occur in RELEASE-STAGE, not the frozen accepted root.

**P2. Candidate tests.** Compile changed Lean import closure, axiom audit affected theorems, compare the public operation inventory and changed behaviors, and run representative boundary tests. Require exact agreement for unchanged operations.

**P3. Run final *one-time* acceptance suite.** As appropriate for the accepted interface, run 32-operation differential, 1,883 historical regression assertions, 17 PrimeEX cases, and any **new feature-specific** tests. Reuse passing evidence that was run on *the exact same frozen candidate*; do not repeatedly re-run unrelated stages without a concrete reason.

**P4. Transactional installation.** Save original Lean source, compiled service, client wheel, receipt and rollback plan. Promote only the exact tested sources; build the new production artifacts; issue a **new** versioned pinned receipt; build/install the matching Python client.

**P5. Installed-client smoke.** Verify the installed wheel connects to the production service, reports the expected operation inventory, and performs both legacy and newly added operations. Report the receipt and the backup path; then **close the release**.

**Failure policy:** Report which gate failed and the precise error. Repair only the failing layer; don't restart unrelated research. Do not manually fabricate a `PASS` receipt. Preserve or restore the last accepted release. Automatic rollback covers ordinary errors; interrupted/power-loss recovery needs the saved backup instructions.

The v0.4.8 release demonstrated that this one-time acceptance model works. It simply must not be forced onto every developer experiment.

## 8. Recommended API design improvement for the next development cycle

A one-time separation/refactor is preferable to successive hard-coded exclusions from v0.4.8's fingerprint list. Suggested design:

```text
murhpc-native-api (certified, existing)
  IntegrityVerifier.strict(receipt, original_project, full_artifact_manifest)
  NativeLeanHPC(...)

murhpc-dev-api (explicitly non-certified, proposed)
  DevelopmentVerifier(service_path, toolchain, manifest, limits, protocol)
  DevNativeLeanHPC(...)

shared transport library
  JSON-lines parser, process supervisor, Nat/Int decimal codec,
  resource caps, timeout, typed response schemas

release tooling
  freeze_candidate → targeted_tests → full_acceptance_once
  → backup → promote → receipt → installed_smoke → close
```

**Further optimization (optional):** Instead of pinning every `.olean` in the entire combined kernel, compute a dependency-closure receipt for the **production service import graph**, plus source/control and dependency revisions. This should be implemented with precise import-graph tooling and reviewed—not guessed by filename. Even then, an isolated research workspace remains the stronger operational boundary.

Two profiles should be obvious in logs and outputs:

- `CERTIFIED / v0.4.8 / receipt=<hash>`: immutable accepted calculations and reproducibility.
- `DEVELOPMENT / <workspace SHA> / UNACCEPTED`: mutable exploration, with explicit checks and provenance.

Never return a development calculation with an accepted-release certification label.

## 9. Common failure modes and immediate response

| Symptom | Likely cause | Correct response |
|---|---|---|
| API refuses to start after Lean build | Pinned `.olean` or reviewed source hash changed | Stop editing CERTIFIED, inspect changed paths; use RESEARCH build instead; restore frozen root only from verified backup |
| New `.lean` file not importable | Not in module search path, missing compiled import, invalid namespace or unsupported package target | Fix module paths/imports and compile inside RESEARCH; no production receipt change |
| New Lean function cannot be called by existing Python API | No exposed operation or no development adapter | Add it to the **development service** and explicitly prototype its contract; do not modify accepted client in place |
| API accepts old calls but rejects changed operation name | Client and service contract differ | Run development protocol smoke; align candidate client/service before production promotion |
| `lake update` changes dependencies | Manifest/toolchain drift | Stop; reestablish pinned dependency revisions in RESEARCH, do not rewrite production receipt |
| Repeated full regression after every feature | Incorrect promotion threshold | Apply the section 5 test matrix; full acceptance only at release |
| Production API fails after accidental in-place research edits | Frozen root lost integrity | Use recorded accepted backup + offline wheel + receipt; do not waive checksum protection |

## 10. Implementation roadmap and concrete definition of done

### Stage 0 — NOW: separate the workspaces (no production release)

- Identify and preserve the accepted v0.4.8 Git/source snapshot and receipt.
- Create an independent RESEARCH worktree/root at a reviewed commit.
- Confirm the accepted `NativeLeanHPC` still passes health **before and after** compiling a dummy Lean file in RESEARCH.
- Confirm no source or `.lake/build` path is shared in write mode between CERTIFIED and RESEARCH.

**Done when:** researcher can add and compile a new Lean file and the accepted API continues to answer its 32 existing operations without any new receipt or wheel.

### Stage 1 — ONE-TIME: build the explicitly non-certified development adapter

- Extract/reuse transport, typed parsing, limits and process monitoring without removing the accepted verifier.
- Add a new development entrypoint targeting RESEARCH and accepting staged native Lean operations.
- Verify at least one research-only operation end-to-end, including a source edit and recompilation.
- Confirm the dev adapter never claims v0.4.8 certification and never modifies production receipt/artifacts.

**Done when:** adding a new Lean API operation requires only a RESEARCH compile and targeted development tests, **not** the full installed-client acceptance workflow.

### Stage 2 — ONE-TIME: create release-stage automation

- Promote an intentionally frozen candidate via a single release installer with rollback.
- Require the full legacy/PrimeEX acceptance only **once per release candidate** or when a failed gate was actually affected by a changed source.

**Done when:** research and proof expansion is continuously possible, while formal API releases remain strictly verified and reproducible.

## 11. Non-negotiable 5UP invariants

1. No production receipt rewriting to hide source or artifact drift.
2. No unexpected edits of the accepted v0.4.8 Lean service, its `.olean`, its Python wheel, or its preserved rollback materials.
3. New Lean modules may be staged, compiled, and tested without production release review.
4. Native Lean arithmetic is authoritative. For PrimeEX, distinguish `eQ` from `eDepth`; for Track C keep canonical **GPF** ownership and correct Wave/Shear semantics.
5. Do not claim `sorry`/`admit`/custom-axiom proof gaps are closed; maintain the project's Lean kernel proof policy.
6. Development versus certified calculations must be labeled clearly.
7. At most 6 cores, 12 GB aggregate RAM, and 4 hours per process/session unless explicitly revised. Running multiple concurrent environments requires accounting for their **combined** resource use.
8. Ask the project maintainer if the requested install changes the objective, accepted interface, chosen kernel snapshot, or trust boundary; do not silently reinterpret scope.

## Appendix A — Acceptance evidence reviewed for this standard

- `5UP_v048_GPF_Final_Release_2026-10-10/release_v048.py`: candidate wheel generation, source/receipt pins, source promotion and rollback, final installed smoke.
- The installed v0.4.8 candidate `integrity.py` inside release logs bundle `20261010T180941Z.zip`: receipt-lineage checks, pinned sources/controls, dependency states, and compiled artifact hashes.
- `5UP_v048_GPF_Final_Release_2026-10-10/README.md`: release gates and known v0.4.8 service-versus-distribution version distinction.
- `20261010T180941Z/status.json`: historical/PrimeEX regression and installed-client PASS evidence.
- Official Git worktree documentation: https://git-scm.com/docs/git-worktree
- Official Lean/Lake documentation: https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/

**Closing principle:** Research is not a release. **Development is allowed to change. Certification is allowed to be strict.** The filesystem, service profiles, and installation process must embody that separation.
