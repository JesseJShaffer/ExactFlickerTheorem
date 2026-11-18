# 5UP ES12C native-API gate — relocation mismatch and safe research bridge

**Scope:** external Python testing and diagnosis only. No Lean source, Lake config, receipt, or wheel is modified.

## Root cause (confirmed against uploaded client and v3 Drive checkpoint)

The accepted `murhpc_api` distribution 0.1.1 pins the original relocation inventory SHA-256 `843dcef50df3d613283a001bdee30ada89f1c3553e957067fee47877e91d4d28` and the original `lakefile.toml` SHA-256 `36a1e46ec267f69eac008d26e72cf04612b59a15274b39332aec6223d2658b8d`. The Oct8 v3 Google Drive `lakefile.toml` SHA-256 is `26a589007896323cba55d082fd92815af126f831c7a81ddf85b951b2606301b9`.

The failing check is in `murhpc_api.client.verify_project` **before** any API request. The project may have intentionally acquired new Lean module/target configuration since the old relocation acceptance.

No inference about additional pinned-source hashes can be made from this traceback alone. The new preflight checks them all.

## 1. Diagnose the user's actual local checkout first

From the existing research directory (`~/Fork/FiberSpaceCombined/API/Python/ES12C_5iBER_Native_Testing_v2`), copy `api_guard_diagnostic.py` here, or execute from the unpacked diagnostic folder:

```bash
python3 api_guard_diagnostic.py ~/Fork/FiberSpaceCombined \
  --output results/api_guard_diagnostic.json
```

This runs read-only. Exit code **2 is expected** when an old client pin is stale. Look at `relocated_lakefile_sha256`, `relocated_pinned_sources`, `python_v1_pinned_service_sources`, `pinned_lean_toolchain`, and `pinned_dependencies`. It checks every pinned old relocation source rather than stopping at the Lake file.

Quick one-line verification:

```bash
sha256sum ~/Fork/FiberSpaceCombined/lakefile.toml
```

Do not alter any accepted SHA constants or delete receipts to defeat the guard. Do not roll back the current `lakefile.toml` merely to make the 2026-10-06 snapshot match.

## 2. Functional Lean smoke WITHOUT claiming client acceptance (optional)

If the local project still runs the existing Lean JSON-lines service, one can test the separate semiprime geometry via the **documented** public v1 service, without using a disabled guard.

Copy `raw_lean_witness_probe.py` into the **existing** `ES12C_5iBER_Native_Testing_v2` directory. Run:

```bash
python3 raw_lean_witness_probe.py ~/Fork/FiberSpaceCombined \
  --research-dir . --midpoints 49,139 --max-per-target 6 \
  --unverified-local-probe \
  --output results/lean_unverified_witness_probe.json
```

The probe launches `lake env lean --run API/Lean/MURHPCPythonAPIService.lean`, sends the exact v1 `health`, `paired_family`, `family_point` frames, checks request IDs and returned integer fields, and compares each returned endpoint and radius against the existing semiprime witness dataset. It requires an **explicit flag** because it does not perform `LeanHPC` receipt verification. It uses at most six CPU affinities where `taskset` is available, bounds the batch and command timeout, but is not a drop-in replacement for the guarded client's process-group RSS enforcement.

**Interpretation:** a successful probe means the *actual Lean service* generated matching paired geometry. It is **not** proof that the complete upgraded API was accepted, or that internal C3b PrefixMask / C4 Wave/Shear / first-owner functions were exercised. The outcome explicitly records `UNVERIFIED_RESEARCH_ONLY`.

If the service cannot run, do not mask the error with a Python fallback. Record the Lean startup error for the API developer.

## 3. Production repair — to own in API/Lean integration conversation

1. Freeze the intended post-ES12C local kernel checkpoint, Lake configuration, imports and dependency manifest.
2. Run existing service and accepted API, C2b, C3b and C4 smoke/axiom/build gates against that exact checkpoint.
3. Decide which older relocation sources remain pinned and which were legitimately updated; regenerate the **versioned** fingerprint inventory, accepted receipt, and relocation mapping after review.
4. Keep Python client, Lean service, JSON protocol, process-guard resource policy, and acceptance checks in sync. Do not just update `lakefile_sha256` while leaving other stale checks hidden.
5. Publish an updated wheel and complete local acceptance receipt; only then use `LeanHPC(..., backend='interpreter')` as a **verified** result path.
6. Optionally add a separate versioned read-only API for the internal 5iBER/C3b/C4 exact partition, signed owner changes, and Shear results; the accepted public `murhpc-api-v1` does not expose them. Keep the optional semiprime witness as a separate entry.

## 4. Research status after the uploaded runs

The four uploaded ZIPs contain *Python-mirror* arithmetic runs with no errors reported in their `summary.json`. The main sweep recorded `M_cases=2001`, `min_margin=1`, and the 48→49 transfer `delta_candidate=-6`, `owner_rise=1`, `owner_fall=3`. Another sweep reported 227 optional geometric witness rows. Those are finite results, **not Lean-API validations or a universal bound**.

The direct geometric target remains `2M=a*b+q*r`; the public API is tested with `(q,s,a0,b0,k)=(a,q,b,r,0)`. The two-semiprime witness is an **auxiliary output only**: no adjustment to the primary exact source/species partition `L`, capacity `U` or transfer bounds is permitted based on witness presence.
