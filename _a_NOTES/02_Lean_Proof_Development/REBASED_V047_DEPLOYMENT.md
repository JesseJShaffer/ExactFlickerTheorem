# 5UP API v0.4.7 staging — rebased on Oct 10 preEX

**Baseline:** `FiberSpace-Oct10_CMB_API_0_4_6-preEX` (user-designated authoritative snapshot, Oct 10, 2026). **Status:** additive staging package. No release, live host compilation, wheel replacement, performance gain, or elevation of Track C caps has been verified here.

## Critical change from the Oct 9 v0.4.7 candidate

The former `5UP_TrackC_GPF_CofactorFirst_v047_Candidate` pins the older v0.4.6 Lean service SHA values and assumes a kernel predating Track C closure/two-witness floor and PrimeEX. **Do not run its old installer against Oct 10**, bypass its SHA guard, or overwrite Oct 10 Lean files. Its GPF cofactor idea remains an optional *separate* experiment needing equivalence validation against the updated Track C GPF accounting, particularly the new two-witness envelope.

The Oct 10 snapshot itself has:

- `PEX1`–`PEX7`: canonical `Coordinate(Q,r,eQ,er)`, quotient/remainder reconstruction, depth/species bridges, and six-field `VisibleCoordinate(Q,r,eQ,er,eDepth,eMax)`.
- `PEX8_PrimeEXDepthCertified.lean`: `eDepth` equivalence with existing `HasExactScaleDepth` and native ES prime exponent. Its host build/axiom status must be verified independently.
- `API/Lean/MURHPCNativeAPIService.lean`: imports `PEX7_PrimeEXVisible`; includes `primeex_six_fields` and `primeex_qr_projection` as native operations and advertises both through health. `arithmetic_signature` still reports `primeex_available=false` — this is a per-response compatibility flag, **not evidence the stand-alone PrimeEX endpoints are missing**.
- Two-witness floor and closure code: `TrackC_TwoWitnessFloorCapacity.lean`, `TrackC_TwoWitnessFloorLowerBound.lean`, related MultiWitness modules and accepted classical-axiom reports. Conditional Goldbach implications must not be reported as unconditional theorems.

No replacement PrimeEX definition is needed. In particular `eQ = (N div d) div d`, `er = (N div d) mod d`; **neither is the exponent**. `eDepth` is the zero-residual depth for positive N and d>=2; `eMax = Nat.log d N`. At N=0 both are null. Composite d is allowed in the generic modular signature: its depth is a base-power depth, not a prime valuation. Species/prime valuation requires a genuinely prime base and proper support hypotheses.

## Gates for staging / native deployment

| Gate | Requirement | Status at package creation |
|---|---|---|
| A. Rebase/source audit | Host contains PEX1–PEX7, accepted 0.4.6 receipt, expected service ops, no source ambiguity | Host execution pending |
| B. Proof | Compile PEX7 & PEX8 in current Lake environment; inspect `#print axioms` of PEX8 exact-depth and ES adapter theorems | Host pending |
| C. Python facade | Optional adapter delegates to the **existing** native JSONL service; no Python primality | Implemented; offline tests |
| D. Native smoke | Source-rebuilt accepted service answers PrimeEX six-fields and QR projection; compare arithmetic reconstructions, positive/zero policy, 9 examples | Host pending |
| E. Compatibility | Health and original 0.4.6 31+ operations remain unchanged; old source-window, GPF summaries, Track C two-witness theorems unaffected | Host pending |
| F. Experimental Track C | Rebase cofactor-first proof against new Track C closure and two-witness caps; do not upgrade midpoint ceilings yet | Separate, not included in PrimeEX activation |
| G. Release | After A–F, create **new** 0.4.7 receipt and wheel, with opt-in PrimeEX feature flag and rollback | **Not performed** |

## What the staging script changes

Default `stage_v047.py PROJECT` is **strictly read-only**. With `--stage` it copies *only* the Python facade to `PROJECT/API/Python/primeex_v047_stage/primeex_facade.py` (additive, hash-checked, no overwrites). No `lakefile`, Mathlib, Batteries, accepted Lean file, receipt, client, wheel, or API version is changed. A real v0.4.7 release should use a new receipt and explicit separate wheel after validation, not reuse the accepted 0.4.6 SHA receipts.

## Host commands

```bash
cd ~/Downloads
unzip -o 5UP_v047_PrimeEX_Rebased_Staging_2026-10-10.zip
cd 5UP_v047_PrimeEX_Rebased_Staging_2026-10-10
python3 -m pytest -q test_stage_offline.py

# Check Oct 10 baseline and locate the actual PEX sources — no changes:
python3 stage_v047.py ~/Fork/FiberSpaceCombined --output v047-source-rebase-audit.json

# Optional additive stage of one Python facade after audit PASS:
python3 stage_v047.py ~/Fork/FiberSpaceCombined --stage --output v047-stage-receipt.json

# Native execution with existing accepted 0.4.6 service; no replacement:
python3 smoke_primeex_v047.py ~/Fork/FiberSpaceCombined --timeout 60 \
  --output v047-primeex-native-smoke.json
```

For Lean proof checks, use the exact source path printed in `v047-source-rebase-audit.json` with Lake's **current** module root. An example if Lake already recognizes PEX8 as a top-level module is:

```bash
cd ~/Fork/FiberSpaceCombined
lake build PEX8_PrimeEXDepthCertified
```

Do not proceed to production if the current Lake imports or PEX8 axioms fail. Preserve resource guards **6 cores, ≤12GB group RSS, ≤4h total**; use the existing native client's `timeout`/session guards for smoke; do not build every module from scratch.

## Next v0.4.7 release engineering

1. Attach the accepted compiler/axiom evidence for new Track C closure + PEX8; record current kernel source hashes instead of the old candidate's.
2. Add `PrimeEXFacade` as opt-in import/export in a **new** Python distribution; do not modify or monkeypatch existing `NativeLeanHPC`.
3. Update the new service health/checkpoint metadata and return canonical six-field contract; keep the old original 0.4.6 service as separate rollback.
4. Optionally expose a certified prime-only endpoint or extra proof flag **only if** tied to an imported PEX8 theorem. Never relabel `eDepth` as prime exponent for composite moduli.
5. Perform differential protocol tests for all previous operations and Track C GPF counts (M=512 and 2048); accept performance changes only with new measurements, not prior V6 Flicker observations.
6. Gate any future `trackc_capacity_summary`/`signed_owner_spectrum_summary` limit increase on benchmarked optimized implementation; Oct 9 preflight M=8192 timed out.

## Acceptance receipt compatibility warning

The snapshot's Lean service advertises `primeex_six_fields`, but **the client only runs after `verify_installation` approves the accepted receipt and source / `.olean` digests**. A legacy receipt can omit the new operation or hash older binaries even though the current Lean source already includes it. The audit records `receipt_includes_primeex_six_fields` and `ready_for_accepted_client_smoke`. If false, do **not** suppress integrity verification or edit the accepted 0.4.6 receipt in place. First produce a new **separately verified** candidate service build/receipt through the existing native API acceptance workflow, then run smoke using that candidate integrity context. A service-source feature's existence is not the same as its deployment/acceptance.
