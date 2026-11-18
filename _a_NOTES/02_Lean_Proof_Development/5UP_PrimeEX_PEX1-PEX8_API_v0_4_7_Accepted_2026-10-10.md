# 5UP LedgerLog — PrimeEX PEX1–PEX8 and Native API v0.4.7 Accepted Checkpoint

**Date:** October 10, 2026  
**State:** **ACCEPTED — installed Python client verified**  
**Kernel checkpoint:** `FiberSpace-Oct10_CMB_API_0_4_7_PrimeEX_Accepted`  
**Git:** Checkpoint created and uploaded, **as reported by the user** (commit SHA and remote URL were not supplied).  
**Companion:** `5UP_PrimeEX_PEX1-PEX8_API_v0_4_7_Accepted_2026-10-10.ideas.json`

## 1. Executive record

The PrimeEX modular-signature extension progressed from a two-level, four-field quotient/residual coordinate into a **six-field visible and Lean-certified arithmetic signature**, and was exposed through the native Lean research API. The accepted **Python client is v0.4.7**; the underlying **Lean service still reports v0.4.6** by design. It retains all 31 previously accepted API operations and adds `primeex_six_fields` as operation 32.

The host's final acceptance evidence reports **438 pinned source/control inputs**, **445 reviewed compiled artifacts**, **7 passing integration/review stages**, **27 API axiom reports**, **1,883 passing legacy regression checks**, and **17 passing direct PrimeEX cases**. A new `MURHPCNativeAPIReceipt_v047.json` was issued, and the installed v0.4.7 Python client returned `INSTALLED_CLIENT_ACCEPTED`. The old receipt and the v0.4.6 wheel were preserved for rollback.

**Scope boundary:** This checkpoint certifies and exposes PrimeEX arithmetic; it is **not** a proof of Goldbach's conjecture or the Twin Prime conjecture.

## 2. Mathematical definitions and semantics

For `N : ℕ` and a modulus `x`, the original coordinate is

```text
Q  := N / x       r  := N % x
eQ := Q / x       er := Q % x
```

**`eQ` is the second quotient, not an exponent.** For `N > 0` and `x >= 2` the two new visible fields are:

- `eDepth`: the greatest `e` for which `x^e ∣ N` (an exact base-power/divisibility depth). The executable walk **stops at the first nonzero quotient residual**, rather than exhaustively iterating through all potential depth.
- `eMax`: the maximum exponent possible at that magnitude, `Nat.log x N = ⌊logₓ(N)⌋`.

Thus `0 ≤ eDepth ≤ eMax` for the valid domain. For a **composite** base, `eDepth` is a composite-base power depth, not a prime-adic valuation. Prime bases recover the usual prime-power exponent. `N = 0` produces `null` for both depths; `x < 2` is outside the valid certified/logarithmic domain.

The API exposes `(Q, r, eQ, er, eDepth, eMax)` directly. The earlier `primeex_qr_projection` remains available and retains its narrower semantics: `er = 0` alone is **not** an exponent certificate.

### Formal Lean certification

PEX8's compiled theorem smoke records the following declarations (under `FiveUP.UnitModular.PrimeEX`):

```lean
-- For hN : 0 < N and hx : 2 ≤ x:
eDepth_eq_some_iff_hasExactScaleDepth N x e hN hx
-- eDepth N x = some e ↔ FiveUP.HasExactScaleDepth x N e

eDepth_eq_some_iff_pow_dvd N x e hN hx
-- eDepth N x = some e ↔ x ^ e ∣ N ∧ ¬ x ^ (e + 1) ∣ N

eMax_eq_natLog N x hN hx
-- eMax N x = some (Nat.log x N)

es_native_exponent_eq_visibleDepth
-- For n>0 and p in ExactSpecies.nativePrimeSupport n:
-- (encode6 n p).eDepth = some (ExactSpecies.nativeExponentValue n p)
```

`#print axioms` for the depth and species theorems reported only Lean's usual `propext`, `Classical.choice`, and `Quot.sound`. No custom axiom is reported in the supplied smoke evidence.

## 3. Accepted Lean modules

| Module | Contribution | Host status |
|---|---|---|
| `PEX1` — `PEX1_PrimeEXCoordinate.lean` | Four-field coordinate (Q,r,eQ,er), qrEncode pairing and domain groundwork | compiled |
| `PEX2` — `PEX2_PrimeEXAlgebra.lean` | Arithmetic identities and reconstruction for the two quotient/residual layers | compiled |
| `PEX3` — `PEX3_PrimeEXQuotientBridge.lean` | Bridge quotient iteration and residual coordinates to native modular arithmetic | compiled after v0 1 2 repair |
| `PEX4` — `PEX4_PrimeEXDepthBridge.lean` | Base-power divisibility / exact-scale-depth correspondence through existing HasExactScaleDepth | compiled |
| `PEX5` — `PEX5_PrimeEXPrimeArithmetic.lean` | PrimeDepth, prime-power exactness and uniqueness | compiled |
| `PEX6` — `PEX6_PrimeEXSpeciesBridge.lean` | Bridge PrimeEX prime depth to Track F ExactSpecies native exponent/support | compiled |
| `PEX7` — `PEX7_PrimeEXVisible.lean` | Six-field visible encode6 and executable eDepth/eMax, Lean API projection | compiled |
| `PEX8` — `PEX8_PrimeEXDepthCertified.lean` | Prove computed eDepth equals exact-scale certificate and maximal power divisor; Nat.log eMax bridge | compiled after v0 3 1 proof repair |

**Module locations:** PEX sources under `Computational_and_Arithmetic/Modular_Signatures/PrimeEX/`, smoke tests under `Verification/PrimeEX/`. The API extension is in `API/Lean/MURHPCNativeAPIService.lean`. Existing Lean source was preserved except for the reviewed additive service change and source changes previously incorporated into the kernel.

## 4. Runtime signature examples (real Lean service)

| N | x | Q | r | eQ | er | eDepth | eMax |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 0 | 0 | 0 | 0 | `null` | `null` |
| 1 | 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| 180 | 3 | 60 | 0 | 20 | 0 | 2 | 4 |
| 243 | 3 | 81 | 0 | 27 | 0 | 5 | 5 |
| 72 | 2 | 36 | 0 | 18 | 0 | 3 | 6 |
| 36 | 6 | 6 | 0 | 1 | 0 | 2 | 2 |
| 531441 | 9 | 59049 | 0 | 6561 | 0 | 6 | 6 |
| 1152921504606846976 | 2 | 576460752303423488 | 0 | 288230376151711744 | 0 | 60 | 60 |

Call pattern with installed v0.4.7 client:

```python
from pathlib import Path
from murhpc_native_api import NativeLeanHPC

with NativeLeanHPC(Path.home() / 'Fork/FiberSpaceCombined', timeout=300) as api:
    print(api.health())
    print(api.request('primeex_six_fields', n='180', d='3'))
    # Q=60, r=0, eQ=20, er=0, eDepth=2, eMax=4
```

`primeex_qr_projection` continues to expose the original two QR layers. The direct service test checked 17 inputs and their backward-compatible QR results, including `N=0`, composite bases and large prime powers.

## 5. API reacceptance: cause, repair, evidence

The installed v0.4.6 wheel was originally accepted for **31 operations**. A new Track C import closure and the PrimeEX service extension made the old client baseline stale. The collected matrix checked **427 old pins**: **424 matched, 3 changed, 0 missing**.

| Changed accepted input | Previously accepted SHA-256 | Current reviewed SHA-256 |
|---|---|---|
| `API/Lean/MURHPCNativeAPIService.lean` | `49a67d952df1c23568b1e1aa8411ac5092596cf324a98a6c6fc67805a1676405` | `6b3e04efada1ac156dd1e7746ed766990034f93efe596a43d3cfd621c4e87e7e` |
| `TrackC/Integration/TrackC.lean` | `febcba740c70e55def22afc07c36479a679746c5d97018dc28f2bca504959a46` | `d1e6b5a366ce78d2fe7f5b6fd8bd1b0981f4eb09b3e7c559fbc7ea63d6f977a5` |
| `lakefile.toml` | `26a589007896323cba55d082fd92815af126f831c7a81ddf85b951b2606301b9` | `3a719f85a455fc42eca44f5d668ee5144d781018bf87baa46e4bc993fc00555b` |

`TrackC/Integration/TrackC.lean` introduced ten additive imports covering joint-phase, clipped-witness and two-witness floor modules. The native service added PrimeEX's import, handler and operation inventory. `lakefile.toml` also changed. The old installed-client guard appropriately rejected the modified Track C checksum; **this was not an arithmetic counterexample**.

The original v0.4.6 `smoke_native.py` initially failed before running tests because it imported its embedded v0.4.6 client and expected 31 operations. The compatibility copy changed **only** the imported client path to the staged, fully pinned v0.4.7 version and the expected operation count to 32; the **1,883 substantive assertions remained unchanged**. This run passed against real Lean responses.

The new client candidate preserved the original baseline validation and dependency checks, added PrimeEX PEX1–PEX8 + smoke files to the reviewed pin set, and retained the resource policy: **6 CPUs, 12,000,000,000 aggregate RSS bytes, 14,400 seconds**. No old hash was silently overwritten to force acceptance; the final receipt was generated only after all gates passed.

### Acceptance gate checklist

| Gate | Verified outcome |
|---|---|
| PEX1–PEX8 smoke and certification | PASS (PEX8 initial proof defects repaired in v0.3.1) |
| Track C import closure, API service and axiom review | PASS |
| Pinned sources/controls | 438 matching candidate pins, dependency revisions checked |
| Lean compiled artifacts checked | 445 |
| Historical API assertions | 1,883 / 1,883 PASS |
| Direct PrimeEX test inputs | 17 / 17 PASS |
| Original operations preserved | 31 / 31 retained |
| New operations | `primeex_six_fields` added → 32 total |
| Final distinct receipt | `MURHPCNativeAPIReceipt_v047.json` generated |
| Staged candidate client | PASS |
| Installed client v0.4.7 | `INSTALLED_CLIENT_ACCEPTED` |

**Receipt:** `~/Fork/FiberSpaceCombined/MURHPCNativeAPIReceipt_v047.json`  
**Receipt SHA-256:** `b31e331f4abecaece72cebcb789833fd2594c449388070197975cb6e82850414`  
**Previous receipt:** original v0.4.6 receipt unchanged.  
**Rollback wheel:** `~/Downloads/MURHPC_Native_API_v0_4_6_paired_phase_candidate/dist/murhpc_native_api-0.4.6-py3-none-any.whl`.

### Chronology of resolved issues

1. PEX1–PEX6 built as additive modules; PEX3 required a targeted proof/source repair before acceptance.
2. PEX7 supplied six-field calculation and added the native API operation; its Lean smoke compiled.
3. The initial PEX8 proof failed on quotient positivity and two option-condition goals; v0.3.1 repaired proof tactics **without changing its mathematical statement or the runtime algorithm**.
4. Direct Lean service passed 32-operation health and 17 PrimeEX cases; the installed v0.4.6 client initially rejected changed pinned inputs.
5. A full drift audit found three revised inputs. The staged v0.4.7 client passed 438 pins, seven review stages and direct PrimeEX checks.
6. The legacy regression compatibility copy passed all 1,883 substantive assertions, preserving the original checks.
7. The finalizer generated a distinct v0.4.7 receipt; the staged client passed, the new wheel was installed, and the installed client passed.
8. The user created and uploaded checkpoint `FiberSpace-Oct10_CMB_API_0_4_7_PrimeEX_Accepted` to Git (user report, no commit ID independently verified here).

## 6. Research significance and boundaries

- The visible depth is **proved** to represent maximal base-power divisibility on its stated natural-number domain, not merely observed across sampled inputs.
- For supported primes, the newly exposed depth agrees with the Track F ExactSpecies native exponent interface, so downstream exact-species experiments can reuse certified calculations.
- Original quotient/residual coordinates and all 31 earlier API operations remain supported; no forced CRT implementation or independent Python arithmetic fallback was introduced.
- This is an **accepted infrastructure and arithmetic checkpoint**. It neither claims complete exact-species proof coverage beyond the cited bridges nor resolves the separate analytic/combinatorial step needed for Goldbach or Twin Primes.

## 7. Next-use and preservation notes

The API is ready for read-only research using `primeex_six_fields` as an accepted operation. Keep the accepted checkpoint, receipt, wheel and test reports together. Any further kernel changes that affect pinned inputs should trigger a new review/acceptance rather than bypassing the source guard. The `if_neg` deprecation warning in PEX8 can be cleaned up in a future version, but is not a build or acceptance failure. Existing `mathlib` and `batteries` local-change warnings likewise did not block this acceptance.

## 8. Evidence index (files received in this conversation)

- `BUILD_PEX_DepthCertifiedSmoke.log` — Lean theorem signatures and #print axioms show only standard axioms
- `LIVE_API_DIRECT_RESULTS.json` — 17 real Lean six-field results + backwards-compatible QR, 32-operation health
- `PRIMEEX_V047_REACCEPTANCE_MATRIX.json` — 427 original pins: 424 match, 3 changed, 0 missing; 31 original names present
- `REACCEPTANCE_REVIEW_RESULTS(1).json` — Seven Lean/API review stages passed; legacy harness initially blocked
- `legacy_1883.log` — Original v0.4.6 harness rejected newer TrackC hash before running tests
- `LEGACY_V047_RECHECK.json` — 1,883 unchanged legacy test assertions pass with the staged v0.4.7 client
- `FINAL_V047_ACCEPTANCE_REPORT.json` — 438 pins, 7 review stages, 1,883 legacy checks, 17 PrimeEX cases, 445 artifacts, 27 axiom reports; v0.4.7 acceptance receipt issued
- `INSTALLED_V047_VERIFICATION.json` — Installed Python client v0.4.7 accepted with 32 operations and service 0.4.6

### Version split and provenance

- **Python client:** `murhpc-native-api==0.4.7`, installed and accepted.
- **Lean service/protocol version:** `0.4.6`, intentionally unchanged.
- **New operation:** `primeex_six_fields`, **32 operations total**.
- **Git upload and checkpoint:** reported by user; this document does not assert an independently verified remote or commit hash.
- **Companion JSON:** machine-readable definitions, theorems, acceptance results, diffs, milestones, operations, examples and proof-status boundaries.
