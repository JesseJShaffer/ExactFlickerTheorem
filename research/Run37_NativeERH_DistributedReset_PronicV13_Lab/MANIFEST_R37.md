# Run 37 Reproduction & Custody Manifest (`MANIFEST_R37.md`)

**Lab Directory:** `research/Run37_NativeERH_DistributedReset_PronicV13_Lab/` (`8` files exact: `3` producers, `3` deterministic JSON receipts, `RESEARCH_LOG_37.md`, `MANIFEST_R37.md`; `0` `.csv`, `0` `__pycache__`)  
**Date:** `2026-12-05`  
**Stage:** Stage II (strictly AFTER Stage I `ExactFlickerTheorem v3.1.0` / `Run 25` received `auditor_r25_p3` **`UNCONDITIONAL PASS`**)  
**Epistemic Tier:** Strictly Tier `(C)` `NFF-LAW-2c+` Python exact-arithmetic & bisection-discovery research lab (`0` `.lean` edits, `0` `Tracking/**` edits, `0` `lakefile.toml` edits, `0` edits to `research/LegendreLMT/**`, `research/MUR_Closure_Research_Handoff_2026-12-05/**`, `research/GAP_L1_V12_CrossPollination_Research/**`, or prior `research/Run14B*`..`research/Run36*`).

---

## 1. File Integrity Table (`8` Files: `7` Content Digests + Self-Manifest)

| # | File | Bytes | File SHA-256 | Role |
|---|---|---:|---|---|
| `1` | [probe_r37_w1_native_erh_eight_octant_siegel_zerocollar.py](probe_r37_w1_native_erh_eight_octant_siegel_zerocollar.py) | `121,112` | `0e7df04865456941b6385535e540e18bb6f4ac5d082a12c3f4881f9ee1e6506c` | Worker 1 producer (Native ERH / Siegel: finite `3 ≤ D < 8192` supply base [`ERH-GUARD-01`], `GRH46` two-sided zero-collar Bareiss PD [`ERH-GUARD-02`], 8-Octant RHP extinction, `FLog`/`PLog`, `+2D` flips & twisted reset) |
| `2` | [receipt_r37_w1_native_erh_eight_octant_siegel_zerocollar.json](receipt_r37_w1_native_erh_eight_octant_siegel_zerocollar.json) | `68,990` | `1dd08672974d53ef2450c9fc8a08e3fbdc294c7300144d502d5f500ea3239055` | Worker 1 deterministic receipt (`all_checks_ok: true`, `19` positive native operator receipts) |
| `3` | [probe_r37_w2_goldbach_v13_twoclock_pronic_cubic.py](probe_r37_w2_goldbach_v13_twoclock_pronic_cubic.py) | `103,679` | `4f5ef3ee8387c9b2bdcc5d85fd87f1e2d2ce8633f763400f157252f71de6bffc` | Worker 2 producer (Goldbach pure-addition V13 two-clock exact union replay on `12` frozen + `12` OOS rows, Pronic `N(N+1)` half-shells, cubic absorption, `E ↦ E+2` zero-persistence & `R36-GUARD-W2-02` compression) |
| `4` | [receipt_r37_w2_goldbach_v13_twoclock_pronic_cubic.json](receipt_r37_w2_goldbach_v13_twoclock_pronic_cubic.json) | `146,898` | `3cb8fa03ca971052aa897c98e94a73a3513a2824e1d0686d48a82c01b4a3f111` | Worker 2 deterministic receipt (`all_checks_ok: true`, `23` positive native operator receipts) |
| `5` | [probe_r37_w3_legendre_19primorial_distributed_reset_perelman.py](probe_r37_w3_legendre_19primorial_distributed_reset_perelman.py) | `101,890` | `6daba622b9a07d07f134751bd6d8a9b71a84b7bca287b3dfad470b5ad368bf56` | Worker 3 producer (Legendre `19#` `15×15` Bareiss Schur & `c = 1.018` dual-price replay, Lemniscate + `24-M5`, Saito distributed reset discrepancy on full vs. Pronic half-shells & integrated Perelman functional) |
| `6` | [receipt_r37_w3_legendre_19primorial_distributed_reset_perelman.json](receipt_r37_w3_legendre_19primorial_distributed_reset_perelman.json) | `111,351` | `2bb6046f4e91f75b2dfb9bdb289d49991c51ea1c517ba193305b4e313f8c5602` | Worker 3 deterministic receipt (`all_checks_ok: true`, `15` positive native operator receipts) |
| `7` | [RESEARCH_LOG_37.md](RESEARCH_LOG_37.md) | `24,995` | `d8afe11da557a3f58d567e756a1733a295e68f417f32e7e00105fe9f43f2b619` | Synthesis of all `10` `R37-POS-*` gates, `8` honest `R37-GUARD-*` barriers, `6` Tier-A `V3.2-*` Lean promotion candidates, and queued `Run 38` |
| `8` | [MANIFEST_R37.md](MANIFEST_R37.md) | *(self)* | *(computed externally at audit)* | Reproduction commands, `2×` sequential timings, canonical digests, and `30/30` Stage I invariance custody |

---

## 2. Canonical Receipt Digests & 2× Fresh Sequential Timings

All canonical `results_sha256` digests are computed as `sha256(json.dumps(obj["results"], sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8"))`. Wall-clock timings are printed to `stdout` only and excluded from all JSON receipts so consecutive fresh invocations are byte-identical (`< 120 s` each).

| Worker | Run 1 Wall Time | Run 2 Wall Time | Byte-Identical | `prospective_forecast_sha256` | Canonical `results_sha256` (`ensure_ascii=False`) | Receipt File SHA-256 |
|---|---:|---:|:---:|---|---|---|
| **`R37-W1`** | `22.87 s` | `22.28 s` | **YES** | `3b9e2ec8b38501e78c7a3da19bdda8a36ac0efacdaac530c1504ac64c861cb59` | `4805f642b85a79dc947a469af08cb6a6c1b0e3b54a1d5907c1dc797e93af6b8f` | `1dd08672974d53ef2450c9fc8a08e3fbdc294c7300144d502d5f500ea3239055` |
| **`R37-W2`** | `12.25 s` | `11.97 s` | **YES** | `8ecbf94ab5c2f1bfc78fb05fddd7cdc651a809da4e07cc09e145b26e1754ed78` | `1a7f1c9ad7021e2d7881df7fd58ef1f9a97ac40b7704aa8d94a98ccb740fe599` | `3cb8fa03ca971052aa897c98e94a73a3513a2824e1d0686d48a82c01b4a3f111` |
| **`R37-W3`** | `42.17 s` | `40.32 s` | **YES** | `10b2f7ed090ff9f756c53ed0ea11e977985b3c1cf95af2405d03e35c1acb3a81` | `576b811084af68182f11a68f3391a6493972026870749711ed2a4cc4043665cf` | `2bb6046f4e91f75b2dfb9bdb289d49991c51ea1c517ba193305b4e313f8c5602` |

---

## 3. `30/30` Stage I SHA-256 Invariance Table (`v3.1.0` / `Run 25`)

All `30` Stage I files outside `research/` remain untouched on disk (`0` mismatches, `30/30` full `64`-hex byte-for-byte match against the locked Stage I manifest sealed by `auditor_r25_p3`).

| # | Stage I File (Relative to `ExactFlickerTheorem/`) | Verified Disk SHA-256 | Stage I Lock Status |
|---:|---|---|---|
| `1` | `Goldbach/Research/MirroredMUR/AdmissibleWaveOffsets.lean` | `c5c31fac2f651ef6fb564e2d397ca4884417f6ecee396f6f8823cb2d59057d39` | **INVARIANT (`64/64`)** |
| `2` | `Goldbach/Research/MirroredMUR/OrderedVoidTransfer.lean` | `e550937bb8b66d95b448bd915c39881d2e7251a99ecf9bf4eff57aed4a4b8647` | **INVARIANT (`64/64`)** |
| `3` | `Goldbach/Research/MirroredMUR/ProportionalSlack.lean` | `d6e5adf31caa221a087d67655505ce8f6315053cfe3794c027d9c796dd641e49` | **INVARIANT (`64/64`)** |
| `4` | `Goldbach/Research/MirroredMUR/ShellFTDMReadout.lean` | `20e5795e96778227730207aca69bee00e29c4788ae194702c0cc8322c20fd10a` | **INVARIANT (`64/64`)** |
| `5` | `Goldbach/Research/MirroredMUR/ShellShadowMoments.lean` | `05c5d9baf9fdc164267faa7b8f2a3e5833b6f39ae4427b37215de6097f0b3d45` | **INVARIANT (`64/64`)** |
| `6` | `Goldbach/Research/MirroredMUR/SpatialVoidMargin.lean` | `3c7c41b5720447db677726a9c29c6e3e6b2ff2526e10e691fb600c319b8c2117` | **INVARIANT (`64/64`)** |
| `7` | `Goldbach/Research/MirroredMUR/VoidCofactorRelease.lean` | `039605e0832cc9ee354642d4cec4cc50849691ffd3ae79c6542bbebcba3520d7` | **INVARIANT (`64/64`)** |
| `8` | `Goldbach/Research/PairedContinuation/ExactFlickerFrameworkV3MasterCapstone.lean` | `7e8bb7a0a7a84efc0bfd7fa26c8680e844dea47329131aa4624b7cdb89497d61` | **INVARIANT (`64/64`)** |
| `9` | `Goldbach/Research/PairedContinuation/JordanTotientBareissCrestAndDistributedResetBridge.lean` | `43ddaba96569e8fc03c086f7aadbefe1bd8a655c8249036e9986056160500fa9` | **INVARIANT (`64/64`)** |
| `10` | `Goldbach/Research/PairedContinuation/LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge.lean` | `80e1ef5a6b53eab958977f1e9a769ba8df2ee55a49d1edc04f2725e9d96d8633` | **INVARIANT (`64/64`)** |
| `11` | `Goldbach/Research/PairedContinuation/LegendrePhaseTwoSpeciesAndUnitaryMomentBridge.lean` | `d8a8eb5348a0cf7d7036dfc3e6d556e2615fd056d29095f61f9e40cd8624d37a` | **INVARIANT (`64/64`)** |
| `12` | `Goldbach/Research/PairedContinuation/LegendreWaveAbelCC7AbsorberAndCubeDebitBridge.lean` | `b94ff9f360e953fab06bd65ab851221491125dafd625ee5e9e271c4cea59d387` | **INVARIANT (`64/64`)** |
| `13` | `Goldbach/Research/PairedContinuation/LemniscateGoldbachVoidAndQuotientShearBridge.lean` | `6f5cd65ee51b71699e11ca7509e0962ae7e956f89c369ca35b05616458cc0a94` | **INVARIANT (`64/64`)** |
| `14` | `Goldbach/Research/PairedContinuation/NativeERHEightOctantExtinctionAndSplitUnitaryBridge.lean` | `f819387d28b0c5cfba855c6f17d9fcc3fc8f2f14bff557d10912399c3470ee14` | **INVARIANT (`64/64`)** |
| `15` | `Goldbach/Research/PairedContinuation/Pillar18Run25V31MasterBundleBridge.lean` | `47d5b1ad144530b7910940591e138a070929f41ed543abb6211fa38e589c6b18` | **INVARIANT (`64/64`)** |
| `16` | `Goldbach/Research/PairedContinuation/VarFlogAbsorberDepth5AndPronicSemiprimeBridge.lean` | `7177be34232504cad69670128c3969e60dcffabce0917327ecef3e606da2ae32` | **INVARIANT (`64/64`)** |
| `17` | `RiemannHypothesis/Research/LemniscateFourQuadFPSKAndDistributedDriftBridge.lean` | `60ad03139ab4628ea6ca34d1f47e588e5f248e2b8d0006a978b3807046eaff7d` | **INVARIANT (`64/64`)** |
| `18` | `RiemannHypothesis/Research/ShiftedKorialGeodeAndRationalPincerBridge.lean` | `6534ffa432014be0184a82df7d5f3d2bf08e9dd038f8331a11e0abb4a3fddbd7` | **INVARIANT (`64/64`)** |
| `19` | `Tracking/00_Tracking_Index.md` | `5032d17498cb3ae09c2b43495052c2153985f579e010523255298b2dbb50f089` | **INVARIANT (`64/64`)** |
| `20` | `Tracking/Build_Audits/AxiomAudit.lean` | `55ca3f8524155e1019c9ab73e175478dde8f248867512819ac05d9e2cacfb510` | **INVARIANT (`64/64`)** |
| `21` | `Tracking/Build_Audits/research_legacy_baseline_v1_17_0.json` | `62ce53ca360bacc2a7e4f4b7ad3ad857193f7bfec105a2218d3a81aa3e5cdb28` | **INVARIANT (`64/64`)** |
| `22` | `Tracking/Closures.MD` | `c31b0d32d7729a8f3d85ec28d9e48da66c7f802ab272c200f77bb0155d33b157` | **INVARIANT (`64/64`)** |
| `23` | `Tracking/EFT_SetTheoretic_Logical_Map.json` | `38fc83e675c99821ea9f601d46c165a60d3dc4d8ef92886e0f3dec948974bd8f` | **INVARIANT (`64/64`)** |
| `24` | `Tracking/EFT_SetTheoretic_Logical_Map.md` | `8f92cb329b81efab0c14d34bc073909b74b83d271d8802afa6f9996890072df1` | **INVARIANT (`64/64`)** |
| `25` | `Tracking/GRH_Stage10_Research_Running_Log.md` | `a9c21044148729c381fe8d5ddf36aa35070a4410fe99bedc6335743ba790b48e` | **INVARIANT (`64/64`)** |
| `26` | `Tracking/Goldbach_Proof_Path_Scoreboard.md` | `93eaa81e58e80f8345b387e9fb378350bbc07aec7063359837211146ca4dae05` | **INVARIANT (`64/64`)** |
| `27` | `Tracking/Goldbach_Unconditional_Theory_Tracker.md` | `d469fa5b83e02081d47de81b3176bae767ee877519fdca93c4ad80ed7d69149c` | **INVARIANT (`64/64`)** |
| `28` | `Tracking/Legendre_Unconditional_Theory_Tracker.md` | `9f77dbe92861add3faea0cde7e82ad469bdbf411fba25cf48209a3a2bce1e61b` | **INVARIANT (`64/64`)** |
| `29` | `Tracking/Master_Guardrail_Registry.md` | `b2d9c2716f585864a4886d916c061319fb2c99f7775a6a7899a0872a18f00de6` | **INVARIANT (`64/64`)** |
| `30` | `Tracking/RH_GRH_Countercase_Attack_Plan.md` | `396ac1ef6964d5d9a4bf4ff153ef910c5b120d1533d59abe543bd2a7efe9200e` | **INVARIANT (`64/64`)** |

---

## 4. Exact Reproduction & `NFF-LAW-2c+` Audit Commands

Run from `/home/nothideokuze/NewMagik/ExactFlickerTheorem` using two fresh sequential interpreters per producer:

```sh
PY=/home/nothideokuze/VirtualFiles/venv/bin/python3
LAB=research/Run37_NativeERH_DistributedReset_PronicV13_Lab

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r37_w1_native_erh_eight_octant_siegel_zerocollar.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r37_w1_native_erh_eight_octant_siegel_zerocollar.py"

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r37_w2_goldbach_v13_twoclock_pronic_cubic.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r37_w2_goldbach_v13_twoclock_pronic_cubic.py"

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r37_w3_legendre_19primorial_distributed_reset_perelman.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r37_w3_legendre_19primorial_distributed_reset_perelman.py"

"$PY" -B Tracking/Build_Audits/audit_nff_research_lab.py "$LAB/" --mode eft --json --require-receipt
```

**Verified Audit Result:** `audit_nff_research_lab.py --mode eft --json --require-receipt` returns **`passed: true, violation_count: 0`** (`3` Python producers, `3` JSON receipts, `0` `.csv` files, `0` `__pycache__` directories, exact `8` files in directory, `0` raw fixed-depth denominator artifacts, and `0` scratch-directory paths).
