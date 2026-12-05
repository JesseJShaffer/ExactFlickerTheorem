# Run 36 Reproduction & Custody Manifest (`MANIFEST_R36.md`)

**Lab Directory:** `research/Run36_LemniscateQuad_Geode_Variational_Lab/` (`8` files exact: `3` producers, `3` deterministic JSON receipts, `RESEARCH_LOG_36.md`, `MANIFEST_R36.md`; `0` `.csv`, `0` `__pycache__`)  
**Date:** `2026-12-05`  
**Stage:** Stage II (strictly AFTER Stage I `ExactFlickerTheorem v3.0.0` / `Run 24` received `auditor_r24_p3` **`UNCONDITIONAL PASS`**)  
**Epistemic Tier:** Strictly Tier `(C)` `NFF-LAW-2c+` Python exact-arithmetic & bisection-discovery research lab (`0` `.lean` edits, `0` `Tracking/**` edits, `0` `lakefile.toml` edits, `0` edits to `research/LegendreLMT/**` or prior `research/Run14B*`..`research/Run35*`).

---

## 1. File Integrity Table (`8` Files: `7` Content Digests + Self-Manifest)

| # | File | Bytes | File SHA-256 | Role |
|---|---|---:|---|---|
| `1` | [probe_r36_w1_rh_lemniscate_quad_entropy_geode.py](probe_r36_w1_rh_lemniscate_quad_entropy_geode.py) | `99,800` | `40ebb81ec00b68ecacf211bc7303ca96e224276bba654f3e6589023e647ae368` | Worker 1 producer (RH `#085` Lemniscate + `24-M5` 4-Quad/8-Octant, Bareiss Rayleigh entropy & Basis B diagnosis, `Option B` 4D K-orial Geode) |
| `2` | [receipt_r36_w1_rh_lemniscate_quad_entropy_geode.json](receipt_r36_w1_rh_lemniscate_quad_entropy_geode.json) | `56,838` | `82ed7d72f3df9ced807b5e6f5341d380ed59a925f65e6a4a273ea155f2b0af79` | Worker 1 deterministic receipt (`all_checks_ok: true`, `13` positive native operator receipts) |
| `3` | [probe_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.py](probe_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.py) | `90,043` | `e7efee798f8f236140e156de9ffb46357916d74594c531988ab931de504d5e61` | Worker 2 producer (Goldbach Lemniscate void, `24-M5` dihedral, `V1 ⊕ V2`, `#013/#066` Quotient-Shear, `varFlogWitness`, `#150` `Pven` Catalan, `k=2..6` reciprocity, `R35-GUARD-W2-02` drift) |
| `4` | [receipt_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.json](receipt_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.json) | `107,086` | `3af0e339f456a37a7ac6946361a06997c25eebc3c6392da16d70141777e6b700` | Worker 2 deterministic receipt (`all_checks_ok: true`, `19` positive native operator receipts) |
| `5` | [probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py](probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py) | `82,285` | `960cb7daf59c410029581bdc686a129e06789162c735f8b4db2bfde4846f05a3` | Worker 3 producer (Legendre Lemniscate + `24-M5`, `≤ 64×64` Bareiss divisor-Gram crests, Period-`W` waves, `{2,3,5,7}` `CC-7`, `y=N^{2/3}` `P-2`, `> 10^{100}` pullback) |
| `6` | [receipt_r36_w3_legendre_lemniscate_bareiss_crest_wave.json](receipt_r36_w3_legendre_lemniscate_bareiss_crest_wave.json) | `54,079` | `ea531ff72bcfd1aa99f8bbeb81b2dfe8cdc45020a673aef3403470216c468e56` | Worker 3 deterministic receipt (`all_checks_ok: true`, `14` positive native operator receipts) |
| `7` | [RESEARCH_LOG_36.md](RESEARCH_LOG_36.md) | `20,489` | `46b4cec0a2579d31c2ff884494f9918718eeaead6100e472cebf56b701dcdd14` | Synthesis of all `12` `R36-POS-*` gates, `6` honest `R36-GUARD-*` barriers, `6` Tier-A `v3.1.0` Lean promotion candidates, and queued `Run 37` |
| `8` | [MANIFEST_R36.md](MANIFEST_R36.md) | *(self)* | *(computed externally at audit)* | Reproduction commands, `2×` sequential timings, canonical digests, and `27/27` Stage I invariance custody |

---

## 2. Canonical Receipt Digests & 2× Fresh Sequential Timings

All canonical `results_sha256` digests are computed as `sha256(json.dumps(obj["results"], sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8"))`. Wall-clock timings are printed to `stdout` only and excluded from all JSON receipts so consecutive fresh invocations are byte-identical (`< 120 s` each).

| Worker | Run 1 Wall Time | Run 2 Wall Time | Byte-Identical | `prospective_forecast_sha256` | Canonical `results_sha256` (`ensure_ascii=False`) | Receipt File SHA-256 |
|---|---:|---:|:---:|---|---|---|
| **`R36-W1`** | `14.37 s` | `14.50 s` | **YES** | `defa2c6df892274adfeb3008a37f5fc697135ee0be1d0393b8807a9962e4b4c5` | `7590be1846c80ba6370cfe8aa2a60b3946c096c59b8435321a67a27ba05ff558` | `82ed7d72f3df9ced807b5e6f5341d380ed59a925f65e6a4a273ea155f2b0af79` |
| **`R36-W2`** | `7.61 s` | `7.56 s` | **YES** | `fe826d16d87510a3ce7256546f6de6317ed6bb525d0e081e7c3921e78f96cd3f` | `5245f625b603857b6f37c48763b5d36c457c778b67ae7da81244ff08bea995e8` | `3af0e339f456a37a7ac6946361a06997c25eebc3c6392da16d70141777e6b700` |
| **`R36-W3`** | `32.56 s` | `32.12 s` | **YES** | `582b0d54e142180a965ac37c4a167f2e9db0e0251f68820f663689186f76bce7` | `6ab444c1a6ab2ac0d46ea5eab05c9070744aec30444ae6e10cdfc4b130b68e48` | `ea531ff72bcfd1aa99f8bbeb81b2dfe8cdc45020a673aef3403470216c468e56` |

---

## 3. `27/27` Stage I SHA-256 Invariance Table (`v3.0.0` / `Run 24`)

All `27` Stage I files outside `research/` remain untouched on disk (`0` mismatches). Note on the Stage I lock manifest: `25/25` full `64`-hex entries match disk byte-for-byte, and the remaining `2` entries (`#8` `25-M1b` and `#9` `25-M2a`, whose Stage I lock lines elided 13/14 interior characters) match both their Stage I prefix+suffix and the full `64`-hex digests independently recorded in `R36-W1` and `R36-W2` `input_custody_sha256`.

| # | Stage I File (Relative to `ExactFlickerTheorem/`) | Verified Disk SHA-256 | Stage I Lock Status |
|---:|---|---|---|
| `1` | `Goldbach/Research/PairedContinuation/LegendreGapPhase.lean` | `efa803b5c013f096a22336bc04e6f716184d91c9005953acf019266ebb734588` | **INVARIANT (`64/64`)** |
| `2` | `Goldbach/Research/PairedContinuation/CofactorWindow.lean` | `746b0b230808ded6e7f5e9ff2e365d1b64ab86e7507d9b436359c06ce9756b48` | **INVARIANT (`64/64`)** |
| `3` | `Goldbach/Research/PairedContinuation/LegendreShellPowerTail.lean` | `32cfb8604143f614abd21f09e83607dea97342fd5ffed2afa2ab14014ffc2b6a` | **INVARIANT (`64/64`)** |
| `4` | `Goldbach/Research/PairedContinuation/PredecessorGapBoundary.lean` | `3e69bb424a2ba204e0b05633a34e4887e6e45606b15a269886f934d04febf12b` | **INVARIANT (`64/64`)** |
| `5` | `Goldbach/Research/PairedContinuation/LegendreBisectionOverlap.lean` | `ad250c9c1bfd25c63bdc4c698f7f61535e6e3bde6a09005c4217df3e9544ae54` | **INVARIANT (`64/64`)** |
| `6` | `Goldbach/Research/PairedContinuation/LegendreFirstMixedBand.lean` | `6f8c1928699166bc13f5ba0838d2236aa01a62ee2b9dc9129f480aff4a77344d` | **INVARIANT (`64/64`)** |
| `7` | `RiemannHypothesis/Research/TypedFPSKSchurContractionAndNewtonianTailBridge.lean` | `a32b619f29d9398c1a2ef4c162f02f622b73946eb18588804d67b9c1edf736f5` | **INVARIANT (`64/64`)** |
| `8` | `RiemannHypothesis/Research/UniversalOrderKFussCatalanAndBringJerrardBridge.lean` | `eb09d354090f52e864aba529d47e718f0f515461522308de591d7af99c1307a9` | **INVARIANT (`51/51` prefix+suffix & `R36-W1` `64/64`)** |
| `9` | `Goldbach/Research/PairedContinuation/SeventeenVersionPn1AndResidueExtractionBridge.lean` | `a0e664db23522d593e9c3b61e7c639209c6699e7eece77727db312f244c096d4` | **INVARIANT (`50/50` prefix+suffix & `R36-W2` `64/64`)** |
| `10` | `Goldbach/Research/PairedContinuation/CardanoToroidalDihedralQuarticTurnoverBridge.lean` | `7483d0445df050e620c2c8acecc776ff26ca54f4800fffd5ff1005b2cdc1e47a` | **INVARIANT (`64/64`)** |
| `11` | `Goldbach/Research/PairedContinuation/LegendreShellMarginAndCrest30Bridge.lean` | `486c61351c3b4137e1d3f9e5bf69c45eb7b527afc2f62c3d6e51d1fe0f9eb44e` | **INVARIANT (`64/64`)** |
| `12` | `Goldbach/Research/PairedContinuation/LegendreShadowStepAndVariationalCofactorBridge.lean` | `3be5dc4480b0a09532813af5312cd8c77933eaebd77af7a0b5b686c45e710254` | **INVARIANT (`64/64`)** |
| `13` | `Goldbach/Research/PairedContinuation/LegendreDoubleLargeCofactorAndFirstStrikeBridge.lean` | `5037332a126f7748db98aff9cdfa427cf14291bd6346f65718e4570827c0a877` | **INVARIANT (`64/64`)** |
| `14` | `Goldbach/Research/PairedContinuation/LegendreDivisibleAnchorAndPerfectFramePullbackBridge.lean` | `90cacf97be58a5fcdcea97dddcda47145ee6a5305469675d89fdd57ad783c301` | **INVARIANT (`64/64`)** |
| `15` | `Goldbach/Research/PairedContinuation/NewtonianAtomAndKorialRadixWitnessBridge.lean` | `148e4ab0cc8852892dfecfb20d0bf0d362f31f5b95511deb0c19781135a835f2` | **INVARIANT (`64/64`)** |
| `16` | `Goldbach/Research/PairedContinuation/RSCCubicGeodeCollapseAndPillar17BundleBridge.lean` | `4feff5a8b75d3b517665b7395b5eb76303aee6dc29eb3d74c4a1b87ada0457ce` | **INVARIANT (`64/64`)** |
| `17` | `Goldbach/Research/PairedContinuation/ExactFlickerFrameworkMasterCapstone.lean` | `fab392184b405ccac87c4809d6efe459b193712130b58af0c725f067db7f35c8` | **INVARIANT (`64/64`)** |
| `18` | `Tracking/Build_Audits/AxiomAudit.lean` | `364571cbc36cb8eed8c6dd0b945aa7ced09b1b840aecbfd38cc48f3091b5f44b` | **INVARIANT (`64/64`)** |
| `19` | `Tracking/Build_Audits/research_legacy_baseline_v1_17_0.json` | `77125de94bf000a232fec6ec7b3b21f263618417cc1bd2548141a801b655be29` | **INVARIANT (`64/64`)** |
| `20` | `Tracking/Master_Guardrail_Registry.md` | `88d72035d597cdad090bdbc8ab5a79b822cadcf29f0c3da12a836d2f36fedd6f` | **INVARIANT (`64/64`)** |
| `21` | `Tracking/RH_GRH_Countercase_Attack_Plan.md` | `21011a722d1fe15828ea7fb71f80c0f645e30de9f1e7dd25a290f275c7529e44` | **INVARIANT (`64/64`)** |
| `22` | `Tracking/00_Tracking_Index.md` | `550e68579d17ad09f3f67f31830f255f9a8dbd00bdd5f5842a292a88d5ed2d39` | **INVARIANT (`64/64`)** |
| `23` | `Tracking/Closures.MD` | `31cc2bb9907bd312ff209969f53d6789dad1900b54ba298b2fde5dc598ffa339` | **INVARIANT (`64/64`)** |
| `24` | `Tracking/GRH_Stage10_Research_Running_Log.md` | `4222bef28c8413ee2a9db8c195f2a3a41b2fe7dd62c632877385eded079c1b80` | **INVARIANT (`64/64`)** |
| `25` | `Tracking/Goldbach_Unconditional_Theory_Tracker.md` | `f3bf13971fe3228f989a5e41747cad36d5b4bca6011de9ef8e178cda69eab08b` | **INVARIANT (`64/64`)** |
| `26` | `Tracking/Goldbach_Proof_Path_Scoreboard.md` | `a8e61796d987cbbaf6b900399fd6eb4dfbb3fb542a78fbf902832737886f0d3a` | **INVARIANT (`64/64`)** |
| `27` | `Tracking/Legendre_Unconditional_Theory_Tracker.md` | `2d0f6f49c79c316bd155db71e347549b1d8281e5a0ef556676f0a69b671d2545` | **INVARIANT (`64/64`)** |

---

## 4. Exact Reproduction & `NFF-LAW-2c+` Audit Commands

Run from `/home/nothideokuze/NewMagik/ExactFlickerTheorem` using two fresh sequential interpreters per producer:

```sh
PY=/home/nothideokuze/VirtualFiles/venv/bin/python3
LAB=research/Run36_LemniscateQuad_Geode_Variational_Lab

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r36_w1_rh_lemniscate_quad_entropy_geode.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r36_w1_rh_lemniscate_quad_entropy_geode.py"

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r36_w2_goldbach_lemniscate_shear_v1v2_varflog.py"

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r36_w3_legendre_lemniscate_bareiss_crest_wave.py"

"$PY" -B Tracking/Build_Audits/audit_nff_research_lab.py "$LAB/" --mode eft --json --require-receipt
```

**Verified Audit Result:** `audit_nff_research_lab.py --mode eft --json --require-receipt` returns **`passed: true, violation_count: 0`** (`3` Python producers, `3` JSON receipts, `0` `.csv` files, `0` `__pycache__` directories, exact `8` files in directory, `0` raw fixed-depth denominator artifacts, and `0` scratch-directory paths).
