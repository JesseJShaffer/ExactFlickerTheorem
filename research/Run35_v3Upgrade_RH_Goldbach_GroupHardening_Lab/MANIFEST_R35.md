# Run 35 Reproduction & Custody Manifest (`MANIFEST_R35.md`)

**Lab Directory:** `research/Run35_v3Upgrade_RH_Goldbach_GroupHardening_Lab/` (`8` files exact: `3` producers, `3` deterministic JSON receipts, `RESEARCH_LOG_35.md`, `MANIFEST_R35.md`; `0` `.csv`, `0` `__pycache__`)  
**Date:** `2026-12-04`  
**Stage:** Stage II (strictly AFTER Stage I `ExactFlickerTheorem v2.9.0` / Run 23 received `auditor_r23_p3` **`UNCONDITIONAL PASS`**)  
**Epistemic Tier:** Strictly Tier `(C)` `NFF-LAW-2c+` Python exact-arithmetic & bisection-discovery research lab (`0` `.lean` edits, `0` `Tracking/**` edits, `0` edits to prior `research/Run14B*`..`research/Run34*`).

---

## 1. File Integrity Table (`7` Sealed Artifacts + Self-Manifest)

| File | Bytes | File SHA-256 | Role |
|---|---:|---|---|
| [probe_r35_w1_rh_typed_fpsk_schur_1s_cancellation.py](probe_r35_w1_rh_typed_fpsk_schur_1s_cancellation.py) | `130,435` | `78028b9ea4589d8e9f0eff16895dde7e33746aa18fda9d4a15e71c9a09ce4ac0` | Worker 1 producer (RH `#085` typed `FPSK`, `lcm(1..D)`, `Flog`/`kFlexp`, `5iBER` Schur, collective `1_S` & `D_+`) |
| [receipt_r35_w1_rh_typed_fpsk_schur_1s_cancellation.json](receipt_r35_w1_rh_typed_fpsk_schur_1s_cancellation.json) | `458,891` | `b8d8060164bcc4441fc76c92578adbff35c2023700773c6976a6fd9861453614` | Worker 1 deterministic receipt (`all_checks_ok: true`, `13` positive operator receipts) |
| [probe_r35_w2_goldbach_17ver_pn1_dihedral_quartic.py](probe_r35_w2_goldbach_17ver_pn1_dihedral_quartic.py) | `108,996` | `78ba0f846858aa8ea5178053071657247928e17706e849ce9d76557d4a171b61` | Worker 2 producer (Goldbach 17-version `P(n+1)` `[y^X]`, `E^{1/4}` quartic cap, Cardano `T(E)`, `24-M5` toroidal/octant, `5iBER` dihedral) |
| [receipt_r35_w2_goldbach_17ver_pn1_dihedral_quartic.json](receipt_r35_w2_goldbach_17ver_pn1_dihedral_quartic.json) | `131,691` | `32729d24316cdfd1108c9bb4ad186d8a3e00bddde42e44aaf868cc9279cb01ad` | Worker 2 deterministic receipt (`all_checks_ok: true`) |
| [probe_r35_w3_legendre_cubic_summation_pullback.py](probe_r35_w3_legendre_cubic_summation_pullback.py) | `92,859` | `67d4c56d4bd217a6ab60c3d999728aafbb6f4fa5a63baa2b4c6dc00cbeefaa2b` | Worker 3 producer (Legendre Cardano cubic-band summation, `1_prime = Φ_W + A_W - 1_S`, Perfect Frames, `> 10^{100}` zero-allocation pullback) |
| [receipt_r35_w3_legendre_cubic_summation_pullback.json](receipt_r35_w3_legendre_cubic_summation_pullback.json) | `154,756` | `102f0a4248695747069ac2a030c2b9be888e1baf6b5e576d5a819d71dd825439` | Worker 3 deterministic receipt (`all_checks_ok: true`, `12` positive operator receipts) |
| [RESEARCH_LOG_35.md](RESEARCH_LOG_35.md) | `20,071` | `a2b977441459b9c034aef560191e2340888cfc0406302cacddc4654f4b389547` | Synthesis of all `20` `R35-POS-*` gates, `11` honest `R35-GUARD-*` barriers, and `5` `v3.0.0` Tier-A Lean promotion candidates |
| [MANIFEST_R35.md](MANIFEST_R35.md) | *(self)* | *(computed externally at audit)* | Reproduction commands, 2× sequential timings, canonical digests, and sealed input custody |

---

## 2. Canonical Receipt Digests & 2× Fresh Sequential Timings

All canonical `results_sha256` digests are computed as `sha256(json.dumps(obj["results"], sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8"))`. Wall-clock timings are printed to `stdout` only and excluded from all JSON receipts so consecutive fresh invocations are byte-identical.

| Worker | Run 1 Wall Time | Run 2 Wall Time | Byte-Identical | `prospective_forecast_sha256` | Canonical `results_sha256` (`ensure_ascii=False`) |
|---|---:|---:|:---:|---|---|
| **`R35-W1`** | `19.198 s` | `19.125 s` | **YES** | `08ddb0b3efb8ffff8495d413c4e9f0b8d60146a75820e27967779de5c422a03d` | `5576668f54cb90c7eccd71bd6b415a41ae868c28085f46859f8a968699fa503e` |
| **`R35-W2`** | `32.810 s` | `31.140 s` | **YES** | `862d58e120f3a6ce27dbea87ca702cf4f966cad06a8d035123b32c5d90039f8b` | `0451f6ecf22fca0764badaefcb0cb1508004bd1fda483ed84b5f678e3c0a1d4e` |
| **`R35-W3`** | `11.872 s` | `11.755 s` | **YES** | `8620eb9fb369d98dbfe1dd6fad79f63b524328e272f2eaa677807a1788828a3a` | `15250bba3574b95bc51e1506039d35043f6d2d1b862b64b5bbeac1986f18330a` |

---

## 3. Read-Only Sealed Input Custody

All three producers fingerprint the newly sealed Stage I (`v2.9.0`) Lean leaves and archived Tier `(C)` receipts read-only:
- `24-M1` `RiemannHypothesis/Research/SmoothInverseFlickerWeilDCACBridge.lean`: `b26c2bd8d17df24718c9486f9ae9a04503ce39e87283501d09b16693f965ebca`
- `24-M2` `Goldbach/Research/PairedContinuation/ThreePairWitnessCoverAndReachableQuotientBridge.lean`: `a90ec48b8745991b0cb8e38e416a4036e3f12e03fa2fda5107ecce2aa06a7cc1`
- `24-M3` `RiemannHypothesis/Research/FactorialValuationReciprocalPrimeAndPairConstantBridge.lean`: `ba054b944b416f948d3c8a4627885d0e544c3dec83611b0f3b301e0eaf563c96`
- `24-M4` `Goldbach/Research/PairedContinuation/ExactSpeciesKFlexpAndCardanoBandUnificationBridge.lean`: `9ca7878bb5b0508d01d3a8dc47e9fde84794acff8ce4faf95733b9fd662fdc3f`
- `24-M5` `Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean`: `df560f22a53d72075b1b4567f9ab2daf2f08fb78e7319ce3e24c95aa3bd30ede`
- `24-M6` `RiemannHypothesis/Research/NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean`: `a70fb25d9b26683e10a4ce7a68779d3adb5563271b31cac1697f926045a015a4`
- Run 34 Re-Sealed Receipt (`receipt_r34_smooth_inverse_flicker_weil_positivity.json`): `fe5b9e6efd50766286ecb565d2e00b772be82ddd37e8f9c7296bf13f3bfa9be1` (canonical `results_sha256` `730b546584cc0d079216fbb4b8bf85e4752836a9be2d64ea7a3e98abb4ed6211`)
- Run 33 Receipt (`receipt_r33_legendre_triple_remainder_goal.json`, fingerprinted in `W3`): `1fee171847e46539cfbbedeaca75dca854cf0f56d5ae0f48264ecccb9c8dcd11` (canonical `results_sha256` `3bc552a680ee7adabea6f58aa7d6dc13079ebbf0bf87d6657acd08029f84b257`)

---

## 4. Exact Reproduction & Audit Commands

Run from `/home/nothideokuze/NewMagik/ExactFlickerTheorem` using two fresh sequential interpreters per producer:

```sh
PY=/home/nothideokuze/VirtualFiles/venv/bin/python3
LAB=research/Run35_v3Upgrade_RH_Goldbach_GroupHardening_Lab

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r35_w1_rh_typed_fpsk_schur_1s_cancellation.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r35_w1_rh_typed_fpsk_schur_1s_cancellation.py"

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r35_w2_goldbach_17ver_pn1_dihedral_quartic.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r35_w2_goldbach_17ver_pn1_dihedral_quartic.py"

env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r35_w3_legendre_cubic_summation_pullback.py"
env OPENBLAS_NUM_THREADS=1 "$PY" -B "$LAB/probe_r35_w3_legendre_cubic_summation_pullback.py"

"$PY" -B Tracking/Build_Audits/audit_nff_research_lab.py "$LAB/" --mode eft --json
```

All three producers pass `audit_nff_research_lab.py --mode eft --json` with **`passed: true, violation_count: 0`**, **`0` `.csv` files**, **`0` `__pycache__`**, and independent Python AST scans confirm **`0` `ast.Pow` (`**`), `0` `pow(...)`, `0` `complex`/`1j`/`mpc`, `0` `gcd`, and `0` `360360` fixed-depth cutoffs** across all `3` scripts.
