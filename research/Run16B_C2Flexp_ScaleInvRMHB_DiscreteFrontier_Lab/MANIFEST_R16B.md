# Run 16B manifest

The lab contains four files. Tier C numerical evidence, finite sign certificates and the algebraic identities used in their interpretation are described in the findings.

| Artifact | SHA-256 |
| --- | --- |
| [probe_r16b_c2flexp_scaleinv_rmhb_discrete.py](probe_r16b_c2flexp_scaleinv_rmhb_discrete.py) | e7c434649346c06185e4c44f0b25520674d8c82fc1befaaaf50d3227b016fbda |
| [receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json](receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json) | 6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add |
| [findings_r16b_c2flexp_scaleinv_rmhb_discrete.md](findings_r16b_c2flexp_scaleinv_rmhb_discrete.md) | c86f23a858f8f7576f13ba78a7c5bae886b73ed28796c4454c7f33849580098b |
| MANIFEST_R16B.md | Inventory and reproduction record |

## Reproduction and audit

The two fresh, sequential executions completed in **35.677 s** and **35.426 s**. Their 3,048,571-byte JSON receipts compared equal byte for byte. The canonical results SHA-256 is `1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0`. The full file SHA-256 is `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add`. The EFT audit returned `passed: true` and `violation_count: 0`. The receipt stores scientific outcomes under `results.gates`. Wall time and byte comparison are recorded outside the deterministic payload.

~~~~bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'PY'
from pathlib import Path
import sys, subprocess, time, hashlib, json
probe=next(Path.cwd().glob("probe_*.py"))
receipt=next(Path.cwd().glob("receipt_*.json"),Path.cwd()/"receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json")
first=None
for run in (1,2):
    start=time.monotonic()
    subprocess.run([sys.executable,"-B",str(probe)],check=True,timeout=180)
    duration=time.monotonic()-start
    raw=receipt.read_bytes()
    data=json.loads(raw)
    can=json.dumps(data["results"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()
    assert hashlib.sha256(can).hexdigest()==data["results_sha256"] and data["all_checks_ok"] and duration<180
    assert first is None or raw==first
    first=raw
    print(f"run={run} elapsed={duration:.3f} bytes={len(raw)}", flush=True)
print("Full file bytes identical")
PY
cd ../..
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/ --mode eft --json
~~~~

## Read-only inputs

| Input | SHA-256 |
| --- | --- |
| [GCircuitDiodeAndRationalWeierstrassBridge.lean](../../Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean) | bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6 |
| [Complex2DLatticeThetaPositivityBridge.lean](../../RiemannHypothesis/Research/Complex2DLatticeThetaPositivityBridge.lean) | 41a1d36ee734cc77639eb3647a0f26c94191807f440cfb530d4b3bab1c2e1e5b |
| [DualCrescentFlickerBeltramiAndEulerBallBridge.lean](../../RiemannHypothesis/Research/DualCrescentFlickerBeltramiAndEulerBallBridge.lean) | 4473abd2fa235e2a45d99ea180e2591e7af155a08ee7cd1a61b488112f1784c7 |
| [2304.13446v1.pdf](../../_a_NOTES/2304.13446v1.pdf) | a09d1e6f680600cde66de33d1e5fd66da87f9eeaddd7ba611d4629f2758a8a23 |
| [3592105.pdf](../../_a_NOTES/3592105.pdf) | 736f12bb7182e56f95d90172e57b4301a7e828f2fdba89893ee94f266ceb3343 |
| [probe_r14b_w2_erh_c2_2dtheta_jensen_and_c3_dual_crescent.py](../../research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w2_erh_c2_2dtheta_jensen_and_c3_dual_crescent.py) | c258117cb1bbcbfd2602f4b1db650f57c8287e3236fe6d6b54d39a1d5efae8f5 |
| [probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py](../../research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py) | 8ab036cd8b2f2d889ea7117e32e1112d2ee2fefb67b97a00f5535c0205591b4e |
| [receipt_r14b_w2.json](../../research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w2.json) | 0188c4e3cffc23e80b5ffbf385750334dd4c78db23b4902268e90084a65c44bd |
| [receipt_r14b_w3.json](../../research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w3.json) | 07fbe7843fadd5739ef7bc27421c591af525409204e91e2c6a73bd229d3e38c0 |
| [probe_r15b_weighted_cdf_c1_c3_closure.py](../../research/Run15B_ExactClosure_WeightedCDF_DeepStrip_Lab/probe_r15b_weighted_cdf_c1_c3_closure.py) | 6b964424b7bc43a08030809a2bcd25533a310854419623ae1bb4f265cfaf0e04 |
| [receipt_r16_joint2d_nodeweil_phasec3.json](../../research/Run16_Joint2D_NodeWeil_PhaseC3_Lab/receipt_r16_joint2d_nodeweil_phasec3.json) | 410fed723f785624df6cba083dd23f7458c425ea28e051e7c7924a515961842d |

The probe verifies its inputs by SHA-256 at entry and exit. The audit scans the isolated Python source and its receipt. The finite certificate relies on the mathematical error bounds stated in the findings and replayed by the probe. No Lean build was run.
