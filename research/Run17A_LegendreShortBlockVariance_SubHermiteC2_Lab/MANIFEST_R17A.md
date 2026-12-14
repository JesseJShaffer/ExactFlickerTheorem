# Run 17A manifest

Tier C lab with two sections. All writes are local to this directory.

| Artifact | SHA-256 |
| --- | --- |
| [probe_r17a_legendre_shortblock_variance_subhermite_c2.py](probe_r17a_legendre_shortblock_variance_subhermite_c2.py) | f5039bf1b2a54756df58a3181cd832a8923c47581eeb2bb79c3f443dc68eb5dc |
| [receipt_r17a_legendre_shortblock_variance_subhermite_c2.json](receipt_r17a_legendre_shortblock_variance_subhermite_c2.json) | 43584128f2358a25372f51ae9426e927aa5d81c983e67f9534b7d6697b0af560 |
| [findings_r17a_legendre_shortblock_variance_subhermite_c2.md](findings_r17a_legendre_shortblock_variance_subhermite_c2.md) | 52e93fdf2323e8f6a4a96d1706da0c79138091c18b10a537807073658ed0a8d8 |
| MANIFEST_R17A.md | This inventory and reproduction record |

## Reproduction

Two fresh executions completed in **15.046 s** and **15.344 s**. The 5,143,531-byte receipts compared equal byte for byte. Canonical results SHA-256 was `229de129c24eb643eae0b551efa4ea22fcb9c32cfb553201851579ffe4dbaf9e`. Full-file SHA-256 was `43584128f2358a25372f51ae9426e927aa5d81c983e67f9534b7d6697b0af560`. The EFT audit returned `passed: true` with `violation_count: 0`. The execution status lives in `all_checks_ok`; hypothesis outcomes live in `results.gates`.

~~~~bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run17A_LegendreShortBlockVariance_SubHermiteC2_Lab
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'PY'
from pathlib import Path
import hashlib,json,subprocess,sys,time
probe=next(Path.cwd().glob('probe_*.py'))
first=None
for i in (1,2):
    start=time.monotonic()
    subprocess.run([sys.executable,'-B',str(probe)],check=True,timeout=180)
    elapsed=time.monotonic()-start
    data=next(Path.cwd().glob('receipt_*.json')).read_bytes()
    rec=json.loads(data)
    canon=json.dumps(rec['results'],sort_keys=True,separators=(',',':'),allow_nan=False).encode()
    assert hashlib.sha256(canon).hexdigest()==rec['results_sha256'] and rec['all_checks_ok'] and elapsed<180
    assert first is None or first==data
    first=data
    print(f'run={i} elapsed={elapsed:.3f} bytes={len(data)}',flush=True)
PY
cd ../..
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run17A_LegendreShortBlockVariance_SubHermiteC2_Lab/ --mode eft --json
~~~~

## Read-only experimental inputs

| Prior artifact | SHA-256 |
| --- | --- |
| [probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py](../Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py) | 8ab036cd8b2f2d889ea7117e32e1112d2ee2fefb67b97a00f5535c0205591b4e |
| [receipt_r14b_w2.json](../Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w2.json) | 0188c4e3cffc23e80b5ffbf385750334dd4c78db23b4902268e90084a65c44bd |
| [receipt_r14b_w3.json](../Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w3.json) | 07fbe7843fadd5739ef7bc27421c591af525409204e91e2c6a73bd229d3e38c0 |
| [probe_r16b_c2flexp_scaleinv_rmhb_discrete.py](../Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/probe_r16b_c2flexp_scaleinv_rmhb_discrete.py) | e7c434649346c06185e4c44f0b25520674d8c82fc1befaaaf50d3227b016fbda |
| [receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json](../Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json) | 6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add |

The source revalidates all three upstream canonical results digests; both upstream probes are imported without writing bytecode. The two full receipt files and the canonical results were compared in fresh processes. Runtime environment was Python 3.12.3, NumPy 2.5.4 and mpmath 1.3.0. The compiled Lean kernel was used as a source reference. This lab made no Lean edits or builds.
