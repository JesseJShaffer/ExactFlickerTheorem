# Run 16 reproducibility manifest

| Deliverable | Contents |
| --- | --- |
| [Python probe](probe_r16_joint2d_nodeweil_phasec3.py) | Native carrier replay, two frozen joint RMHB fits, higher-dimensional signed Weil experiment, and finite phase classification. |
| [JSON receipt](receipt_r16_joint2d_nodeweil_phasec3.json) | Per-tile norms and modes, cutoff convergence, all quartet signs, threshold brackets, four-rail sums, finite cutoff transitions, independent Möbius cross-checks, classification counts and gates. |
| [Findings](findings_r16_joint2d_nodeweil_phasec3.md) | Run 15B comparison, physical coordinates, numeric counterexamples, and the scope of the analytic and Lean statements. |

## Reproduce

Start in the ExactFlickerTheorem root. The reference environment used Python 3.12.3, NumPy 2.5.4 and mpmath 1.3.0 with its gmpy backend. Seven process workers share a read-only carrier on Linux. Each of the following two probe commands starts a fresh interpreter. Compare the two printed results hashes.

```bash
source /home/nothideokuze/VirtualFiles/venv/bin/activate
OPENBLAS_NUM_THREADS=1 python3 -B research/Run16_Joint2D_NodeWeil_PhaseC3_Lab/probe_r16_joint2d_nodeweil_phasec3.py
OPENBLAS_NUM_THREADS=1 python3 -B research/Run16_Joint2D_NodeWeil_PhaseC3_Lab/probe_r16_joint2d_nodeweil_phasec3.py
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run16_Joint2D_NodeWeil_PhaseC3_Lab/ --mode eft --json
sha256sum research/Run16_Joint2D_NodeWeil_PhaseC3_Lab/probe_r16_joint2d_nodeweil_phasec3.py research/Run16_Joint2D_NodeWeil_PhaseC3_Lab/receipt_r16_joint2d_nodeweil_phasec3.json
```

| Fresh execution | Wall seconds including interpreter startup | Probe seconds |
| --- | --- | --- |
| First | 35.894 | 35.712 |
| Second | 34.851 | 34.674 |

The verification harness cached the first receipt bytes in memory and compared the second receipt byte for byte. It independently serialized `results` with sorted keys, compact separators and UTF-8 encoding. Both wall times were below 180 seconds. Timings appear in the manifest and console output only.

| SHA-256 input | Digest |
| --- | --- |
| Run 16 compact results | `d4f2cca00f0d5014c95b63d8e61974664fe0d20498d67aaf1a8efdca0cbfd86c` |
| Run 16 entire receipt | `410fed723f785624df6cba083dd23f7458c425ea28e051e7c7924a515961842d` |
| Run 16 probe source | `672f77c3fa77534a5d6287dd4793e733124590b1360b9ccdb13bca6e0d5be97b` |
| Run 15B compact results checked on entry | `7964c439b1bd9afa4cadc83d0840b8812b017c8c6f83c323512025cdfda5fe8e` |
| Run 15B helper source checked on entry | `6b964424b7bc43a08030809a2bcd25533a310854419623ae1bb4f265cfaf0e04` |

## Audit and scientific gates

The EFT directory auditor returned **PASS**, with one Python source, one JSON receipt, zero CSVs and zero violations. The lab contains exactly four requested files and no bytecode cache. The read-only Run 15B helper also passed its own EFT source audit.

The JSON field `all_checks_ok` is true for execution and receipt invariants. The `results.gates` entries report the separate experimental outcomes. Joint holdout transfer and the fixed fourth-order classifier fail their gates. The signed-Weil experiment, the adaptive finite classifier and the independent deep-strip replay checks pass. All measured gate results are Tier (C).
