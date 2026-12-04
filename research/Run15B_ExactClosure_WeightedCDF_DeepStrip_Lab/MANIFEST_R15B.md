# Run 15B reproducibility manifest

This directory holds the Tier (C) lab requested alongside the active Run 15 v2.1 build. Run 16 is the planning destination for the counterexamples.

| File | Role |
| --- | --- |
| [Python probe](probe_r15b_weighted_cdf_c1_c3_closure.py) | Generates the carrier, the weighted Stieltjes basis, the signed explicit formula matrices and the deep-strip transitions. |
| [JSON receipt](receipt_r15b_weighted_cdf_c1_c3.json) | All native counters, the five-dimension benchmark, ordinates, signed perturbations, every finite cutoff transition and the terminal Möbius remainder estimates. |
| [Findings](findings_r15b_weighted_cdf_c1_c3.md) | Promotion decision, mathematical conventions, counterexamples and scope. |

## Reproduction

Run from the ExactFlickerTheorem root. The probe reads the archived Run 14B W1 JSON for the independent Plog comparison. The Gaussian test functions, character seed ordinals and explicit-formula quadrature follow the Run 14B W1 source. The new weighted experiment has its own prime generator and uses six local workers for independent special-function evaluations. The two full replications run sequentially.

```bash
source /home/nothideokuze/VirtualFiles/venv/bin/activate
OPENBLAS_NUM_THREADS=1 python3 -B research/Run15B_ExactClosure_WeightedCDF_DeepStrip_Lab/probe_r15b_weighted_cdf_c1_c3_closure.py
OPENBLAS_NUM_THREADS=1 python3 -B research/Run15B_ExactClosure_WeightedCDF_DeepStrip_Lab/probe_r15b_weighted_cdf_c1_c3_closure.py
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run15B_ExactClosure_WeightedCDF_DeepStrip_Lab/ --mode eft --json
```

| Fresh interpreter | External wall seconds | Probe seconds |
| --- | --- | --- |
| First | 74.350 | 74.204 |
| Second | 74.791 | 74.641 |

The verifier compared the complete receipt byte strings in memory across runs and recomputed the compact sorted-key JSON hash of the results independently. The deterministic file omits wall timings.

| SHA-256 input | Digest |
| --- | --- |
| Compact results | `7964c439b1bd9afa4cadc83d0840b8812b017c8c6f83c323512025cdfda5fe8e` |
| Entire JSON file | `35eb6bb4461ce98814027c944d8c0a46d9528c9ccc58cfbb58ea61dfd694738f` |
| Probe source | `6b964424b7bc43a08030809a2bcd25533a310854419623ae1bb4f265cfaf0e04` |

## Independent checks

The probe checks all C3 transition addresses against a separate complex product, as well as the Run 14B Plog spills against the archived receipt. A further check reevaluated the infinite higher-power contribution directly at B = 3 for χ₋₃, σ = 0.55, t = 10. It used 65-digit arithmetic and Möbius orders through 150 at the lower endpoint, independently of the terminal-cut reconstruction. The difference from the saved 50-digit center was 2.54358192434e−51, with omitted direct-series modulus bounded by 1.06744774543e−60.

The receipt's `all_checks_ok` records the execution invariants. Its `results.gates` field records each scientific acceptance test, including failures.

The EFT directory audit passed with one Python file and one JSON receipt audited, zero violations, zero CSVs, and no bytecode cache directory in the lab.
