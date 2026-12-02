# Manifest — Run 14B Worker 4 (`R14B-W4`)

- **Worker:** `R14B-W4` (`Run 14B Phase B` — Full Frontier Empirical Bisection Lab)
- **Scope & Lean Alignment:** Aligned with `12A L1` (`ZeroOracleShadowWeaveAndKorialCalculusBridge.lean`), `13 S5-M1` (`ComplexOMCAndRational3DInversionBridge.lean`, `EisensteinComplexOMCPvenGuardAndConeBridge.lean`), `14A-M2` (`ERHThreeChannelDecoupledAlignmentBridge.lean`), and `Batch22ThreeStagePhaseVarianceAndExtensionGuard.lean` — covering:
  - **Section A (`Wall 2A`):** 3-Zone Outward Causal Wave-Expansion Split & `2q → q²` first-semiprime-to-square buffer across all `237` primes `5 ≤ q ≤ 1,500` (`27,966` prime pairs) on strictly separated Mod-12 twin lanes `R5 ↔ R7` and `R11 ↔ R1` at `X ∈ {100_000, 300_000, 600_000, 1_000_000}`.
  - **Section B (`Wall 2B`):** Verbatim `TP-GUARD-03` / `R11-GUARD-T2` replication (`q = 13`, `[32_000, 36_000) → [32_000, 36_400)`, `+209 → -220`) and pure discrete monotone `Plog`-aligned certificates `S_mono(x; L)` & `M_mono(x; L)` across `305` sliding `Plog`-aligned windows (`W_3# = 30`, `W_4# = 210`, `W_5# = 2310`), `915` fixed-`L` extensions, and `22,275` single/multi-twin perturbations (`0` reversals).
  - **Section C (`Wall 2C`):** Large-scale `N ∈ {50_000, 200_000, 500_000, 1_000_000}` 2D Complex OMC `ℤ[i] × ℤ[ω]` × QAM-`FPSK`, `14A-M2` `qamOmegaSignal` / `NativeOmegaV4` / `Model-B`, midpoint 2D OMC 6-cardinality conservation (`8/8` twin midpoints), and exact `Fraction` Wang–Yan–Dai `RMHB` aliasing matrix `‖E_A‖_max` (`1.0 → 0.0`) vs. `R12-GUARD-TP1`.
- **Workspace Isolation:** All `4` deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`. Zero `.csv` files, zero `PREREQUISITES.md`, zero extra helper `.py` files, zero `__pycache__`, and zero edits to `.lean`, `lakefile.toml`, `Tracking/`, or any other directory.

## Deliverables Owned (`4` Exact Files)

1. `probe_r14b_w4_twin_wall2a_causal_wall2b_monotone_wall2c_omc_omega.py`
   - 100% pure Python 3 stdlib (`0` `mpmath`, `0` `numpy`, `0` `sympy`, `0` `csv`, `0` `bytearray` sieves, `0` flat `lpf`/`spf` tables, `0` `math.gcd`, `0` 3-arg `pow`, `0` variable-step slices, `0` inline Euclidean `while` loops).
   - Uses genuine `#016` `b_pulse_z`, `#020` `tdm_endpoint_pulse`, Gaussian `x² + y²` & Eisenstein `u² - uv + v²` norm pulses, live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-0-to-Wave-`t` transport (`A = 2520` & `A = 720`), and quotient-subtraction `bezout_pos`.
2. `receipt_r14b_w4.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `10` positive non-bool integer `native_operator_receipts` totaling `775,291`, `elapsed_seconds` & `timings_seconds` strictly outside `"results"`, canonical `"results_sha256": "714108be34e1b13d6ad90c4b13ab9d8d963bdc8f7a405b0cef8d74b534115690"`.
3. `findings_r14b_w4.md`
   - Neutral scientific report matching `receipt_r14b_w4.json` verbatim with disjoint tags `R14-POS-TP1..TP3` and `R14-GUARD-TP1..TP3`.
4. `MANIFEST_R14B_W4.md`
   - This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive `2×` Fresh Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w4_twin_wall2a_causal_wall2b_monotone_wall2c_omc_omega.py`):**
   - Fresh Run 1 elapsed: `3.763 s` (`carrier=0.15 s`, `A=2.76 s`, `B=0.06 s`, `C=0.77 s`), `results_sha256 = 714108be34e1b13d6ad90c4b13ab9d8d963bdc8f7a405b0cef8d74b534115690`
   - Fresh Run 2 elapsed: `3.485 s` (`carrier=0.12 s`, `A=2.53 s`, `B=0.06 s`, `C=0.75 s`), `results_sha256 = 714108be34e1b13d6ad90c4b13ab9d8d963bdc8f7a405b0cef8d74b534115690`
   - Result: **`BYTE_IDENTICAL_RESULTS = TRUE`**, strictly `< 180 s`.
2. **`NFF-LAW-2c+` External Audit (`--mode eft --json`):**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w4_twin_wall2a_causal_wall2b_monotone_wall2c_omc_omega.py --mode eft --json` → **`PASS`** (`passed: true`, `violation_count: 0`)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w4.json --mode eft --json` → **`PASS`** (`passed: true`, `violation_count: 0`)
