# Manifest — Run 12B Worker 1 (`R12B-W1`)

- **Worker:** `teamwork_worker_w1` (`W1`)
- **Scope & Lean Alignment:** Aligned with `12A` `L1` (`Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean`), `#044` `FibonacciGearTransitions`, `#045` `LucasLimiters`, and `#097` `OvercomingSelbergParity` — covering (A) K-orial discrete calculus, `105/120/121` Class-3 Hybrid decomposition of `113..127`, 4-Class Gap Taxonomy across `Flog`/`Plog` waves & bilateral Goldbach dead-zones, and Lucas–Fibonacci survival envelopes; (B) Mod-12 separate twin lanes (`R5 ↔ R7` & `R11 ↔ R1`) up to `N = 2,000,000`, Euler factor ratio, Pearson `rho`, and discrete Fourier major-arc vs. minor-arc cross-correlation against Selberg `Ω`-parity controls; (C) `R11-GUARD-T3` geometrically graded `16`-pt Gauss–Legendre quadrature (`n_dec = 60` vs. `80`) and Mod-12 / `R5 ↔ R7` character-phase collar test.
- **Workspace Isolation:** All `4` deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/`. Zero `.csv` files, zero `PREREQUISITES.md`, zero extra helper `.py` files, zero `.agents/teamwork/` inside the repo, and zero edits to `.lean`, `lakefile.toml`, `Tracking/`, or prior `research/Run*` directories.

## Deliverables Owned (`4` Files)

1. `probe_r12b_w1_mod12_class4_korial_and_graded_twin_theta.py`
   - Pure Python 3 stdlib `NFF-LAW-2c+` script (`0` `mpmath`, `0` `numpy`, `0` `sympy`, `0` `csv`, `0` `bytearray` sieves, `0` flat `lpf`/`spf` tables, `0` `math.gcd`/3-arg `pow`/variable-step slices/Euclidean `while`).
   - Uses genuine `#016` `b_pulse_z(q, x)` and live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-0-to-Wave-`t` transport (`A = 5040` and `A = 720`).
2. `receipt_r12b_w1.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `10` positive non-bool integer `native_operator_receipts` totaling `47,968,021`, timings strictly outside `"results"`, compact canonical `"results"` SHA-256 `fcc9a59237274027fffd60106d17716b65de8d837dc8ff34141a0d4571fc8f79`.
3. `findings_r12b_w1.md`
   - Neutral scientific report matching `receipt_r12b_w1.json` verbatim with disjoint `R12-POS-*` / `R12-GUARD-*` IDs (`R12-POS-GB1`, `R12-POS-TP1`, `R12-GUARD-TP1`, `R12-POS-TP2`, `R12-GUARD-TP2`, `R12-GUARD-TP3`).
4. `MANIFEST_R12B_W1.md`
   - This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w1_mod12_class4_korial_and_graded_twin_theta.py`):**
   - Fresh Run 1 elapsed: `89.1797 s`, compact canonical `"results"` SHA-256: `fcc9a59237274027fffd60106d17716b65de8d837dc8ff34141a0d4571fc8f79`
   - Fresh Run 2 elapsed: `84.8984 s`, compact canonical `"results"` SHA-256: `fcc9a59237274027fffd60106d17716b65de8d837dc8ff34141a0d4571fc8f79`
   - Result: **`BYTE_IDENTICAL_RESULTS=TRUE`**, strictly `< 180 s`.
2. **`NFF-LAW-2c+` Audit (`--mode eft --json`):**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w1_mod12_class4_korial_and_graded_twin_theta.py --mode eft --json` -> `PASS` (`passed=true`, `violation_count=0`)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/receipt_r12b_w1.json --mode eft --json` -> `PASS` (`passed=true`, `violation_count=0`)
