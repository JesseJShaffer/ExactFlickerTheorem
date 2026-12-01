# MANIFEST — Run 10 Worker W3 (R3)

**Lab Directory:** `ExactFlickerTheorem/research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`  
**Role:** Worker W3 (`R3`) — Exact 12-PSK Thue–Morse Polynomial Moment Law, Decode-First $\chi_3$, Original $L(s, \chi)$ Transfer & `#150`/`#151` Whole-Tail Bounds  
**Compliance:** `NFF-LAW-2c` (`PASS`, `0` violations) · `NFF-LAW-2c+` (Astra Peer-Review Producer Rule: pure `b_pulse_z` + `#013` `(t_wave, r_slot, u_cof, rem)` prefix-to-tail transport, internal `assert` checks, byte-identical `"results"` across fresh runs, `< 180 s` runtime)

## Owned Deliverables

1. **`probe_r10_w3_12psk_thuemorse_transfer_and_tails.py`**
   - Pure Python stdlib (`fractions.Fraction`, `cmath`, `math`, `ast`, `json`, `hashlib`, `time`, `pathlib`).
   - Implements `#016`/`#020` `b_pulse_z`, `#013` `verify_wave_shear_013` across `A = 12, 24, 48, 96, 60, 420`, exact `Fraction` polynomial arithmetic & synthetic division at $x=1$, cancellation-free centered Taylor block evaluator `block_value_s_stable`, explicit whole-remaining-tail envelopes $C(s, d) B_0^{-(\operatorname{Re}(s)+d-1)}$, exact Euler-factor transfers, Thue–Morse 2-adic superblock evaluator, `#150`/`#151` `anchor60` `RationalPincer` checks, and built-in `self_audit_nff_law_2c`.
2. **`receipt_r10_w3.json`**
   - Deterministic JSON receipt (`"all_checks_ok": true`, `"audit_passed": true`, `"results_sha256": "0a2e703e7fac38a8d3eff685670d8789fe41918a641f57ca472ca81e1ca4f387"`).
   - Non-empty `"native_operator_receipts"` with strictly positive integer counts:
     - `division_difference_pulse_checks`: `18187`
     - `wave_shear_013_witness_checks`: `10616`
     - `prefix_to_tail_transport_checks`: `420`
     - `exact_fraction_poly_moment_checks`: `128`
     - `whole_tail_envelope_checks`: `408`
     - `dirichlet_euler_transfer_checks`: `57`
     - `anchor60_pincer_150_checks`: `14`
3. **`findings_r10_w3.md`**
   - Full scientific report covering exact polynomial orders, `h^2 = 1` decode-first bug, whole-tail bounds, $L(s, \chi)$ transfer identities, `#150`/`#151` `anchor60` contrast, and guardrail **`R10-GUARD-12PSK1`**.
4. **`MANIFEST_R10_W3.md`**
   - This inventory and verification manifest.

## Verification Commands & Outcomes

- **Two consecutive fresh runs (byte-identical `"results"` check):**
  - `OPENBLAS_NUM_THREADS=1 python3 -B research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w3_12psk_thuemorse_transfer_and_tails.py` -> `elapsed_seconds = 1.796 s`, `results_sha256 = 0a2e703e7fac38a8d3eff685670d8789fe41918a641f57ca472ca81e1ca4f387` (identical across `/usr/bin/python3` and `/home/nothideokuze/VirtualFiles/venv/bin/python3`).
- **`NFF-LAW-2c` AST & Receipt Audit:**
  - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w3_12psk_thuemorse_transfer_and_tails.py --mode exploratory` -> **`PASS`** (`violations=0`).
  - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/receipt_r10_w3.json --mode eft` -> **`PASS`** (`violations=0`).
- **Git Isolation:** Zero files touched outside `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`, `0` `.csv` files, `0` `lake`/`lean` invocations.
