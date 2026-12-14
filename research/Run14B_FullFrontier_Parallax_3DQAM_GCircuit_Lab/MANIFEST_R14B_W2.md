# Run 14B Worker W2 Manifest (`MANIFEST_R14B_W2.md`)

- **Run / Worker:** Run 14B (`Phase B` — Full Frontier Empirical Bisection Lab) — Worker `W2` (`R14B-W2`)
- **Aligned Lean 4.36 Contracts (read-only):**
  - `RiemannHypothesis/Research/PhysicalThetaJensenEquivalenceBridge.lean`
  - `RiemannHypothesis/Research/JensenWedgeExactMuCutoffAndGuard43Bridge.lean`
  - `RiemannHypothesis/Research/DualCrescentFlickerBeltramiAndEulerBallBridge.lean` (`14A-M1`)
- **Workspace Isolation:** All deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`. Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, canonical `#001`–`#152`, or any other directory; zero `.csv` files; zero `__pycache__`; zero `git commit`/`git push`; strict `audit_nff_research_lab.py --mode eft` compliance (`0` violations).

## Deliverables Produced (Strictly `4` Files)

1. `probe_r14b_w2_erh_c2_2dtheta_jensen_and_c3_dual_crescent.py`
   - Pure-EFT `#016`/`#020` division-difference pulses (`b_pulse_z`, `tdm_endpoint_pulse`), exact Gaussian/Eisenstein lattice norm counts (`r_2(n)`, `r_3(n)` for `1 ≤ n ≤ 90`), and live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-0-to-Wave-`t` transport on `A = 720 = 6!` (`192` Wave-0 coprime slots, Square Cutoff `q ≤ 223`, `5,133` primes up to `P_cut_max = 50,000`).
   - **Section A (`C2`):** `72`-dps composite Gauss–Legendre construction and Mellin–cosh verification (`< 1.5e-72` across `w ∈ {0, 1/4, 1/2, 1, 2i}`) of 2D complex lattice theta kernels `zeta_{Q(i)}` and `zeta_{Q(omega)}` (`t = e^u`) alongside 1D reference families (`xi`, `chi4`, `chi12`, `t = e^{2u}`); exact moments `γ_0..γ_100` & `μ_n`-compressed Kim–Lee cutoffs `n_*(d)`; `62`-dps downward Rolle induction `n = n_*(d) → 0` for `d ∈ {5, 8, 12, 16, 24, 32}` (`389` polynomial slices, `7,567` roots polished to `< 1e-48`) with exact normalized Rolle margins, raw `LDL^T` Bezoutiant pivots, and Hermite-centered Bezoutiant `mp.eigsy` minimum eigenvalues.
   - **Section B (`C3`):** Exact `Fraction` verification of `14A-M1` (`flickerCompress`, `flickerParallax`, Newtonian `1/k` critical-line circles & open-strip disk containment); `50`-dps `mpmath` Dirichlet `L(s, χ)` sweep over `χ ∈ {χ_{-4}, χ_{-3}, χ_{+12}}`, `σ ∈ {0.99, 0.98, 0.95, 0.90}`, `11` base heights (`0.5..2000`) + `3` deterministic `Re`-resonance heights (`168` canonical points) plus a `24`-point deep-strip & `Im`-resonance stress bisection (`σ ∈ {0.90, 0.75, 0.60, 0.55}`); exact `50`-dps Möbius separation of `k = 1` linear prime tail `S_1(B)` vs. `k ≥ 2` Newtonian tail `S_{≥2}(B)`; and `flickerCompress` `si-log` vs. `si-Plog` parallax diagnostics.
2. `receipt_r14b_w2.json`
   - Top-level `"all_checks_ok": true`, `"native_operator_receipts"` (`10` keys, all positive `int > 0`, sum `252,078`), `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`, deterministic compact canonical `"results"` SHA-256 `7d07d4f2701c44d4f057f95a37314e501df133e7a3e406d02d5f8fa87c2fa36a`.
3. `findings_r14b_w2.md`
   - Complete neutral scientific analysis matching `receipt_r14b_w2.json` verbatim, registering disjoint findings `R14-POS-C2a/b`, `R14-GUARD-C2a/b`, `R14-POS-C3a/b`, and `R14-GUARD-C3a/b`.
4. `MANIFEST_R14B_W2.md`
   - This manifest.

## Verification Log

- **Fresh Run 1 (`OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B .../probe_r14b_w2_erh_c2_2dtheta_jensen_and_c3_dual_crescent.py`):** Exit `0`, `elapsed=91.36s` (`setup=0.0531s`, `secA=71.2615s`, `secB=20.0473s`), `results_sha256=7d07d4f2701c44d4f057f95a37314e501df133e7a3e406d02d5f8fa87c2fa36a`, `total_native_ops=252078`.
- **Fresh Run 2 (consecutive fresh process):** Exit `0`, `elapsed=91.99s` (`91.9875s` in receipt: `setup=0.0501s`, `secA=71.3641s`, `secB=20.5732s`), `results_sha256=7d07d4f2701c44d4f057f95a37314e501df133e7a3e406d02d5f8fa87c2fa36a` (**`2×` byte-identical `"results"`**, both `< 180 s`), `total_native_ops=252078`.
- **Official Script Audit (`audit_nff_research_lab.py probe_r14b_w2_erh_c2_2dtheta_jensen_and_c3_dual_crescent.py --mode eft --json`):** `PASS` (`"passed": true`, `violation_count=0`, `csv=0`).
- **Official Receipt Audit (`audit_nff_research_lab.py receipt_r14b_w2.json --mode eft --json`):** `PASS` (`"passed": true`, `violation_count=0`, `all_checks_ok=true`).
