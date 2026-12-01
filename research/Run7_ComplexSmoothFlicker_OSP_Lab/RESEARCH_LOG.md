# Run 7 Deep Research Log — `ComplexSmoothFlicker` & Zero-Textbook-Sieve `OSP` Lab (`R7-A` & `R7-B`)

> **Strict Isolation & Anti-Regression Receipt (`NFF-LAW-1`–`NFF-LAW-6` + `NFF-LAW-2b`):** Both research tracks executed strictly inside `research/Run7_ComplexSmoothFlicker_OSP_Lab/` with **zero `.lean` edits**, **zero `lake`/`lean` invocations**, **zero forbidden AST or regex hits** (`total_forbidden_hits = 0` across all manifests, scripts, findings, and receipts), and strictly **`> 0` `native_operator_receipts`** across every exercised EFT operator.

---

## 1. Track Execution & `native_operator_receipts` Summary

| Track | Script & Manifest | Receipt & Elapsed | Verified `native_operator_receipts` (`> 0`) |
|---|---|---|---|
| **`R7-A`** (`ComplexSmoothFlicker` & `PseudoComplexSmoothFlicker`: 2D De/Rehydrator, All-`k` Timing, `H_{π,e}` Bandpass, Matched 2D Hecke-Theta `α > 1`, Mellin `G4-A`) | [track_r7a_complex_smooth_flicker_probes.py](track_r7a_complex_smooth_flicker_probes.py), [MANIFEST_R7A.md](MANIFEST_R7A.md), [track_r7a_findings.md](track_r7a_findings.md) | [track_r7a_receipt.json](track_r7a_receipt.json) — **`all_checks_ok: true`**, `audit_passed: true`, **`29.424 s`** (`R7-A1: 1.468 s`, `R7-A2: 26.918 s`, `R7-A3: 0.175 s`) | `dehydrate_rehydrate_2d_checks: 34,756`, `absorber_pair_bijection_2d_checks: 34,756`, `all_k_absorber_timing_checks: 109,191`, `quarter_turn_rotor_checks: 39,274`, `sixth_turn_rotor_checks: 30,238`, `hecke_unit_zero_phase_drift_checks: 60`, `square_dilated_conv_and_modelB_2d_checks: 24`, `poisson_bandpass_2d_checks: 48`, `col_lattice_bandpass_checks: 6`, `mellin_hann_and_gauss_quadrature_checks: 123` |
| **`R7-B`** (Zero-Textbook-Sieve `#020` `FTDMPrimeSource` + `#097` `OSP` `M1–M4` + `#146` `i^Ω` + `#125` `parsevalE2Q` + `G2.69`/`G2.70` on `T_{z4}` & `#128` Shells) | [track_r7b_osp_primesource_probes.py](track_r7b_osp_primesource_probes.py), [MANIFEST_R7B.md](MANIFEST_R7B.md), [track_r7b_findings.md](track_r7b_findings.md) | [track_r7b_receipt.json](track_r7b_receipt.json) — **`all_checks_ok: true`**, `audit_passed: true`, **`0.847 s`** (`R7-B1: 0.358 s`, `R7-B2: 0.489 s`) | `tdm_endpoint_pulse_calls: 50,891`, `osp_m1_m4_cert_checks: 97`, `quarter_turn_rotor_checks: 161,366`, `parseval_e2q_checks: 66`, `mirror_borrow_checks: 1,122`, `wave_shear_coord_checks: 6,384` |

---

## 2. Verbatim Quantitative Highlights

### Track `R7-A` (`ComplexSmoothFlicker` & `PseudoComplexSmoothFlicker` Lab)
- **`R7-A1` (`N ≤ 25,000`, `19,637` `ℤ[i]` `Q₁` + `15,119` `ℤ[ω]` `S₆`):**
  - `100%` lossless 2D `dehydrateNat` / `rehydrateValue` and `(u, R, S, C) ↔ (u', A_sq, T)` Euclidean recovery across all `34,756` addresses, `109,191` all-`k` (`k ∈ {1..4}`) absorber & `ColumnLatticeClock` period/advance checks, `69,512` 1-bit chiral carries (`{1, -i}` & `{1, -ω}`), and `60 / 60` Hecke phase-invariance checks (`ψ_k(u) = 1` across `k = 1..6`).
  - Smooth Square-Dilated Convolution & `PseudoComplexSmoothFlicker` Model-B `r = -1` cancellation (`X = 2,000.0`, `k_twist ∈ {0, 1, 2}` on `9,782` `ℤ[i]` & `7,525` `ℤ[ω]` EvenΩ terms): `err_partition ≤ 4.44e-16`, `err_square_dilated_conv ≤ 7.11e-15`, `err_modelB_neg1_add ≤ 2.22e-16` (`4.44e-16` max).
  - 2D `H_{π,e}` Poisson bandpass (`DC = 0`, `\overline{π} ∣ k*` harmonic annihilation): `48 / 48` exact (`rel_err ≤ 1.77e-15` in `ℤ[i]` `4k`, `≤ 3.25e-15` in `ℤ[ω]` `6k`) plus `6 / 6` 1D `ColumnLatticeClock` bandpass checks (`err ≤ 1e-13`).
- **`R7-A2` (`N ≤ 50,000,000`, `1,500,452` `ℤ[i]` & `1,500,480` `ℤ[ω]` Split Primes, `K ∈ {100, 200}`):**
  - Replacing `R6-A1`'s sharp Fejér tent with scale-matched 2D `ComplexSmoothFlicker` Hecke-theta smoothing (`e^{-π|z|²/X_α} z^{4k}` & `z^{6k}`, `H_{π,1}` family bandpass `rel_err ≤ 1.25e-16`) drops `R6-GUARD-KS2`'s empirical Poisson onset (`split_p1 > 1e-3`):
    - `ℤ[i]` `K=100`: `1.3094 → 1.0840` (`K=200`: `1.2418 → 1.0131`)
    - `ℤ[ω]` `K=100`: `1.2368 → 0.9940` (`K=200`: `1.2198 → 1.0115`)
  - At `K=200, α=1.90`, matched 2D theta lifts `split_p1` from `0.19721 → 0.88975` (`ℤ[i]`) and `0.21317 → 0.86965` (`ℤ[ω]`), while near-resonant `[0, π/K]` / `(π/K, 3π/K]` `FPSK` interference (`+1554.758` vs `-1602.312` in `ℤ[i]`; `+3677.292` vs `-3784.128` in `ℤ[ω]`) holds `Var(S_split)` strictly below `USp` variance (`1.28144 < 2.47195` in `ℤ[i]`; `0.74154 < 2.49251` in `ℤ[ω]`).
- **`R7-A3` (`123` Composite Gauss–Legendre Mellin Quadrature Checks):**
  - Genuine `C¹` Hann (`O((1+|γ|)^{-3})`) & `C^∞` Gaussian-Mellin integration over `GRH61a`'s `1/42` collar (`unconditional_dh_distinct_tight_core`, `δ_42(0) = 0.00035142` at `(12, 1e-4)`) eliminates Perron `log(Y)` divergence yet yields collar-only `k_req = 2,092.20` (self-consistent Siegel residual) / `3,512.13` (`vs ε/100`), vs `R6-GUARD-T4`'s `1,162.9` (**`R7-GUARD-T5`**).
  - Coupling `C^∞` Gaussian-Mellin smoothing with a `GRH60b` `Q^{A(1-σ)}` zero-density collar (Huxley `A = 2.4`) collapses `k_req` by **`7.2×–13.0×`** to **`160.39`** (self-consistent) / **`246.14`** (`vs ε/100`) at `(12, 1e-4)` and **`98.23`** at `(24, 1e-4)`.

### Track `R7-B` (Zero-Textbook-Sieve EFT-Native `OSP` + `#020` Prime-Source Lab)
- **`R7-B1` (`T_{z4}` on `[S²+1, S²+2S]`, `S ∈ {50, 100, 250, 500, 1000, 2500, 5000}`):**
  - `#146` `i^Ω` classification: `Ω = 4` (`+1`) count is identically `0` at every scale; `Im(i^Ω) = 1 ↔ Nat.Prime n` holds for `100%` of `T_{z4}` (`π_shell = 11, 23, 45, 71, 152, 328, 613`).
  - `#097` `M1` & `M2`: Every `gpf > S` has multiplicity `≤ 1` (`2g > 2S`), accounting for `88.45%` (`605/684`) of composites at `S = 5000` with `0` contribution to `E_pairs`; disjoint LPF/GPF sums equal `|T_{z4}| - π_shell` with zero slack; `G2.53` gives `κ_+(pairs) = 1.00000` everywhere and `G2.63` gives `mixed_triprimes ≤ |Q_lo|` (`0..4` vs `3..89`).
  - `#125` `parsevalE2Q` & `G2.69` `OSP-06`: Splitting `Q_lo ⊔ Q_hi` at `mixedTriprimeCap(S, 1)` gives `C_asym_parseval_split / (A_supply + C_credit) ∈ [0.76457, 0.93094] < 1` (margin **`+14.063..+300.331`**) across ALL `7` scales `S = 50..5000` with zero textbook sieve functions; `#097` `M4` consecutive-shell pair turnover is **`100.000%`** (`S = 100..2500`) and **`99.563%`** (`S = 5000`, `0` persistence for `pq > 4S + 4`).
- **`R7-B2` (Bilateral `#097` `OSP-06` on `2·13# = 60,060 + {0..10}` & `(6!)² = 518,400 + {0..10}`):**
  - Exact `OSP-06` conservation (`N_winners ≥ 387` at `60k`, `≥ 2330` at `518.4k`), `M2` LPF/GPF partition, `#147` **`8/8` Mod-30 square immunity** on all `E04`/`E10` targets, `R5-GUARD-GB1` `100%` `+2` blocking (`387/387`, `400/400`, `2330/2330`, `2640/2640`), `0` external LPF `≥ 5` persistence under `+6` same-rail transfers, and `1,122/1,122` `goldbachMirrorBorrow` checks.
  - At `E = 60,060 = 2·13#`, primes `q ≤ 13` are absorbed so `∑_{Q_nr} 1/(q-1) = 0.65220 < 1` and `S1_nonres_parseval_ub / A_supply = 0.70023 < 1`; non-primorial shifts leave `∑ 1/(q-1) ∈ [1.174, 1.924]` and small single `#128` reflected shells `T_E` (`8..59` elements) give `C_asym_TE_parseval / (A+C) ∈ [1.10271, 2.32059]`.

---

## 3. Honest `R7-GUARD-*` Registry & Run-8 Lean-Ready Specs (`< 650`L Target, `LAW-4` / `LAW-5`)

1. **`R7-GUARD-T5` (SmoothFlicker Mellin `γ`-Sum Collar Cost vs. Zero-Density `A` Input):** Bandlimited `C¹` Hann & `C^∞` Gaussian-Mellin weights remove Perron `log(Y)` divergence cleanly, yet `GRH61a`'s boundary strip `δ_42(γ)` over `~log(Q)/π` zeros still requires `k_req = 2,092.20` (`3,512.13` vs `ε/100`) at `(12, 1e-4)` until coupled with a `GRH60b` `Q^{A(1-σ)}` zero-density collar (collapsing `k_req` to `160.39` / `98.23`).
2. **`R7-GUARD-L2` (`parsevalE2Q(T_{z4})` Growth Scaling vs. `M4` Turnover & `L⁴`):** Non-circular `#125.10a` split-band Parseval dispersion clears `S = 50..5000` (`ratio = 0.765..0.931 < 1`), yet climbs with `√(|Q|·E₂) = O(S/log S)`, requiring an *a priori* `parsevalE2Q` upper bound + non-circular `|T_{z4}|` lower bound or dyadic `L⁴` / `M4` turnover coupling for all-`S` closure.
3. **`R7-GUARD-GB1` (Reflected Single-Shell Sample Size & Non-Primorial Small Primes):** Non-primorial shifts reinstate `q ∈ [3, 13]` (`∑_{Q_nr} 1/(q-1) > 1`) and single reflected `#128` shells `T_E` (`8..59` elements) are too narrow for `√(|Q_band|·E₂)` alone, requiring `2·13#` / `N!` / `4 W_N` multi-shell anchored bisection + `M2` / bilinear dispersion.

### Run-8 Lean-Ready Candidate Module Specs
1. **`RiemannHypothesis/Research/SmoothMellinHuxleyCollarG4ABridge.lean`** *(Analytic `R7-A3` + `R7-GUARD-T5`)*: Formalizes `C^∞` Gaussian-Mellin kernel damping + `GRH61a` `1/42` + `GRH60b` `Q^{A(1-σ)}` collar interface collapsing `k_req(Q, ε)` into `TwinGate4HeathBrownInterface`.
2. **`RiemannHypothesis/Research/Matched2DThetaWaxmanBeyondOneBridge.lean`** *(Analytic `R7-A2`)*: Formalizes scale-matched `e^{-π|z|²/X_α}` 2D Hecke-theta family test against `H_{π,1}` bandpass and `Var(S_split) = Diag + OffDiag` band decomposition (`[0, π/K]`, `(π/K, 3π/K]`).
3. **`Goldbach/Research/PairedContinuation/NativeOSPFtdmParsevalTz4Bridge.lean`** *(`LAW-4` Pure Discrete, `0 Classical`, `R7-B1`)*: Formalizes `100%` `#146` `i^Ω` classification of `T_{z4}`, `#097` `M1` multiplicity `≤ 1` for `gpf > S`, `#125.10a` `Q_lo ⊔ Q_hi` Parseval split envelope + `#097` `M4` consecutive-shell pair turnover (`pq > 4S + 4`), and honest **`R7-GUARD-L2`**.
4. **`Goldbach/Research/PairedContinuation/BilateralPrimorialOSPGoldbachBridge.lean`** *(`LAW-4` Pure Discrete, `0 Classical`, `R7-B2`)*: Formalizes `2·13#` non-resonant `∑ 1/(q-1) < 1` Parseval clearance + `N_winners` floor alongside `#147` `8/8` Mod-30 immunity, `R5-GUARD-GB1`, and honest **`R7-GUARD-GB1`**.
