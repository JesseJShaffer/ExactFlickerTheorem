# Research Track `R7-A` Findings — `ComplexSmoothFlicker` & `PseudoComplexSmoothFlicker` Lab

> **Strict Isolation & Hygiene (`NFF-LAW-1`–`NFF-LAW-2b`):** Executed solely inside `ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/`. Zero `.lean` modifications anywhere in the repository, zero `lake`/`lean` invocations, zero forbidden shortcut tokens (`0` AST hits and `0` regex hits across all `R7-A` files).
>
> **Repro Command:**
> ```bash
> /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/track_r7a_complex_smooth_flicker_probes.py
> ```
> **Audit Receipt:** [track_r7a_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/track_r7a_receipt.json) (`all_checks_ok: true`, `audit_passed: true`, elapsed **`29.424 s`**).
> **Manifest:** [MANIFEST_R7A.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/MANIFEST_R7A.md)

---

## Executive Summary of Verbatim Timings & `native_operator_receipts`

| Probe / Operator | Verified Count / Scope | Elapsed (s) | Key Verbatim Receipt Result |
|---|---|---:|---|
| Precompute `25k` | Pure-pulse `ℤ[i]` (`19,637`) & `ℤ[ω]` (`15,119`) | `0.782` | `100%` `b_pulse_gauss` / `b_pulse_eisen` Square-Cutoff |
| **`R7-A1`** | 2D Dehydrate/Rehydrate, `(u,R,S,C) ↔ (u',A_sq,T)`, All-`k` Timing, Square-Dilated Conv + Model-B `r=-1`, `H_{π,e}` Bandpass | `1.468` | `ok: true` (`err ≤ 7.11e-15` Conv/Model-B, `rel_err ≤ 2.01e-15` 2D Poisson) |
| **`R7-A2`** | 2D `ComplexSmoothFlicker` Hecke-Theta (`e^{-π|z|²/X} z^{4k}` & `z^{6k}`) + `H_{π,1}` Bandpass vs `R6-A1` Sharp (`50M` primes, `K ∈ {100, 200}`) | `26.918` | `ok: true` (**`R6-GUARD-KS2` onset drops `1.22–1.31 → 0.99–1.08`** under matched 2D theta!) |
| **`R7-A3`** | SmoothFlicker `C¹` Hann (`O((1+\|γ\|)^{-3})`) & `C^∞` Gaussian-Mellin Integration over `GRH61a` (`1/42`) + `GRH60b` Collar | `0.175` | `ok: true` (**`123`** quadrature checks, **`R7-GUARD-T5`** logged: `2,092.2 → 160.39` under Huxley `A=2.4`) |

### Mandatory `native_operator_receipts` (Verbatim from `track_r7a_receipt.json`)

| Operator Receipt Key | Verified Count |
|---|---:|
| `dehydrate_rehydrate_2d_checks` | **`34,756`** (`19,637` `ℤ[i]` + `15,119` `ℤ[ω]`) |
| `absorber_pair_bijection_2d_checks` | **`34,756`** |
| `all_k_absorber_timing_checks` | **`109,191`** (`k ∈ {1..4}` factor + `ColumnLatticeClock` checks) |
| `quarter_turn_rotor_checks` | **`39,274`** (1-bit chiral carry `{1, -i}`) |
| `sixth_turn_rotor_checks` | **`30,238`** (1-bit chiral carry `{1, -ω}`) |
| `hecke_unit_zero_phase_drift_checks` | **`60`** (`ψ_k(u) = 1` across `k = 1..6`, all `ℤ[i]` & `ℤ[ω]` units) |
| `square_dilated_conv_and_modelB_2d_checks` | **`24`** (`k_twist ∈ {0, 1, 2}` across `ℤ[i]` & `ℤ[ω]`) |
| `poisson_bandpass_2d_checks` | **`48`** (`24` `ℤ[i]` `4k` + `24` `ℤ[ω]` `6k`) |
| `col_lattice_bandpass_checks` | **`6`** (`p ∈ {5, 7, 11}`, `e ∈ {1, 2}` on `A = 6, r = 1`) |
| `mellin_hann_and_gauss_quadrature_checks` | **`123`** |

---

## 1. `R7-A1`: Lossless 2D `ComplexSmoothFlicker` Structure, All-`k` Timing & `H_{π,e}` Bandpass (`N ≤ 25,000`)

1. **Lossless 2D `dehydrateNat` / `rehydrateValue` & `(u, R, S, C) ↔ (u', A_sq, T)` Bijection:**
   - Verified `100%` (`34,756 / 34,756`) exact reconstruction of every primary `Q1` (`ℤ[i]`: `19,637`, including `2,764 P_A`, `10,262 P_B`, `38 SQ_A`, `11 SQ_B`, `10 C_A`, `4,566 P_SQ`, `1,662 P_C`, `74 SQ_SQ`, `3 SQ_A_C_A`, `4 SQ_B_C_A`, `66 SQ_C`, `163 P_SQ_C`, `13 C_C`, `1 UNIT`) and `S6` (`ℤ[ω]`: `15,119`) address `N ≤ 25,000`.
   - Verified `34,756 / 34,756` exact Euclidean recovery `(A_sq, T) → (R, S, C)` via pure `gauss_qr` / `eisen_hex_qr` (zero stdlib `gcd` or modular inversion shortcuts), `39,274` 1-bit `{1, -i}` carries in `Q1`, `30,238` 1-bit `{1, -ω}` carries in `S6`, and `60 / 60` unit Hecke evaluations `ψ_k(u) = 1` (`err < 1e-13`).
2. **All-`k` Absorber Timing Offsets & `ColumnLatticeClock` Congruence:**
   - Verified `109,191` all-`k` (`k ∈ {1, 2, 3, 4}`) absorber checks: `N(α) = N(α_{k-free}) · N(α_{k-root})^k`, `clk.row_step * clk.period = N(π)^k`, `columnLatticePulse == b_pulse` congruence, and `#010`/`#013` `(t_wave, r_slot, u_cof, rem)` identity.
3. **2D Smooth Square-Dilated Convolution & Model-B `r = -1` Cancellation (`X = 2,000.0`, `N ≤ 25,000`):**

| Ring | `k_twist` | `|EvenΩ|` (`PS_SQ` / `PB` / `Mixed`) | `Re(S_EvenΩ)` | `Re(S_PB)` | `Re(S_Mixed)` | `Re(S_ModelB(-1))` | `err_part` | `err_dilated` | `err_modelB(-1)` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `ℤ[i]` | `0` | `9,782` (`123` / `6,502` / `3,157`) | `240.37200` | `163.49773` | `60.56066` | `86.62347` | `0.0` | `7.11e-15` | `0.0` |
| `ℤ[i]` | `1` | `9,782` | `1.58214` | `0.51256` | `0.16076` | `-0.55702` | `2.22e-16` | `5.55e-17` | `0.0` |
| `ℤ[i]` | `2` | `9,782` | `1.16316` | `0.29849` | `-3.38978` | `-0.56618` | `4.44e-16` | `0.0` | `2.22e-16` |
| `ℤ[ω]` | `0` | `7,525` (`96` / `5,906` / `1,523`) | `182.24285` | `146.33595` | `23.55274` | `110.42905` | `0.0` | `0.0` | `0.0` |
| `ℤ[ω]` | `1` | `7,525` | `1.05899` | `-0.13334` | `-0.25543` | `-1.32567` | `2.22e-16` | `3.93e-16` | `4.44e-16` |
| `ℤ[ω]` | `2` | `7,525` | `1.76295` | `-0.95119` | `-1.84856` | `-3.66532` | `0.0` | `7.57e-16` | `2.22e-16` |

4. **2D `H_{π,e}` Poisson Bandpass (`DC = 0`, `\overline{π} ∣ k*` Annihilation):**
   - Verified `48 / 48` 2D Poisson identities (`24` on `ℤ[i]` `4k` across `π ∈ {(1,1),(2,1),(3,2),(3,0)}`, `e ∈ {1,2}`, `k ∈ {0,1,2}`, max `rel_err = 1.77e-15`; `24` on `ℤ[ω]` `6k` across `π ∈ {(2,1),(3,1),(4,1),(2,0)}`, `e ∈ {1,2}`, `k ∈ {0,1,2}`, max `rel_err = 3.25e-15`) plus `6 / 6` 1D `ColumnLatticeClock` `H_{p,e}` bandpass identities (`err ≤ 1e-13`).

---

## 2. `R7-A2`: 2D `ComplexSmoothFlicker` Radial-Angular Hecke-Theta Smoothing (`e^{-π|z|²/X} z^{4k}` & `z^{6k}`) vs `R6-A1` Sharp Cutoff (`N ≤ 50,000,000`, `K ∈ {100, 200}`)

Across **`1,500,452`** `ℤ[i]` split primes and **`1,500,480`** `ℤ[ω]` split primes (`≤ 50,000,000`), replacing `R6-A1`'s sharp Fejér tent `(1 - log N / (α L_avg))_+` with 2D `ComplexSmoothFlicker` smoothing `e^{-π |z|^2 / X_α} z^{4k}` / `z^{6k}` (both scale-matched `X_α = π e^{α L_avg}` and canonical theta `X_α = e^{α L_avg}`, verified with `H_{π,1}` family bandpass `rel_err ≤ 1.25e-16`):

### 2.1 Poisson Onset Threshold Shift (`R6-GUARD-KS2`)

| Ring (`K`, `L_avg`) | `R6-GUARD-KS2` `1 + 2/L_avg` | Sharp Fejér `α (>1e-3 / >1e-2)` | Canonical Theta `α (>1e-3 / >1e-2)` | Scale-Matched 2D Theta `α (>1e-3 / >1e-2)` |
|---|---:|---:|---:|---:|
| `ℤ[i]` (`K=100`, `6.3966`) | `1.3127` | `1.3094` / `1.4137` | `1.2630` / `1.3388` | **`1.0840`** / `1.1599` |
| `ℤ[i]` (`K=200`, `7.7434`) | `1.2583` | `1.2418` / `1.3252` | `1.1610` / `1.2555` | **`1.0131`** / `1.1076` |
| `ℤ[ω]` (`K=100`, `6.9117`) | `1.2894` | `1.2368` / `1.3115` | `1.1597` / `1.2458` | **`0.9940`** / `1.0802` |
| `ℤ[ω]` (`K=200`, `8.2620`) | `1.2421` | `1.2198` / `1.2856` | `1.1500` / `1.2239` | **`1.0115`** / `1.0854` |

### 2.2 1-Level Split `p¹` Lift & Total 1-Level Density (`K = 200`, Sharp Fejér vs Matched 2D Theta)

| Ring (`K=200`) | `α` | Sharp `split_p1` | Sharp `total` (`USp`) | Matched 2D `split_p1` | Matched 2D `inert_q2` | Matched 2D `total` (`USp`) | Matched `beyond-1 target` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `ℤ[i]` (`4k`) | `0.50` | `+7.81e-07` | `0.84802` (`0.74950`) | `+9.00e-07` | `-0.21771` | `0.65022` (`0.57138`) | `4.01e-24` |
| `ℤ[i]` (`4k`) | `0.90` | `+1.69e-05` | `0.61724` (`0.54950`) | `+2.25e-04` | `-0.56366` | `0.20006` (`0.17896`) | `0.00504` |
| `ℤ[i]` (`4k`) | `1.25` | `+0.00145` | `0.42652` (`0.39955`) | **`+0.08304`** | `-0.89397` | `-0.09564` (`0.01769`) | `0.19366` |
| `ℤ[i]` (`4k`) | `1.50` | `+0.04932` | `0.33843` (`0.33292`) | **`+0.37231`** | `-1.13876` | `-0.06758` (`0.00242`) | `0.42838` |
| `ℤ[i]` (`4k`) | `1.90` | `+0.19721` | `0.27361` (`0.26278`) | **`+0.88975`** | `-1.53455` | `0.04013` (`-0.00013`) | `0.82583` |
| `ℤ[ω]` (`6k`) | `0.50` | `+4.81e-09` | `0.78502` (`0.74950`) | `+1.05e-06` | `-0.27753` | `0.55749` (`0.56743`) | `2.01e-30` |
| `ℤ[ω]` (`6k`) | `0.90` | `-9.49e-06` | `0.54576` (`0.54950`) | `+6.28e-05` | `-0.61033` | `0.09761` (`0.17333`) | `0.00404` |
| `ℤ[ω]` (`6k`) | `1.25` | `+0.00408` | `0.35033` (`0.39955`) | **`+0.13296`** | `-0.94172` | `-0.14273` (`0.01459`) | `0.19523` |
| `ℤ[ω]` (`6k`) | `1.50` | `+0.06198` | `0.27800` (`0.33292`) | **`+0.45399`** | `-1.18658` | `-0.08131` (`0.00168`) | `0.43232` |
| `ℤ[ω]` (`6k`) | `1.90` | `+0.21317` | `0.20712` (`0.26278`) | **`+0.86965`** | `-1.58405` | `-0.07410` (`-0.00018`) | `0.83046` |

### 2.3 Variance `Diag + OffDiag` Decomposition (`K = 200`, `α ∈ {1.25, 1.50, 1.90}`)

| Ring (`K=200`) | `α`, Mode (`N_split`) | `Var(S_split)` | `USp` 1-Lvl Var | `Diag (p₁=p₂)` | `OffDiag Total` | `[0, π/K]` | `(π/K, 3π/K]` | `(3π/K, 4π/K]` | Bulk |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `ℤ[i]` | `1.50`, Sharp (`5,234`) | `0.30093` | `0.37037` | `0.61114` | `-0.30778` | `+1.96173` | `-2.34707` | `+0.10698` | `-0.02763` |
| `ℤ[i]` | `1.50`, 2D Matched (`147,305`) | **`1.00360`** | `1.67327` | `3.34912` | **`-2.20690`** | `+65.77967` | `-70.10490` | `+3.18444` | `-0.83751` |
| `ℤ[i]` | `1.90`, Sharp (`89,806`) | `0.33269` | `0.57138` | `1.04158` | `-0.66999` | `+34.69153` | `-36.42564` | `+1.65692` | `-0.43615` |
| `ℤ[i]` | `1.90`, 2D Matched (`1,500,452`) | **`1.28144`** | `2.47195` | `5.79341` | **`-3.72031`** | **`+1554.758`** | **`-1602.312`** | `+72.890` | `-19.286` |
| `ℤ[ω]` | `1.50`, Sharp (`10,626`) | `0.20281` | `0.37037` | `0.57972` | `-0.32959` | `+3.60339` | `-4.14937` | `+0.19136` | `-0.04892` |
| `ℤ[ω]` | `1.50`, 2D Matched (`303,899`) | **`0.71038`** | `1.69342` | `3.42206` | **`-2.50557`** | `+129.30485` | `-135.86418` | `+6.19359` | `-1.62951` |
| `ℤ[ω]` | `1.90`, Sharp (`224,472`) | `0.22956` | `0.57138` | `1.00348` | `-0.72848` | `+73.42459` | `-76.44097` | `+3.48230` | `-0.91821` |
| `ℤ[ω]` | `1.90`, 2D Matched (`1,500,480`) | **`0.74154`** | `2.49251` | `5.88687` | **`-4.38904`** | **`+3677.292`** | **`-3784.128`** | `+172.121` | `-45.596` |

- **Key Finding (`R7-A2`):** Removing the sharp Fejér tent `(1 - u/α)_+` in favor of smooth 2D `ComplexSmoothFlicker` `e^{-π|z|²/X} z^{4k}` / `z^{6k}` smoothing eliminates the `2/L_avg` onset lag (`α_onset ≈ 1.01` at `K=200`, vs `1.22–1.24`), amplifies the beyond-1 split lift (`+0.87–0.89` at `α=1.9`, matching the smooth-step `USp` integral `~0.83`), and scales the resonant `FPSK` `[0, π/K]` / `(π/K, 3π/K]` cancellation into the `10³` regime while holding `Var(S_split)` strictly below `USp` variance (`1.281 < 2.472` in `ℤ[i]`, `0.742 < 2.493` in `ℤ[ω]`).

---

## 3. `R7-A3`: SmoothFlicker `C¹` Hann & `C^∞` Gaussian-Mellin Integration Over `GRH61a` (`1/42`) + `GRH60b` Zero-Density Collar

Replacing `R6-B1`'s unsmoothed pointwise bound (`k_req = 1,162.9` at `log10(Q) = 12, ε = 1e-4`) with genuine composite Gauss–Legendre Mellin integrals (`123` quadrature checks) over `δ_eff(γ) = max(δ_42(γ), δ_Stechkin(γ))`:

| `log10(Q)` | `ε` | `δ_42(0)` | `k12` Hann `C¹` | `k12` Gauss `C^∞` | `k12` Huxley `C^∞` | `k_req` Collar Hann `C¹` (`Siegel` / `ε/100`) | `k_req` Collar Gauss `C^∞` (`Siegel` / `ε/100`) | `k_req` Huxley `A=2.4` Hann `C¹` | `k_req` Huxley `A=2.4` Gauss `C^∞` (`Siegel` / `ε/100`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `6` | `1e-4` | `0.00069678` | `30.300` | `11.408` | `0.251` | `2,218.48` / `3,684.27` | `2,003.71` / `3,426.29` | `283.37` | `251.62` / `423.20` |
| `6` | `1e-18` | `0.00939487` | `14.913` | `5.579` | `0.168` | `688.04` / `780.21` | `664.22` / `754.57` | `462.09` | `447.12` / `509.40` |
| `12` | `1e-3` | `0.00003472` | `60.483` | `22.972` | `0.239` | `19,048.02` / `34,311.20` | `16,483.82` / `31,204.55` | `148.47` | **`130.21`** / `218.90` |
| **`12`** | **`1e-4`** | `0.00035142` | `57.415` | `21.801` | `0.232` | `2,290.31` / `3,738.46` | `2,092.20` / `3,512.13` | `177.66` | **`160.39`** / **`246.14`** |
| `12` | `1e-6` | `0.00098482` | `51.738` | `19.636` | `0.218` | `1,201.34` / `1,672.98` | `1,127.85` / `1,592.02` | `226.24` | `210.78` / `288.66` |
| `12` | `1e-18` | `0.00478524` | `27.704` | `10.484` | `0.152` | `677.42` / `766.24` | `659.02` / `747.27` | `365.87` | `356.05` / `404.67` |
| `24` | `1e-4` | `0.00017644` | `111.650` | `42.590` | `0.222` | `2,391.04` / `3,836.77` | `2,200.95` / `3,625.56` | `107.35` | **`98.23`** / `138.40` |
| `24` | `1e-18` | `0.00241517` | `53.319` | `20.304` | `0.144` | `677.75` / `765.21` | `661.53` / `748.76` | `267.50` | `261.10` / `290.98` |

### Honest Guardrail Logged: **`R7-GUARD-T5`**
1. **Why Collar-Only Mellin Smoothing Still Gives `k_req = 2,092.20` (`3,512.13` vs `ε/100`) at `(12, 1e-4)`:**
   - Although `C¹` Hann (`O((1+|γ|)^{-3})`) and `C^∞` Gaussian-Mellin smoothing (`e^{-σ_v² γ²/2}`) make the `γ`-sum converge cleanly without Perron `log(Y)` divergence, `unconditional_dh_distinct_tight_core` uses `L(0) = log(3 Q²)` (`δ_42(0) = 0.00035142`, vs `R6-B1`'s `log(4Q)` `0.000860`), and integrating over `~ log(Q)/π` zeros in `[σ₀, 1 - δ_42]` adds a `~ log Q` zero-count factor before `Q^{-(k/2) δ}` takes hold.
2. **`7.2×–13.0×` Reduction Under `GRH60b` Zero-Density Collar (`Q^{A(1-σ)}`, Huxley `A = 2.4`):**
   - Pairing `C^∞` Gaussian-Mellin smoothing with a `Q^{A(1-σ)}` zero-density collar collapses `k_req` from `R6-GUARD-T4`'s `1,162.9` (and collar-only `2,092.20`) down to **`160.39`** (self-consistent Siegel residual) / **`246.14`** (vs `ε/100`) at `log10(Q) = 12, ε = 1e-4`, and **`98.23`** at `log10(Q) = 24, ε = 1e-4` — confirming that closing `G4-A` at moderate `k` requires coupling Mellin smoothing with an averaged zero-density exponent (or bilinear dispersion) rather than single-`χ` boundary repulsion alone.
