# Run 14B Worker W1 (`R14B-W1`) Findings — Equator-Centered 2D-Skin 3D QAM & Beltrami Conditioning, `60`-dps Signed Guinand–Weil Matrix on `ℚ(ζ₁₂)`, and Wang–Yan–Dai `RMHB` Aliasing Norms

**Script:** `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w1_erh_3dqam_signed_weil_and_rmhb_aliasing.py`  
**Receipt:** `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w1.json`  
**Deterministic Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `dc3efa8066de755ae8a7d89fd659c8d35ae78dc3bbbbdb2a885ec2ea9aaefd77`  
**Runtime (`OPENBLAS_NUM_THREADS=1`):** `62.13s` (Fresh Run 1) / `61.38s` (`61.3833s` in Fresh Run 2 receipt; breakdown: `#013` carrier + 4-rail lattice `0.0591s`, Section A `0.3660s`, `60`-dps `L`-zeros `24.4619s`, Section B `35.4426s`, Section C `1.0536s`), strictly `< 180 s`  
**Native Operator Receipts (`all_checks_ok: true`, `61,044` total):** `b_pulse_z_calls: 27,128`, `b_pulse_gauss_calls: 72`, `tdm_endpoint_pulse_checks: 75`, `wave_shear_013_witness_checks: 26,304`, `fpsk_row_clock_checks: 24`, `four_rail_algebraic_decomps: 6,540`, `qam_3d_gram_spectral_checks: 24`, `beltrami_2d_leaf_checks: 520`, `nested_flog_inv3d_checks: 124`, `l_zero_60dps_checks: 165`, `guinand_weil_60dps_checks: 12`, `offline_quartet_sensitivity_checks: 36`, `rmhb_aliasing_identity_checks: 20`.  
**`NFF-LAW-2c+` Audit (`--mode eft --json`):** `PASS` on both `.py` and `.json` (`0` violations, `0` CSVs, `0` flat marking sieves, `0` flat lookup tables, `0` GCD/`e1`/CAS calls).  
**Lean Contract Alignment:** `DualCrescentFlickerBeltramiAndEulerBallBridge.lean` (`14A-M1`), `ERHThreeChannelDecoupledAlignmentBridge.lean` (`14A-M2`), `WeilDynamicAnchorGuard42AndSchurBridge.lean` (`RH-GUARD-42`).

---

## 0. Pure-EFT `#016`/`#020` + `#013` Wave-Shear Carrier & 4-Rail `ℚ(ζ₁₂)` Lattice (`A = 720`, `P_max = 65,536`)

All primes and prime powers up to `P_max = max(5000, 4 · 128²) = 65,536` were generated strictly via `#016`/`#020` division-difference pulses (`b_pulse_z`, `tdm_endpoint_pulse`) and live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear transport at master factorial anchor `A = 6! = 720` (`360` Wave-0 odd slots, `192` coprime slots, Square Cutoff `q ≤ 256`):
- **Total primes `k = 1` (`n ≤ 65,536`):** `6,542` (`2` + `6,541` odd primes; `6,540` primes `p ≥ 5` across the 4 Mod-12 rails).
- **Total higher prime powers `k ≥ 2` (`n ≤ 65,536`):** `93` (every odd prime power verified directly against `#013` `verify_wave_shear_witness`).
- **4-Rail Mod-12 Exact Algebraic Decompositions inside `K = ℚ(ζ₁₂) = ℚ(i, ω, √3)` (`6,540/6,540` verified):**
  - `R1` (`p ≡ 1 mod 12`, `1,623` primes) & `R5` (`p ≡ 5 mod 12`, `1,634` primes): unique `ℤ[i]` split `p = a² + b²` (`0 < b < a`), mapped via `2 atan2(b, a)` into `Q₁ = (0, π/2)` (`R1`) and `Q₂ = (π/2, π)` (`R5`), with `FPSKRowClock` + `b_pulse_gauss` verified on `24` leading split primes.
  - `R7` (`p ≡ 7 mod 12`, `1,636` primes): unique `ℤ[ω]` split `p = u² + u v + v²` (`0 < v < u`), mapped via `π + 3 atan2((√3/2)v, u + v/2)` into `Q₃ = (π, 3π/2)`.
  - `R11` (`p ≡ 11 mod 12`, `1,647` primes): unique `ℤ[√3]` fundamental Pell-sector norm `p = 3 y² - x²` (`0 < x < y`), mapped via `3π/2 + (π/2) · atanh(x / (y√3)) / atanh(1/√3)` into `Q₄ = (3π/2, 2π)`.

---

## 1. Section A — Curing `R12-GUARD-ERH1`/`ERH2` via Equator-Centered 2D-Skin 3D QAM & `14A-M1` 2D-Leaf Beltrami Tensor (`M ∈ {16, 32, 64, 128}`, `L_mer = 4`)

### 1.1 Exact Reproduction of `12B W3` Frozen `r₀ = 1.0` Pinch Bug (`ii_conformal_ht_lat_mer_2d`, Split Primes)

| `M` | `P_max` | Split Primes | `ψ_HT` Range | `λ_min` | `λ_max` | `κ(G_M)` | `RH-GUARD-42` (`576 M²`) | `κ / (576 M²)` | Breaches Wall |
|---:|---:|---:|---|---:|---:|---:|---:|---:|:---:|
| `16` | `5,000` | `329` | `[2.030, 2.908]` | `5.786e-08` | `208.13` | **`3.5970e+09`** | `1.4746e+05` | `2.439e+04` | **Yes** |
| `32` | `5,000` | `329` | `[2.030, 2.908]` | `1.336e-09` | `210.16` | **`1.5727e+11`** | `5.8982e+05` | `2.666e+05` | **Yes** |
| `64` | `16,384` | `941` | `[2.030, 2.936]` | `1.297e-10` | `447.82` | **`3.4521e+12`** | `2.3593e+06` | `1.463e+06` | **Yes** |
| `128` | `65,536` | `3,257` | `[2.030, 2.962]` | `7.624e-12` | `1001.90` | **`1.3142e+14`** | `9.4372e+06` | `1.393e+07` | **Yes** |

This matches `12B W3`'s baseline (`3.5970e+09` at `M = 16`, `1.3142e+14` at `M = 128`) identically.

### 1.2 Full 4-Rail Mod-12 (`R1, R5, R7, R11`) 2D-Skin 3D QAM Meridian Benchmark vs. `RH-GUARD-42` (`576 M²`)

All four equator-centered / `#085` `flickerCompress(r) = 1 - 1/(1 + r)` meridian mappings were benchmarked side-by-side against frozen `r₀ = 1.0` with `L_mer = 4` meridian harmonics × `K = M // 4` azimuthal harmonics (`w_p = (log p / √p) exp(-p / (P_max/2))`):
- **`(i) i_flog_equator_scaled`:** Exact conformal `#085` identity `cos(ψ_HT) = 1 - 2 · flickerCompress(p / A_flog)` (`ψ_HT = 2 atan2(√p, √A_flog)` verified to `< 1e-13`), anchored at active factorial `A_flog = max {N! ≤ P_max / 2}` (`6! = 720` at `P_max = 5,000`; `7! = 5,040` at `P_max = 16,384` and `65,536`), placing `p = N!` identically at the equator `ψ = π/2`.
- **`(ii) ii_plog_step_equator`:** Prime-count quantile `n = π(p)` via `flickerCompress((n - 0.5) / (π_act - n + 0.5)) = (n - 0.5) / π_act`, `ψ = π · (n - 0.5) / π_act`.
- **`(iii) iii_glog_gamorial_equator`:** Continuous Gamorial index `w(p)` solving `Γ(1 + w(p)) = p` (`|1 + glogRecip(w(p)) - 1/p| < 1e-12` verified pointwise), normalized onto `[0, π]`.
- **`(iv) iv_log_log_mertens`:** Constant-gain `P → P²` Mertens coordinate `log(log p)` normalized across `[log log 2, log log P_max]`.

| Meridian Variant | `M` | `P_max` | `ψ` Weighted Mean (`|· - π/2|`) | `λ_min` | `λ_max` | `κ(G_M)` | `κ / (576 M²)` | Passes `576 M²` | Local Beltrami `‖μ‖` / `κ(A(μ))` |
|---|---:|---:|---|---:|---:|---:|---:|:---:|---|
| **`0_frozen_r0_pinch`** | `16` | `5,000` | `2.785` (`1.214`) | `1.116e-07` | `212.27` | `1.9016e+09` | `1.290e+04` | **No** | `0.500` / `9.000` |
| | `32` | `5,000` | `2.785` (`1.214`) | `2.419e-09` | `224.91` | `9.2996e+10` | `1.577e+05` | **No** | `0.500` / `9.000` |
| | `64` | `16,384` | `2.839` (`1.268`) | `5.470e-10` | `470.38` | `8.5991e+11` | `3.645e+05` | **No** | `0.500` / `9.000` |
| | `128` | `65,536` | `2.888` (`1.317`) | `1.622e-11` | `1037.98` | `6.3974e+13` | `6.779e+06` | **No** | `0.500` / `9.000` |
| **`(i) flog_equator_scaled`** | `16` | `5,000` (`6!`) | `1.414` (`0.157`) | `2.4638` | `97.44` | **`39.55`** | `2.682e-04` | **Yes** | `0.185` / `2.117` |
| | `32` | `5,000` (`6!`) | `1.414` (`0.157`) | `2.1208` | `101.50` | **`47.86`** | `8.114e-05` | **Yes** | `0.185` / `2.117` |
| | `64` | `16,384` (`7!`) | `1.084` (`0.486`) | `0.6245` | `207.30` | **`331.95`** | `1.407e-04` | **Yes** | `0.229` / `2.543` |
| | `128` | `65,536` (`7!`) | **`1.599` (`0.028`)** | `11.5791` | `400.73` | **`34.61`** | `3.667e-06` | **Yes** | `0.128` / `1.676` |
| **`(ii) plog_step_equator`** | `16` | `5,000` | `0.764` (`0.807`) | `7.3031` | `150.97` | **`20.67`** | `1.402e-04` | **Yes** | `0.102` / `1.507` |
| | `32` | `5,000` | `0.764` (`0.807`) | `6.4251` | `174.43` | **`27.15`** | `4.603e-05` | **Yes** | `0.102` / `1.507` |
| | `64` | `16,384` | `0.728` (`0.843`) | `12.6458` | `356.70` | **`28.21`** | `1.196e-05` | **Yes** | `0.105` / `1.527` |
| | `128` | `65,536` | `0.701` (`0.869`) | `24.7208` | `738.17` | **`29.86`** | `3.164e-06` | **Yes** | `0.108` / `1.541` |
| **`(iii) glog_gamorial_equator`** | `16` | `5,000` | `2.168` (`0.597`) | `3.4866` | `104.22` | **`29.89`** | `2.027e-04` | **Yes** | `0.138` / `1.745` |
| | `32` | `5,000` | `2.168` (`0.597`) | `0.3136` | `107.42` | **`342.50`** | `5.807e-04` | **Yes** | `0.138` / `1.745` |
| | `64` | `16,384` | `2.279` (`0.709`) | `0.1304` | `224.47` | **`1,721.93`** | `7.298e-04` | **Yes** | `0.180` / `2.067` |
| | `128` | `65,536` | `2.387` (`0.816`) | `0.0122` | `517.59` | **`42,359.68`** | `4.489e-03` | **Yes** | `0.228` / `2.525` |
| **`(iv) log_log_mertens`** | `16` | `5,000` | `2.672` (`1.101`) | `2.120e-03` | `181.62` | `8.5676e+04` | `5.810e-01` | **Yes** | `0.386` / `5.089` |
| | `32` | `5,000` | `2.672` (`1.101`) | `4.227e-05` | `187.50` | **`4.4359e+06`** | `7.521e+00` | **No** | `0.386` / `5.089` |
| | `64` | `16,384` | `2.736` (`1.166`) | `2.066e-05` | `395.49` | **`1.9146e+07`** | `8.115e+00` | **No** | `0.430` / `6.295` |
| | `128` | `65,536` | `2.798` (`1.227`) | `1.245e-06` | `893.70` | **`7.1760e+08`** | `7.604e+01` | **No** | `0.482` / `8.198` |

### 1.3 `14A-M1` 2D-Leaf Beltrami Regularity & Nested `Flog` Leaf Stacking (`3592105.pdf` §12)
- Across **all `20` `(M, variant)` cells × `26` complex dilatations (`520` evaluations total)** in the local shell `‖μ‖ ≤ 1/2`, `beltramiTensor(μ)` satisfied `|det A(μ) - 1| ≤ 8.882e-16 < 1e-14`, symmetry to `< 1e-15`, exact eigenvalue agreement with `(1 ∓ |μ|)/(1 ± |μ|)`, and Cayley conditioning ceiling `κ(A(μ)) = ((1 + |μ|)/(1 - |μ|))² ≤ 9.0` (`grid_max_cond = 9.000000000000005`, local-shell conditioning `1.51..2.54` on `Plog_step`/`Flog`/`Glog`).
- Preserving `3592105.pdf` §12's honest **2D-leaf** Beltrami scope, exact `Fraction` checks of `inv3D_cylinder_nested_flog_disjoint` verified `4,032` strictly disjoint cross-leaf pairs across nested factorial Horn-Torus skins `r₀ ∈ {1!, 2!, ..., 8!}`.

---

## 2. Section B — `60`-dps Signed Guinand–Weil Difference Matrix on `K = ℚ(ζ₁₂)` (`ζ`, `χ_{-4}`, `χ_{+12}`)

### 2.1 Exact Explicit-Formula Sign Convention & `60`-dps Verification

Using Gaussian-modulated QAM basis functions `Φ_m(u) = (2α/π)^{1/4} exp(-α(u - x_m)² - i ω_m u)` with closed-form Fourier–Mellin transform `Φ̂_m(r) = (2π/α)^{1/4} exp(-(r - ω_m)²/(4α) + i(r - ω_m) x_m)` and spectral kernel `H_{mn}(r) = Φ̂_m(r) conj(Φ̂_n(conj(r)))`:
$$Z_{mn} = \sum_{\rho} H_{mn}\!\left(\frac{\rho - 1/2}{i}\right) = W_{\mathrm{Arch}}[m, n] - \big(W_{\mathrm{Prime}}^{(k=1)}[m, n] + W_{\mathrm{Prime}}^{(k \ge 2)}[m, n]\big) - W_{\mathrm{Pole}}^{\mathrm{signed}}[m, n],$$
where:
- `W_Arch[m, n] = log(q / π) g_{mn}(0) + (1 / (2π)) ∫ H_{mn}(t) Re ψ((1/2 + a + i t)/2) dt` (`a = 0` for `ζ, χ_{+12}`; `a = 1` for `χ_{-4}`),
- `W_Prime^{(k=1)}` and `W_Prime^{(k≥2)}` sum `(log p / p^{k/2}) [χ(p^k) g_{mn}(k log p) + conj(χ(p^k)) g_{mn}(-k log p)]` strictly over our `#013` prime-power carrier,
- `W_Pole_signed[m, n] = -(H_{mn}(i/2) + H_{mn}(-i/2))` for `ζ` (`q = 1`, pole residue `-1` of `Λ'/Λ` at `s = 0, 1`) and `0` identically for primitive `χ_{-4}` and `χ_{+12}`.

All `55` positive critical-line zeros per channel (`165` total) were refined and verified live at `60` dps (`|Re(ρ) - 1/2| < 1e-48` and `|L(ρ, χ)| < 1e-48`):
- `ζ`: `γ₁ = 14.134725...`, `γ₂ = 21.022040...`, `γ₅₅ = 153.024694...`
- `χ_{-4}`: `γ₁ = 6.020949...`, `γ₂ = 10.243770...`, `γ₅₅ = 106.694459...`
- `χ_{+12}`: `γ₁ = 3.804628...`, `γ₂ = 6.692223...`, `γ₅₅ = 84.227533...`

### 2.2 Standard Smooth QAM Weil Basis (`M ∈ {16, 32, 64}`, `α = 3.5`, `x ∈ {-0.22, +0.22}`)

| Channel | `M` | `‖W - Z‖_max` (`60` dps) | `‖W_Arch‖_F` | `‖W_Pole‖_F` | `‖W_Prime^{(k=1)}‖_F` | `‖W_Prime^{(k≥2)}‖_F` | `λ_min(W)` | `λ_max(W)` | `κ(W)` | `λ_min(W_pert)` `δ = 0.05 / 0.10 / 0.25` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`ζ`** | `16` | `1.161e-47` | `10.651` | `8.24e-20` | `2.937` | `0.305` | `+0.3169` | `4.438` | `14.01` | `+0.7193 / +0.7194 / +0.7199` (`pos`) |
| | `32` | `1.161e-47` | `15.893` | `8.24e-20` | `4.035` | `0.422` | `+0.3167` | `5.228` | `16.51` | `+0.3418 / +0.3418 / +0.3418` (`pos`) |
| | `64` | `1.161e-47` | `23.716` | `8.24e-20` | `5.634` | `0.613` | `+1.291e-07` | `6.250` | `4.84e+07` | **`-1.432e-05 / -5.785e-05 / -3.697e-04`** (`< 0`) |
| **`χ_{-4}`** | `16` | `6.004e-56` | `14.708` | `0` | `1.274` | `6.62e-03` | `+0.3609` | `6.311` | `17.48` | `+0.3859 / +0.3844 / +0.3737` (`pos`) |
| | `32` | `6.295e-56` | `21.918` | `0` | `1.897` | `9.37e-03` | `+0.3133` | `6.659` | `21.25` | `+0.3290 / +0.3279 / +0.3201` (`pos`) |
| | `64` | `1.514e-41` | `36.397` | `0` | `2.996` | `1.52e-02` | `+8.789e-07` | `9.895` | `1.13e+07` | **`-1.711e-04 / -6.961e-04 / -4.687e-03`** (`< 0`) |
| **`χ_{+12}`** | `16` | `8.131e-29` | `18.379` | `0` | `0.297` | `1.74e-06` | `+0.4387` | `7.890` | `17.98` | `+0.5430 / +0.5418 / +0.5328` (`pos`) |
| | `32` | `8.131e-29` | `27.614` | `0` | `0.401` | `2.49e-06` | `+0.2285` | `8.489` | `37.16` | `+0.2461 / +0.2456 / +0.2423` (`pos`) |
| | `64` | `8.131e-29` | `51.166` | `0` | `0.713` | `4.52e-06` | `+4.385e-07` | `15.563` | `3.55e+07` | **`-1.135e-05 / -5.997e-05 / -7.111e-04`** (`< 0`) |

### 2.3 Node-Targeted Oscillatory QAM Weil Basis (`M = 4`, `x ∈ {-1.10, +1.10}`, `ω ∈ {-γ₁, +γ₁}`, `α_node = (γ₂ - γ₁)² / 14`)

| Channel | `α_node` | `‖W - Z‖_max` (`60` dps) | `λ_min(W_on_line)` | `λ_max(W_on_line)` | `λ_min(W_pert)` (`δ = 0.05`) | `λ_min(W_pert)` (`δ = 0.10`) | `λ_min(W_pert)` (`δ = 0.25`) | `weilSignedDiscrepancy < 0` |
|---|---:|---:|---:|---:|---:|---:|---:|:---:|
| **`ζ`** | `3.3882` | `3.816e-40` | **`+2.296e-03`** | `2.724` | **`-0.01420`** | **`-0.06398`** | **`-0.42404`** | **All 3 `δ`** |
| **`χ_{-4}`** | `1.2737` | `3.304e-24` | **`+4.032e-03`** | `4.442` | **`-0.02290`** | **`-0.10432`** | **`-0.70204`** | **All 3 `δ`** |
| **`χ_{+12}`** | `0.5956` | `3.850e-11` | **`+7.150e-06`** | `6.502` | **`-0.03942`** | **`-0.15916`** | **`-1.06181`** | **All 3 `δ`** |

Every single perturbed minimum eigenvalue was cross-verified against `14A-M2`'s exact signed discrepancy `weilSignedDiscrepancy(G_pos, G_neg_pert, v_min) = Re(v_min^H G_pos v_min) - Re(v_min^H G_neg_pert v_min)` to `< 1e-11`. Unlike always-positive Gram operators (`R11-GUARD-RH1`), the true Guinand–Weil difference operator genuinely flips sign (`< 0`) under off-line zeros once spectral resolution crosses the bisection (`M = 64` smooth or `M = 4` node-targeted), while remaining strictly positive (`> 0`) on all true critical-line zeros.

---

## 3. Section C — Wang–Yan–Dai `RMHB` Collocation-Aliasing Matrix Norm `‖E_A‖_max` (`14A-M2`)

On the full 4-rail `#013` prime-power collocation carrier (`n = p^k ≤ P_max`, `p ≥ 5`: `667` `k=1` + `25` `k≥2` at `P_max = 5,000`; `1,898` + `41` at `16,384`; `6,540` + `69` at `65,536`), with tracked low-order matrix `E` (`ℓ = 0..3` × `K_az = M // 4`), dual reconstruction `E^* = (E^H E)^{-1} E^H`, and combined spillover `E_1 = [E_1^{(mer)}(\ell=4..7),\; E_1^{(pp)}(k \ge 2)]`:

| Meridian Variant | `M` | `‖E^* E - I‖_max` | `RMHB` Split Residual | `‖E_A‖_max` (Comb.) | `‖E_A^{(mer)}‖_max` | `‖E_A^{(pp)}‖_max` | `‖E_A‖_F` (Comb.) | `% > 10^{-3}` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`0_frozen_r0_pinch`** | `16` | `1.010e-07` | `5.273e-08` | `1,023.63` | `1,023.63` | `215.28` | `3,203.25` | `100.0%` |
| | `32` | `3.768e-06` | `8.257e-07` | `1,472.39` | `1,472.39` | `1,289.69` | `11,097.90` | `100.0%` |
| | `64` | `3.264e-05` | `1.539e-05` | `2,640.04` | `1,973.25` | `2,640.04` | `45,651.70` | `100.0%` |
| | `128` | `1.187e-03` | `2.285e-04` | **`5,472.40`** | `2,420.92` | **`5,472.40`** | **`159,566.31`** | `100.0%` |
| **`(i) flog_equator_scaled`** | `16` | `5.107e-15` | `1.333e-15` | `1.802` | `1.802` | `0.0337` | `7.56` | `99.2%` |
| | `32` | `6.551e-15` | `1.304e-15` | `1.739` | `1.739` | `0.0558` | `11.02` | `99.9%` |
| | `64` | `6.928e-14` | `9.798e-15` | `4.797` | `4.797` | `0.0554` | `38.49` | `99.4%` |
| | `128` | `2.869e-15` | `4.580e-16` | **`1.005`** | `1.005` | **`0.0206`** | **`12.63`** | `93.0%` |
| **`(ii) plog_step_equator`** | `16` | `3.386e-15` | `1.006e-15` | `0.682` | `0.682` | `0.0230` | `1.70` | `96.5%` |
| | `32` | `4.219e-15` | `1.173e-15` | `0.679` | `0.679` | `0.0232` | `2.44` | `97.0%` |
| | `64` | `5.718e-15` | `8.391e-16` | `0.700` | `0.700` | `0.0165` | `3.63` | `85.5%` |
| | `128` | `4.753e-15` | `7.697e-16` | **`0.711`** | `0.711` | **`0.0104`** | **`5.24`** | `67.0%` |
| **`(iii) glog_gamorial_equator`** | `16` | `4.940e-15` | `1.343e-15` | `0.700` | `0.700` | `0.0321` | `2.71` | `99.2%` |
| | `32` | `3.006e-14` | `4.399e-15` | `1.711` | `1.711` | `0.1314` | `13.39` | `99.9%` |
| | `64` | `6.213e-14` | `1.097e-14` | `3.432` | `3.432` | `0.1681` | `40.01` | `100.0%` |
| | `128` | `6.835e-13` | `2.090e-13` | **`10.278`** | `10.278` | **`0.2096`** | **`144.84`** | `99.9%` |
| **`(iv) log_log_mertens`** | `16` | `5.592e-12` | `2.798e-12` | `34.40` | `34.40` | `1.399` | `178.59` | `100.0%` |
| | `32` | `1.348e-10` | `4.548e-11` | `190.41` | `190.41` | `10.471` | `1,097.58` | `100.0%` |
| | `64` | `7.207e-10` | `2.721e-10` | `341.74` | `341.74` | `14.142` | `2,646.59` | `100.0%` |
| | `128` | `1.256e-08` | `3.389e-09` | `664.59` | `664.59` | `19.268` | `5,796.09` | `100.0%` |

---

## 4. Summary of New Run 14B `W1` Positive Findings & Guardrails (`R14-*-C1*`)

- **`R14-POS-C1A` (Equator-Centered 3D QAM Cure of `R12-GUARD-ERH1` + `14A-M1` 2D-Leaf Beltrami):** Replacing frozen `r₀ = 1.0` (`κ = 1.90e9..6.40e13` on 4-rail, `3.60e9..1.31e14` on `12B` split baseline) with equator-centered `#085` `flickerCompress` meridian mappings keeps `κ(G_M)` strictly below `RH-GUARD-42` (`576 M²`) across all `M ∈ {16, 32, 64, 128}` on `Plog_step` (`κ = 20.67..29.86`, `O(1)` flat), `Flog` (`cos ψ = 1 - 2 flickerCompress(p / N!)`, `κ = 34.61..331.95`, `34.61` at `M = 128` with `A = 7! = 5,040` and equator offset `0.0278` rad), and `Glog` (`Γ(1 + w) = p`, `κ = 29.89..4.24e4`), while `14A-M1`'s 2D-leaf `beltramiTensor(μ)` satisfies `|det A - 1| ≤ 8.88e-16` and Cayley `κ(A) ≤ 9` throughout `‖μ‖ ≤ 1/2` over `4,032` disjoint nested `1!..8!` leaf pairs.
- **`R14-GUARD-C1A` (Double-Log Mertens Meridian Compression Wall):** Despite its `P → P²` constant-gain shift invariance, normalizing `log(log p)` on `[log log 2, log log P_max]` piles active prime mass toward `ψ → π` (`ψ_mean = 2.67..2.80`), passing `RH-GUARD-42` at `M = 16` (`8.57e4 < 1.47e5`) but breaching `576 M²` for all `M ≥ 32` (`4.44e6`, `1.91e7`, `7.18e8`) and degrading `RMHB` dual conditioning (`proj_err = 1.26e-08` at `M = 128`).
- **`R14-POS-C1B` (`60`-dps Signed Guinand–Weil Matrix & Adversarial Off-Line Negative Discrepancy on `ℚ(ζ₁₂)`):** Moving strictly past `R11-GUARD-RH1`'s always-positive Gram forms, `W = W_Arch - (W_Prime^{(k=1)} + W_Prime^{(k≥2)}) - W_Pole_signed` matches verified `60`-dps zero sums `Z` (`55` zeros/channel, `|L(ρ, χ)| < 1e-48`) to `≤ 8.13e-29` (`1.16e-47` on `ζ`, `≤ 1.51e-41` on `χ_{-4}`, `8.13e-29` on `χ_{+12}`) with `λ_min(W) > 0`, and detects synthetic off-line quartets `1/2 ± δ ± i γ₁` (`δ ∈ {0.05, 0.10, 0.25}`) via strictly negative `λ_min(W_pert) < 0` (`14A-M2` `weilSignedDiscrepancy < 0`) across all three channels both at `M = 64` smooth (`-1.14e-05..-4.69e-03`) and on the `M = 4` spectral-gap-calibrated node-targeted oscillatory QAM basis (`-0.0142..-1.062`).
- **`R14-GUARD-C1B` (Finite-Resolution Off-Line Blind Spot on Coarse Smooth Weil Bases):** On the standard smooth basis (`α = 3.5`, `|Δx| = 0.44`), `M = 16` and `M = 32` stay strictly positive (`λ_min(W_pert) ≥ 0.242`) under off-line quartet injection across all `δ ∈ {0.05, 0.10, 0.25}` because coarse frequency spacing smears over multiple on-line zeros; negative discrepancy emerges only past the spectral-resolution bisection (`M = 64` smooth or `M = 4` node-targeted QAM).
- **`R14-POS-C1C` (`14A-M2` `RMHB` Collocation-Aliasing Suppression):** `E^*(E f_low + E_1 f_high) = f_low + (E^* E_1) f_high` holds to `≤ 2.09e-13` (`‖E^* E - I‖_max ≤ 6.84e-13`) across `M ∈ {16, 32, 64, 128}` on `Plog_step`, `Flog`, and `Glog`, slashing combined `‖E_A‖_max` by `7,699×` at `M = 128` (`5,472 → 0.711` on `Plog_step`; `5,443×` to `1.005` on `Flog`), `‖E_A‖_F` by `30,479×` (`159,566 → 5.24`), and `k ≥ 2` prime-power aliasing `‖E_A^{(pp)}‖_max` by `525,000×` down to `0.0104` on `Plog_step` (`0.0206` on `Flog`).
- **`R14-GUARD-C1C` (Irreducible `O(1)` Weighted Meridian-Spillover Floor):** Non-uniform Mellin/von Mangoldt prime weighting `w_n = (log p / √n) exp(-n / X_dec)` leaves an `O(1)` adjacent-harmonic coupling `‖E_A^{(mer)}‖_max ≈ 0.68..0.71` between tracked (`ℓ = 0..3`) and out-of-band (`ℓ = 4..7`) meridian modes even on the optimally conditioned `Plog_step` quantile grid; driving meridian spillover below `O(1)` requires weight-adapted orthogonal polynomials (weighted-CDF quantiles) rather than unweighted prime-count quantiles alone.

*Scientific Scope Note:* All results above are finite-horizon (`P_max ≤ 65,536`, `M ≤ 128`) empirical bisection measurements aligned with `14A-M1`/`14A-M2` unconditional identities; global Stage-10 wall `C1` (unconditional all-`M` signed Weil coercivity) remains open and unassumed.
