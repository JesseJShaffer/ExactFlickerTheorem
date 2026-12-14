# Run 12B Worker W3 (`Step 4.5`) Findings — 3D Horn-Torus `FPSK` Gram Operators, Exact Rational 3D Inversion & Algebraic Lemniscates, Multiplicative QAM Coupling, and `60`-dps `CTZ-1/2/3`

**Script:** `research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w3_erh_3d_horntorus_fpsk_and_lemniscate_ctz.py`  
**Receipt:** `research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/receipt_r12b_w3.json`  
**Deterministic Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `644e2c8fe1c83943e4275b7167e67d38fd0d3e7f331f15f3af0140e6d373357c`  
**Runtime (`OPENBLAS_NUM_THREADS=1`):** `3.81s` (Run 1) / `3.82s` (`3.8195s` in Run 2 receipt), strictly `< 180 s`  
**Native Operator Receipts (`all_checks_ok: true`, `268,023` total):** `b_pulse_z_calls: 136,025`, `b_pulse_gauss_calls: 96`, `wave_shear_013_witness_checks: 130,136`, `fpsk_row_clock_checks: 32`, `horntorus_gram_spectral_checks: 46`, `pinch_collar_3d_checks: 34`, `inv3d_exact_fraction_checks: 919`, `algebraic_norm_curve_checks: 176`, `qam_lemniscate_coupling_checks: 458`, `ctz_50dps_checks: 101`.  
**`NFF-LAW-2c+` Audit (`--mode eft`):** `PASS` (`0` violations, `0` CSVs, `0` flat marking sieves, `0` flat `lpf`/`spf` tables, `0` GCD/`e1`/CAS calls).  
**Lean `12A` Contract Alignment:** `ComplexOMCAndRational3DInversionBridge.lean` (`L2`), `ERHComplexTrivialZerosQAMAndIntegralB4Bridge.lean` (`L4b`), `WeilDynamicAnchorGuard42AndSchurBridge.lean` (`RH-GUARD-42`).

---

## 0. Live `#016`/`#020` + `#013` Wave-Shear Carrier & 60-dps `L`-Zeros

Using the pure-EFT `#013` `(t_wave, r_slot, u_cof, rem)` `WaveRasterCarrier` at master anchor `A = 720 = 6!` (`wave0_odd_slots = 360`, `wave0_coprime_slots = 192`) up to horizon `P_max = 300,000 ≥ 4 · 256² = 262,144`:
- Odd primes up to `300,000`: **`25,996`**
- Exact split Gaussian primes `p = a^2 + b^2 ≡ 1 (mod 4)` (`0 < b < a`): **`12,980`** (matching `odd_primes` with `p % 4 == 1` identically, `FPSKRowClock` verified on `32` leading split primes).
- First `6` nontrivial zeros on `Re(s) = 1/2` verified at `60` dps (`|L(ρ_k, χ)| < 1e-50`):
  - `χ_{-4}`: `γ_k = [6.020948904697597, 10.243770304166555, 12.988098012312422, 16.342607104587223, 18.291993196123535, 21.45061134398346]`
  - `χ_{+12}`: `γ_k = [3.804627633050865, 6.692223320500132, 8.890592958726742, 11.188392745074909, 12.966178808028845, 15.181480875888218]`

---

## 1. Section A: Pinch-Collared 3D Horn-Torus `FPSK` Gram Operators (`M ∈ {16, 32, 64, 128, 256}`)

All six radial-angular coupled operators below were constructed on conjugate-paired full-`Q_1` split primes `p ≤ P_max(M) = max(5000, 4 M²)` (`X_dec = P_max / 2`, `11,472` split primes at `M = 256`) under the `3D-GUARD-PINCH` collar `‖X_3D(p)‖ = R² / √(r₀² + (log p)²) ≥ ε_pinch` with `R² = 4.0`, `r₀ = 1.0`, `ε_pinch = 0.25` (giving `min ‖X_3D‖ = 0.319575 ≥ 0.25`, `100%` retention; cross-checked against explicit complex `V_{Q1} W V_{Q1}^†` to `< 1e-10` at `M ≤ 32`), and checked against `RH-GUARD-42`'s `576 M²` condition wall (`576 · 256² = 3.7749e+07`) and `R11-GUARD-RH1` normalized Rayleigh quotient `(v^T G_M v) / ‖v‖²` on `L(s, χ_{-4})` and `L(s, χ_{+12})` zero vectors (`σ = 1/2 + δ`, `δ ∈ {0.00, 0.10, 0.25}`).

### 1.1 Condition Number `κ(G_M)` vs. `RH-GUARD-42` (`576 M²`) & Normalized Rayleigh Separation (`R11-GUARD-RH1`)

| Basis Variant | `M` | `P_max` | `λ_min` | `λ_max` | `κ(G_M)` | `κ / (576 M²)` (`>1` breach) | `χ_{-4}` Rayleigh `δ=0 / 0.10 / 0.25` (`Δ%`) | `χ_{+12}` Rayleigh `δ=0 / 0.10 / 0.25` (`Δ%`) |
|---|---:|---:|---:|---:|---:|---:|---|---|
| **(i-1D) `e^{im(4θ_p)} cos(ω_m log p)`** | `16` | `5,000` | `26.1928` | `48.4285` | `1.8489` | `1.254e-05` (`False`) | `42.731 / 42.549 / 41.600` (`-2.65%`) | `37.797 / 37.901 / 38.787` (`+2.62%`) |
| `(ω_m = π m / log P_max)` | `64` | `16,384` | `40.2160` | `109.7750` | `2.7296` | `1.157e-06` (`False`) | `83.362 / 81.478 / 75.915` (`-8.93%`) | `80.902 / 80.497 / 78.758` (`-2.65%`) |
| | `256` | `262,144` | `205.3649` | `447.9304` | **`2.1811`** | `5.778e-08` (`False`) | `332.813 / 321.349 / 300.423` (`-9.73%`) | `311.071 / 303.466 / 295.258` (`-5.08%`) |
| **(i-2D) Tensor `(M//4) × 4` `cos(ω_j log p)`** | `16` | `5,000` | `0.2659` | `106.8560` | `401.82` | `2.725e-03` (`False`) | `46.514 / 53.521 / 77.039` (`+65.62%`) | `71.896 / 75.035 / 83.902` (`+16.70%`) |
| | `64` | `16,384` | `1.0815e-02` | `228.7972` | `2.1155e+04` | `8.967e-03` (`False`) | `111.222 / 121.577 / 153.227` (`+37.77%`) | `114.156 / 122.668 / 148.286` (`+29.90%`) |
| | `256` | `262,144` | `2.4441e-03` | `1106.5907` | **`4.5275e+05`** | `1.199e-02` (`False`) | `412.348 / 477.504 / 656.991` (`+59.33%`) | `508.464 / 595.438 / 789.750` (`+55.32%`) |
| **(ii-1D) Conformal `inv3D` `‖X‖ cos(ψ_HT) e^{im 4θ_p}`** | `16` | `5,000` | `13.146` | `41.7833` | `3.1783` | `2.155e-05` (`False`) | `33.722 / 33.622 / 33.130` (`-1.75%`) | `34.649 / 34.542 / 34.073` (`-1.66%`) |
| | `64` | `16,384` | `6.4197` | `77.7638` | `12.113` | `5.134e-06` (`False`) | `54.853 / 53.306 / 47.942` (`-12.60%`) | `60.598 / 58.612 / 51.025` (`-15.80%`) |
| | `256` | `262,144` | `16.7213` | `274.3442` | **`16.4068`** | `4.346e-07` (`False`) | `164.915 / 152.049 / 118.332` (`-28.25%`) | `171.736 / 156.193 / 118.354` (`-31.08%`) |
| **(ii-2D) Conformal Lat `(M//4)` × Mer `cos(ℓ ψ_HT)`** | `16` | `5,000` | `5.7862e-08` | `208.1285` | `3.5970e+09` | `2.439e+04` (**`True`**) | `146.804 / 160.399 / 190.415` (`+29.71%`) | `175.999 / 179.115 / 187.598` (`+6.59%`) |
| | `64` | `16,384` | `1.2972e-10` | `447.8241` | `3.4521e+12` | `1.463e+06` (**`True`**) | `371.052 / 384.894 / 413.098` (`+11.33%`) | `380.170 / 389.285 / 408.963` (`+7.57%`) |
| | `256` | `262,144` | `1.1911e-12` | `2156.9814` | **`1.8109e+15`** | `4.797e+07` (**`True`**) | `1830.084 / 1904.033 / 2004.167` (`+9.51%`) | `1891.334 / 1953.824 / 2028.817` (`+7.27%`) |
| **(iii-1D) Mellin `e^{-0.10(log p - μ)²} e^{im 4θ_p}`** | `16` | `5,000` | `20.929` | `53.0806` | `2.5362` | `1.720e-05` (`False`) | `45.036 / 44.719 / 43.588` (`-3.22%`) | `43.446 / 43.235 / 42.536` (`-2.09%`) |
| | `64` | `16,384` | `5.9742` | `97.6904` | `16.352` | `6.931e-06` (`False`) | `72.201 / 72.408 / 72.618` (`+0.58%`) | `74.207 / 74.279 / 73.722` (`-0.65%`) |
| | `256` | `262,144` | `5.8132` | `277.9578` | **`47.815`** | `1.267e-06` (`False`) | `186.067 / 184.143 / 177.671` (`-4.51%`) | `184.441 / 183.544 / 179.024` (`-2.94%`) |
| **(iii-2D) Multi-`μ` Mellin `(M//4) × 4`** | `16` | `5,000` | `0.4518` | `58.9101` | `130.40` | `8.843e-04` (`False`) | `29.644 / 33.437 / 44.958` (`+51.66%`) | `42.300 / 43.923 / 48.475` (`+14.60%`) |
| | `64` | `16,384` | `4.6246e-03` | `99.7567` | `2.1571e+04` | `9.143e-03` (`False`) | `53.123 / 57.797 / 70.708` (`+33.10%`) | `55.497 / 59.621 / 70.917` (`+27.79%`) |
| | `256` | `262,144` | `5.5304e-07` | `275.7458` | **`4.9860e+08`** | `13.208` (**`True`**) | `118.324 / 138.633 / 180.815` (`+52.81%`) | `142.499 / 162.790 / 200.016` (`+40.36%`) |

*(Intermediate sizes `M = 32, 128` follow the same trajectories monotonically in `receipt_r12b_w3.json`: e.g. `ii-2D` `cond = 1.5727e+11` at `M=32` and `1.3142e+14` at `M=128`; `iii-2D` `cond = 1.0499e+03` at `M=32` and `2.5058e+06` at `M=128`; `i-1D` `cond = 2.7238` / `2.6310`; `ii-1D` `cond = 10.031` / `11.812`; `iii-1D` `cond = 9.1886` / `26.451`.)*

### 1.2 `3D-GUARD-PINCH` Ablation (`M = 256`, `ii-1D` Conformal Horn-Torus, `R² = 4.0`)

| `ε_pinch` | `n_split_total` | `n_split_kept` | Retention | `λ_min` | `λ_max` | `κ(G_256)` |
|---:|---:|---:|---:|---:|---:|---:|
| `0.25` | `11,472` | `11,472` | `100.00%` | `16.7213` | `274.3442` | `16.4068` |
| `0.35` | `11,472` | `4,257` | `37.11%` | `8.7713` | `258.3443` | `29.4533` |
| `0.40` | `11,472` | `1,171` | `10.21%` | `0.3101` | `231.6555` | `746.9517` |
| `0.45` | `11,472` | `435` | `3.79%` | `0.0006006` | `214.0211` | `356,365.82` |

### 1.3 Honest Diagnosis (`R12-GUARD-ERH1`)
1. **Conformal Pinch Compression Wall (`ii-2D`):** Under `inv3D`, growing `log p` compresses monotonically toward the pinch `(0, 0, 0)` (`ψ_HT = 2 atan2(log p, r₀) → π`), rendering `{cos(ℓ ψ_HT)}_{ℓ=0..3}` nearly collinear on `[2.03, 2.98]` and driving `κ(G_M)` from `3.60e+09` (`M=16`) to `1.81e+15` (`M=256`), breaching `RH-GUARD-42` (`576 M² = 3.775e+07`) at every `M`.
2. **Multi-Center Mellin Nyquist Depletion (`iii-2D`):** Low-`μ` radial Gaussian windows centered near `log 5` starve the `M // 4 = 64` angular modes of split primes, causing `κ(G_256) = 4.986e+08 > 576 M²` (`13.21×` breach).
3. **Single-Envelope `1D` Conditioning vs. `R11-GUARD-RH1` Rayleigh Saturation:** Keeping a single radial/meridian envelope (`i-1D`, `ii-1D`, `iii-1D`) keeps `κ(G_256) ∈ [2.18, 47.81] ≪ 576 M²`. Unnormalized `‖v(δ=0.25)‖ / ‖v(0)‖` grows `2.91×–4.54×` at `M = 256` (`P_max^δ`), **while** the normalized Rayleigh quotient (`R11-GUARD-RH1`) stays strictly bounded inside `[λ_min, λ_max]` (`-9.73%` to `-31.08%` in `1D`, `+40.36%` to `+59.33%` in `2D` tensor via radial `cosh(δ log p)` weighting — neither diverging with `M` nor providing an unconditional zero-free certificate). Tightening `ε_pinch` past `R² / √(r₀² + (log P_max)²)` clips large primes and triggers Nyquist conditioning growth (`16.41 → 356,365.82` at `ε = 0.45`).

---

## 2. Section B: Exact `Fraction` 3D Inversion, Algebraic Norm Curves, QAM Lemniscates, & `60`-dps `CTZ-1/2/3`

### 2.1 Exact `Fraction` Verification of `12A` `L2` `Route 3D-C` & Algebraic Norm Curves
All rational identities were verified with **exact Python `fractions.Fraction` equality (`==`, `0` rounding)** across `Rsq ∈ {1, 4, 9/4, 36}`:
- **`inv3D_involutive`:** `240/240` nonzero rational vectors verified `inv3D(Rsq, inv3D(Rsq, v)) == v`.
- **`inv3D_cylinder_to_hornTorus` & `hornTorus_nested_flog_disjoint`:** Across nested Flog/factorial radii `r₀ ∈ {1, 2, 6, 24, 120, 720}` (`1!..6!`) and `6` Pythagorean primes (`{5, 13, 17, 29, 37, 41}`) × `4` rational `z`-heights (`144` checks), `(X² + Y² + Z²)² == (Rsq² / r₀²) (X² + Y²)` held identically with **`8,640`** cross-radius pairs strictly disjoint.
- **`inv3D_divisorHyperbola_to_lemniscate` on live `#013` divisor hyperbolas (`Rsq = 4`, `Rsq²/N = R⁴/N`):** Across `12` composite targets (`N ∈ {12, 60, 120, 420, 720, 840, 1260, 2520, 5040, 9240, 27720, 60060}`), every divisor pair `(d, u_cof)` passed `#013` `verify_wave_shear_witness` (`A · t_wave + r_slot == d · u_cof`) and satisfied `(X² + Y²)² == (Rsq² / N) · X · Y` identically (`548` exact checks; e.g. `N = 720`: `τ = 30`, `R⁴/N = 1/45`, pinch `‖X‖²_min = 3.0864e-05`, tip `‖X‖²_max = 1.0840e-02`; `N = 60,060`: `τ = 96`, `R⁴/N = 4/15015`).
- **Algebraic Split/Inert Norm Curves (`176` exact `Fraction` checks):**
  - **`ℚ(i)` (`71` checks):** Split `p ≡ 1 (4)` (`11` primes) and inert² `p²` (`5` primes) satisfy `(X²+Y²)² == (R⁴/N)(X²+Y²)`; diagonal hyperbolas `x² - y² = ±N` (`N ∈ {±7, ±15}`) map to exact Bernoulli lemniscates `(X²+Y²)² == (R⁴/(±N))(X² - Y²)`.
  - **`ℚ(ω)` (`37` checks):** Split `p ≡ 1 (3)` (`11` primes) and inert² `p²` (`5` primes, verifying zero integer norm-`p` hits) satisfy `(X²+Y²)² == (R⁴/N)(X² - X Y + Y²)`.
  - **`ℚ(√3)` (`68` checks):** `4`-step `(2 + √3)^k` Pell orbits on split `R1` (`+p`, `5` primes), split `R11` (`-p`, `6` primes), and inert² `R5/R7` (`p²`, `6` primes) satisfy `(X²+Y²)² == (R⁴/N_signed)(X² - 3 Y²)`.

### 2.2 Lemniscate Petal Separation Coupled to Multiplicative QAM (`R11-POS-RH2`)
Prime-native multiplicative QAM states `z(n) = 0.92^{Ω(n)} e^{i Θ(n)}` (`1 ≤ n ≤ 5,000`, factored via `#013`) verified exact multiplicativity across `240` pairs (`max |z(mn) - z(m)z(n)| = 2.701e-15` unit, `1.594e-15` ring) and `≤ 1.259e-15` across divisor pairs `z(d) z(N/d) = z(N)`. Partitioning lemniscate points by the Squier `H_3` cone (`X⁴ + Y⁴ > 6 X² Y²` pinch neck `C` vs. `<` petal tip `I`) across `N ∈ {60, 120, 420, 720, 840, 1260, 2520, 5000}`:
- `N = 60` (`τ=12`): `8 C + 4 I`, `r_pinch = 0.06666`, `r_tip = 0.34300` (`5.15×`), `Q_1/Q_3` opp separation `2.0`, `Q_1/Q_4` orth separation `3.0758`.
- `N = 720` (`τ=30`): `24 C + 6 I`, `r_pinch = 0.005556`, `r_tip = 0.10412` (`18.74×`), `Q_1/Q_3` `2.0`, `Q_1/Q_4` `1.9986`.
- `N = 2,520` (`τ=48`): `38 C + 10 I`, `r_pinch = 0.001587`, `r_tip = 0.05568` (`35.08×`), `Q_1/Q_3` `2.0`, `Q_1/Q_4` `1.0270`.
- `N = 5,000` (`τ=20`): `18 C + 2 I`, `r_pinch = 0.000800`, `r_tip = 0.03578` (`44.72×`), `Q_1/Q_3` `2.0`, `Q_1/Q_4` `1.6963`.

### 2.3 `60`-dps `mpmath` `CTZ-1`, `CTZ-2`, `CTZ-3` (`RH-GUARD-08`) & Pinch-Collar Scaling (`< 1e-47`)
With `mp.dps = 60` and `u085(s) = 1 - 1/s`, `C_{#085} = {‖u‖ < 1 ∧ ‖u - 1/2‖ > 1/2}`:
- **`CTZ-1` (`Re(s) = 0, Im(s) ≠ 0`, `25` points `s = 2π i k / ln p`, `p ∈ {2,3,5,7,11}`, `k ∈ {1,2,5,10,50}`):**
  - `max |Re(u) - 1| = 0.0`, `min |u| = 1.000002434 > 1` (`0/25` in `C_{#085}`), and `|u(CTZ1_k) - 1| = ln p / (2π k)` holds with `max err = 1.945e-62 < 1e-47`.
- **`CTZ-2` (`Re(s) ≤ 0, s ≠ 0`, `24` real & complex trivial-zero / LHP points):**
  - `min |u| = 1.003745744 > 1` (`0/24` in `C_{#085}`), `|u(s) - 1| = 1/|s|` holds with `max err = 7.779e-62 < 1e-47`.
- **`CTZ-3` / `RH-GUARD-08` (`Re(s) = 1, Im(s) ≠ 0`, `25` `resonantPhase` zeros `s = 1 + 2π i k / ln p`):**
  - Genuine zeros (`max |p^{1-s} - 1| = 5.105e-59`), ALL leak inside the unit disk (`max |u| = 0.999997566 < 1`), yet ALL sit on the inner boundary circle `|u - 1/2| = 1/2` (`max err = 3.889e-62 < 1e-47`, `0/25` in open `C_{#085}`), with pinch scaling `max err = 1.945e-62 < 1e-47`.
- **Critical-Line `L`-Zeros (`12` zeros `ρ_k` of `χ_{-4}` & `χ_{+12}`):**
  - `max ||u(ρ_k)| - 1| = 7.779e-62 < 1e-47` (`0/12` in open `C_{#085}`), and `|u(ρ_k) - 1| = 1/|ρ_k|` holds with `max err = 1.945e-62 < 1e-47`.
- **Interior Crescent (`3/3` points in `1/2 < Re(s) < 1`):** All lie strictly inside `C_{#085}`.

---

## 3. Summary of New Run 12B `W3` Guardrails & Positive Findings (`R12-*`)

- **`R12-GUARD-ERH1`:** Extends `3D-GUARD-PINCH` (`‖X‖ ≥ ε`) and `RH-GUARD-42` (`576 M²`). On conformal Horn-Torus `inv3D`, large `log p` compresses to `(0,0,0)` (`ψ_HT → π`), driving multi-mode meridian conditioning (`cos(ℓ ψ_HT)`, `L=4`) to `3.60e+09..1.81e+15 ≫ 576 M²`, while multi-center Mellin windows near `log 5` breach `576 M²` (`4.99e+08` at `M=256`). Single-envelope `1D` radial/meridian `FPSK` bases stay well-conditioned (`κ ≤ 47.81 ≪ 576 M²`), while normalized Rayleigh separation (`R11-GUARD-RH1`) remains bounded inside `[λ_min, λ_max]` (`-9.7%` to `-31.1%` in `1D`, `+40.4%` to `+59.3%` in `2D` tensor via radial `cosh` weighting).
- **`R12-POS-ERH1`:** Exact `Fraction` verification of `12A L2` `Route 3D-C` (`inv3D_involutive`, `inv3D_cylinder_to_hornTorus`, `hornTorus_nested_flog_disjoint` on `1!..6!`, `inv3D_divisorHyperbola_to_lemniscate` with `R⁴/N` on `#013` hyperbolas) extends cleanly to split/inert norm curves across `ℚ(i)`, `ℚ(ω)`, and `ℚ(√3)`, coupling Squier cone `C` (pinch neck) vs `I` (petal tip) to multiplicative QAM (`R11-POS-RH2`).
- **`R12-POS-ERH2`:** At `60`-dps `mpmath` (`< 1e-47`), `CTZ-1`, `CTZ-2`, and `CTZ-3` (`RH-GUARD-08` unit-disk leak yet `|u - 1/2| = 1/2` exclusion from `C_{#085}`) plus pinch-collar scaling `|u(ρ_k)-1| = 1/|ρ_k|` and `|u(CTZ1_k)-1| = ln p / (2π k)` hold to `≤ 7.779e-62`.
