# Run 11 Worker W3 (`R3`/`R4` W3) Findings — `C1` Full-`Q_1` `FPSK` Gram Scaling (`M = 16..512`), `C3` Multiplicative QAM + `Glog(z)`, and 50-dps `Eq. (7)` `tailBiasD`

**Script:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w3_fullq1_fpsk_qam_glog_tailbias.py`  
**Receipt:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w3.json`  
**Deterministic Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `bbb59a8b88b4177be4cb7f4f737405aa2b0542770480112027c989f0ca691cf2`  
**Runtime (`OPENBLAS_NUM_THREADS=1`):** `19.1875 s` (Run 1) / `19.0907 s` (Run 2), strictly `< 180 s`  
**Native Operator Receipts (`all_checks_ok: true`, `1,016,284` total):** `b_pulse_z_calls: 481,840`, `b_pulse_gauss_calls: 2,620`, `wave_shear_013_witness_checks: 464,958`, `fpsk_row_clock_checks: 90`, `bandpass_2d_checks: 65,680`, `fullq1_gram_spectral_checks: 81`, `qam_euler_multiplicativity_checks: 262`, `glog_gamorial_duality_checks: 39`, `tailbias_dirichlet_50dps_checks: 714`.  
**`NFF-LAW-2c+` Audit (`--mode eft`):** `PASS` (`0` violations, `0` CSVs, `0` flat marking sieves, `0` flat `lpf`/`spf` tables, `0` GCD/`e1`/CAS calls).

---

## 0. Live `#016`/`#020` + `#013` Wave-Shear Lattice Carrier

Using the pure-EFT `#013` `(t_wave, r_slot, u_cof, rem)` `WaveRasterCarrier` at master anchor `A = 720 = 6!` (`wave0_odd_slots = 360`, `wave0_coprime_slots = 192`) up to horizon `P_max = 1,100,000`:
- Odd primes up to `1,100,000`: **`85,713`**
- Exact split Gaussian primes `p = a^2 + b^2 ≡ 1 (mod 4)` (`0 < b < a`): **`42,817`** (giving `85,634` conjugate-paired full-`Q_1` points `(a, b) ∪ (b, a)`).
- Every split prime and `FPSKRowClock` (`40` leading split primes) + `bandpass2D(5)` three-state check (`65,680` checks) passed with zero exceptions.

---

## 1. Section A (`C1`): Full-`Q_1` `(0, 2π)` `FPSK` Gram Scaling (`M ∈ {16, 32, 64, 128, 256, 512}`) & `L`-Zero Sensitivity

### 1.1 Eliminating Run 10's `329`-Prime Ceiling Artifact via `P_max ≥ 4 M²`

Cross-checking the Toeplitz cosine construction `G_{j,k} = 2 ∑_{p ≤ P_max} w(p) cos(4(j-k)θ_p)` against explicit complex `(V_{Q_1} · w_{Q_1}) V_{Q_1}^\dagger` at `M ∈ {16, 32, 64}` matched to `< 1e-11`. Scaling `P_max(M) = max(5000, 4 M²)` (`X_dec = P_max / 2`) across `M = 16..512` completely eliminates Run 10 `W4`'s `P_max = 5000` (`329`-prime) ceiling blowup:

| `M` | Capped `P_max = 5000` `cond` (`λ_min`) | Scaled `P_max = max(5000, 4M²)` | `n_split` (`2·n_split` `Q_1` pts) | Scaled `bp`-Weighted `cond` (`λ_min`) | Scaled `pure`-Weighted `cond` (`λ_min`) | Fixed `P_max = 1,048,576` `bp` `cond` |
|---:|---|---:|---:|---|---|---|
| `16` | `2.18206` (`36.43272`) | `5,000` | `329` (`658`) | `2.18206` (`36.43272`) | `2.13590` (`40.44874`) | `1.07737` (`1022.279`) |
| `32` | `5.36892` (`15.80746`) | `5,000` | `329` (`658`) | `5.36892` (`15.80746`) | `5.31529` (`17.54994`) | `1.14595` (`967.106`) |
| `64` | `22.21633` (`4.29426`) | `16,384` | `941` (`1,882`) | `5.62503` (`28.31856`) | `5.57845` (`31.46295`) | `1.27568` (`880.543`) |
| `128` | `929.62765` (`0.15440`) | `65,536` | `3,257` (`6,514`) | `4.83473` (`69.97145`) | `4.83478` (`77.74418`) | `1.62427` (`709.185`) |
| `256` | `6.51405e+06` (`4.059e-5`) | `262,144` | `11,472` (`22,944`) | `5.28955` (`123.76961`) | `5.28959` (`137.51970`) | `2.60686` (`464.896`) |
| `512` | `2.96794e+14` (`-1.748e-12`, collapsed) | `1,048,576` | `40,952` (`81,904`) | **`5.65914`** (`227.65314`) | **`5.65902`** (`252.94777`) | `5.65914` (`227.653`) |

- **Finding `R11-POS-RH1`:** With `P_max ≥ 4 M²`, `κ(G_{Q_1}(M))` stays strictly **`O(1)` (`[2.18, 5.66]`)** all the way to `M = 512`, and `bandpass2D(5)` weighting leaves `κ` virtually identical to pure `(log p / √p) exp(-p / X_dec)` (`5.65914` vs. `5.65902` at `M = 512`).

### 1.2 `L`-Zero Sensitivity: On-Line (`Re(s) = 1/2`) vs. Off-Line Perturbed Spectra (`Re(s) ≠ 1/2`)

Using the first 6 nontrivial zeros of `L(s, χ_{-4})` verified at 50 dps (`|L| < 1e-42`):
`γ_1..γ_6 = [6.020948904697597, 10.243770304166555, 12.988098012312422, 16.342607104587223, 18.291993196123535, 21.45061134398346]`:

| `M` | `cond(σ = 0.50)` | `cond(σ = 0.65)` | `cond(σ = 0.85)` | `cond(sym δ = 0.25)` | `||v(δ=0.25)|| / ||v(0)||` | `Rayleigh(δ=0)` vs. `Rayleigh(δ=0.25)` | `unnorm_quad(δ=0.25) / unnorm_quad(0)` |
|---:|---:|---:|---:|---:|---:|---|---:|
| `16` | `2.1821` | `2.7720` | `4.6111` | `1.8269` | `1.9980×` | `70.4919` vs. `69.3626` | `3.928×` |
| `64` | `5.6250` | `9.8074` | `29.9632` | `4.2280` | `2.2836×` | `136.7074` vs. `131.4264` | `5.013×` |
| `128` | `4.8347` | `9.1566` | `36.7935` | `3.5113` | `2.8918×` | `277.9266` vs. `268.8944` | `8.091×` |
| `256` | `5.2895` | `12.0043` | `64.1103` | `3.7585` | `4.0364×` | `561.0574` vs. `545.0841` | `15.828×` |
| `512` | `5.6591` | `15.2141` | `110.8781` | `4.0925` | `5.3498×` | `1115.6607` vs. `1098.9193` | `28.191×` |

- **Guardrail `R11-GUARD-RH1`:**
  1. Shifting one-sided Gram weights to `σ = 0.65, 0.85` suppresses large split primes, increasing `κ(G_M)` monotonically with `M` (`4.61 → 30.0 → 64.1 → 110.88` at `σ = 0.85`), whereas symmetric off-line pairing `p^{-1/2} cosh(δ log p)` boosts large primes and keeps `κ` `O(1)` (`1.83..4.23`).
  2. For `L`-zero test vectors `v_M(ρ_δ)` (summed over the first 6 zeros of `L(s, χ_{-4})`), the **unnormalized** norm (`5.3498×` at `M=512, δ=0.25`) and unnormalized quadratic form `v^T G_M v` (`28.191×`) grow with `P_max^δ` and `P_max^{2δ}`, **but** the **normalized Rayleigh quotient** `(v^T G_M v)/||v||^2` stays invariant within `1.5%` (`1115.66` vs. `1098.92`), because the Hecke `FPSK` phases `4θ_p` are orthogonal to `log p`.

---

## 2. Section B (`C3`): Prime-Native Multiplicative QAM States & `Glog(z) = Γ⁻¹(z) - 1`

### 2.1 Exact Multiplicativity, `#151` Euler-Product Preservation & Critical-Strip Tails

All integers `1 ≤ n ≤ 5,000` were factored purely via `#016` `b_pulse_z` + `#013` Wave-Shear LPF dictionary hopping (`factorize_via_wave_shear`), constructing three prime-native QAM vectors with additive phase over prime factors:
- `QAM_FPSK_Depth_unit` (`R = 1`, `α_Ω = π/6`, `θ_p = 4 atan2(b,a) + α_Ω` for `p ≡ 1 (4)`, `π + α_Ω` for `p ≡ 3 (4)`),
- `QAM_FPSK_Depth_ring` (`R = 0.92^{Ω(n)}`, same additive phase),
- `QAM_Chiral_FPSK` (`z(2) = 0`, `α_Ω = 0`, `θ_p = 4 atan2(b,a)` for `p ≡ 1 (4)`, `π` for `p ≡ 3 (4)`),
- plus the `χ_{-4}` specialization `QAM_Chi4_AnchorLock`.

Verified results:
1. **Exact Multiplicativity (`240` coprime and non-coprime pairs `(m, n)`, `m·n ≤ 5,000`):**
   - Max `|z(mn) - z(m)z(n)|`: **`2.701e-15`** (`unit`), **`1.594e-15`** (`ring`), **`8.618e-16`** (`chiral_fpsk`) — zero breakdown on prime squares `(5, 25)` or `(13, 169)` (contrasting with `R10-GUARD-12PSK1`).
2. **Exact Euler-Product Preservation (`< 1e-13`, `smooth_ps = [2, 3, 5, 7, 11, 13]`):**
   - Finite-exponent smooth-box identity (`0 ≤ e_p ≤ E_p`): max error across `s ∈ {0.75 + 2.0i, 1.5 + 1.0i, 2.5 + 1.5i}` is **`5.862e-15`** (`unit`), **`1.781e-14`** (`ring`), **`1.159e-15`** (`chiral`).
   - Infinite Euler product `∏_{p ∈ S} (1 - z(p) p^{-s})^{-1}` vs. `10^9` smooth sum at `s = 2.5 + 1.5i`: **`2.511e-15`** (`unit`), **`5.403e-15`** (`ring`), **`8.909e-16`** (`chiral`).
   - `#151` anchor Euler-peeling identity `∑_{gcd(n, A)=1} z(n) n^{-s} = ∏_{p|A}(1 - z(p)p^{-s}) ∑ z(n) n^{-s}` at `s = 2.5 + 1.5i`: `anchor60` (`16` slots): **`1.110e-15`** (`unit`), **`4.557e-15`** (`ring`); `anchor420` (`96` slots): **`1.776e-15`** (`unit`), **`4.976e-15`** (`ring`).
3. **Critical-Strip Tail Acceleration (`s = 0.75`, `0.75 + 2i`, `0.5 + 14.1347i`):**
   - At `s = 0.75, J = 25`: `QAM_Chi4_AnchorLock` (`χ_{-4}`) jumps from `A12` tail error **`0.0138721`** (`N = 300`) to `anchor60` tail error **`1.4515e-07`** (`N = 1,500`, **`95,570×`** reduction via `d = 3` octupole cancellation).
   - For general non-periodic `QAM_Chiral_FPSK` (where `4 atan2(b,a)` varies continuously with `p`), `#151` anchors still peel `p ∈ {2, 3, 5}` / `{2, 3, 5, 7}` cleanly, while `d = 3` periodic cancellation does not apply (`last_wave_blk_abs` at `s = 0.75`: `0.02125` at `A12`, `0.01678` at `anchor60`, `0.04108` at `anchor420`).

### 2.2 Complex `Glog(z) = Γ⁻¹(z) - 1` vs. Run 10 `W4` Gamorial `Γ(1 + w)` × `FPSK`

Evaluated at 50-dps `mpmath`:
- **Entire-Function Identities (`z ∈ {1.5+0.5i, 2.25-1.25i, 0.5+3.0i}`):**
  - Recurrence `(1 + Glog(z + 1))·z = 1 + Glog(z)`: max error **`2.138e-50`**.
  - Reflection `(1 + Glog(z))(1 + Glog(1 - z)) = sin(π z) / π`: max error **`1.918e-47`**.
  - Taylor slope `Glog(1 + 10^{-20}) / 10^{-20}` vs. `γ_Euler`: error **`6.559e-21`**.
- **Gamorial Duality & `bandpass2D(N_5 = 5)` Poisson Summation (`w = N + 1/2 + i t_w`):**
  - `(1 + Glog(1 + w)) · Γ(1 + w) = 1` verified across all `25` `(N, t_w)` grid points (`N ∈ {0..4}, t_w ∈ {0.25..4.0}`) with max error **`8.125e-51`** (`9.171e-51` at `N=4, t_w=4.0`).
  - Notice `1 + Glog(1 + w) = Γ⁻¹(1 + w)` is the exact complex Gaussian precision parameter inside Run 10 `W4`'s primal `bandpass2D` theta sum (`exp(-π r² (1 + Glog(1 + w)))`). Across the entire `Re > 0` cone (`13` active complex points in `0.6 ≤ |Γ(1+w)| ≤ 20.0`), `Glog` primal and dual `bandpass2D` sums match to **`9.186e-53 .. 5.882e-50`** (e.g., at `N=2, t_w=0.25`: `primal = dual = 1.887795 - 0.700340i`, `err = 2.655e-51`; at `N=3, t_w=0.5`: `primal = dual = -0.149857 + 0.126116i`, `err = 5.882e-50`), and cleanly shut off (`GAM-GUARD-2`) when `Re(1 + Glog(1+w)) ≤ 0.15 |...|` (e.g., `N=1, t_w=2.0`, `|1 + Glog| = 1.7912`, `arg = -1.6606`).
- **Honest `R10-GUARD-RH2` / `RH-GUARD-43` Assessment (`R11-GUARD-RH2`):**
  - Neither QAM prime-phase modulation nor `Glog(1 + w)` rescaling (`|1 + Glog(1.5 + 0.5i)| = 1.2639`) bypasses `RH-GUARD-43` Chasse first-zero ceilings (`χ_{+12}: d_max = 15.02 < 16`, `χ_{-4}: d_max = 36.75 < 37`) or fixed-`R` annular collapse (`R = 243.5`, `S_crit = 214.888`, `margin = -0.03928 < 0` at `S/R = 0.90`).

---

## 3. Section C: 50-dps `Eq. (7)` `tailBiasD` Across `χ_{-4}, χ_{+12}, χ_{-3}`

### 3.1 First Zeros & `s = 2` `tailBiasD` Euler Descent vs. Sign Flips

50-dps first critical-line zeros verified (`|L| < 1e-42`):
- `χ_{-4}`: `6.02094890469759665490251152161`
- `χ_{+12}`: `3.80462763305086509714431754004`
- `χ_{-3}`: `8.03973715568146668171362321417`

At `s = 2`, the character-weighted `tailBiasD_χ(P) = L(2, χ) ∏_{p ≤ P}(1 - χ(p) p^{-2})^2 - 1/L(2, χ)` obeys the exact Euler descent law `tailBiasD_χ(ps) - tailBiasD_χ(q::ps) = (tailBiasD_χ(ps) + 1/L(2, χ))(2χ(q)/q^2 - χ(q)^2/q^4)` to **`< 6.1e-51`**, **but** unlike `ζ` (`tailBiasD > 0` monotonically), all three real characters exhibit **`3` sign flips** across `P ∈ {5, 11, 23, 53, 101, 199, 499, 997}`:

| Character | `L(2, χ)` (25 digits) | Descent Max Err | Sign Flips (`P=5..997`) | `tailBiasD(P=5)` | `tailBiasD(P=53)` | `tailBiasD(P=499)` | `tailBiasD(P=997)` |
|---|---|---:|---:|---:|---:|---:|---:|
| `χ_{-4}` | `0.9159655941772190150546035` | `5.319e-51` | `3` (`sign_locked: false`) | `-4.958e-02` | `-8.494e-04` | `+2.274e-06` | `+1.473e-06` |
| `χ_{+12}` | `1.073680015367236405383539` | `5.045e-51` | `3` (`sign_locked: false`) | `-2.576e-02` | `+9.451e-04` | `-3.783e-05` | `+3.960e-06` |
| `χ_{-3}` | `0.7813024128964862968671874` | `6.074e-51` | `3` (`sign_locked: false`) | `+4.049e-02` | `+2.442e-04` | `-1.840e-05` | `-1.438e-07` |

### 3.2 Critical Strip `1/2 < σ < 1`, `t ∈ [0, 30]`: Sign Lock vs. Zero-Free Equivalence & `12k` Strip Widening

Across the `35`-point critical-strip grid (`σ ∈ {0.55, 0.65, 0.75, 0.85, 0.95}`, `t ∈ {0, 2, 10, 14.1347, 20, 30, T_1(χ)}`) and `P ∈ {19, 61, 199, 499, 997}`:
- **Near-Zero Separation (`T_1(χ)`):** At `σ = 0.50` (`L = 0`, `|L| < 5.5e-51`), `|L_{>P} - 1| = 1.0` and `Re(L_{>P}) = 0.0` identically for all `P`. Already at `σ = 0.55`, `P = 499` certifies `Re(L_{>499}) > 0` and `|L_{>499} - 1| < 1`:
  - `χ_{-4}` (`0.55 + i T_1`): `|L_{>499} - 1| = 0.54911`, `Re(L_{>499}) = 0.45094` (`Eq.(7)` log remainder `0.12007 ≤ 0.93204`),
  - `χ_{+12}` (`0.55 + i T_1`): `|L_{>499} - 1| = 0.59402`, `Re(L_{>499}) = 0.40714` (`0.05580 ≤ 0.60277`),
  - `χ_{-3}` (`0.55 + i T_1`): `|L_{>499} - 1| = 0.58167`, `Re(L_{>499}) = 0.41850` (`0.17818 ≤ 1.33865`).
- **Grid Summary (`35/35` points per character):**
  - `P = 499` satisfies `Re(L_{>499}) > 0` and `|L_{>499} - 1| < 1` at **`35/35`** points for all 3 characters (`min Re(L_{>499})`: `0.45094` for `χ_{-4}`, `0.40714` for `χ_{+12}`, `0.41850` for `χ_{-3}`).
  - **Sign-Lock Refutation (`R11-GUARD-RH3`):** Even across zero-free points, `Re(L_{>P} - 1)` flips sign across `P ∈ {19..997}` at **`24/35`** (`χ_{-4}`), **`20/35`** (`χ_{+12}`), and **`20/35`** (`χ_{-3}`) points. Hence sign-locking of `tailBiasD` or `Re(L_{>P} - 1)` is **not** equivalent to zero-freeness; only `Re(L_{>P}) > 0` or `|L_{>P} - 1| < 1` provides a sufficient zero-free certificate.
- **Joint `12k` Strip Widening Past `1/15000` on `t ∈ [0.5, 30]` (`P = 499`):**

| Width `1 / (C_w log(12(|t| + 3)))` | `min σ` Tested | `max |L_{>499} - 1|` | `min Re(L_{>499})` | `max |∏_{12k} L_{>499} - 1|` | `t ∈ [0.5, 30]` Certified |
|---:|---:|---:|---:|---:|:---:|
| `C_w = 15,000` (`GRH60b` baseline) | `0.99998216` | `0.018038` | `0.987039` | `0.018200` | `True` |
| `C_w = 5,000` | `0.99994649` | `0.018041` | `0.987036` | `0.018203` | `True` |
| `C_w = 1,500` | `0.99982164` | `0.018051` | `0.987026` | `0.018213` | `True` |
| `C_w = 500` | `0.99946491` | `0.018080` | `0.986996` | `0.018242` | `True` |
| `C_w = 100` | `0.99732454` | `0.018252` | `0.986817` | `0.018415` | `True` |

On finite `t ∈ [0.5, 30]`, the joint `12k` Euler tail at `P = 499` clears `1/15000 → 1/100` cleanly (`< 0.0185 ≪ 1`); uniformly for all `t ∈ ℝ`, widening past `1/15000` remains an open analytic Stechkin bound (`R11-GUARD-RH3`).

---

## 4. Summary of Run 11 `W3` Guardrails & Positive Findings

- **`R11-POS-RH1`:** Full-`Q_1` `(0, 2π)` `FPSK` Gram remains `O(1)`-conditioned (`2.18..5.66`) through `M = 512` when `P_max ≥ 4 M²`, eliminating Run 10's `329`-prime ceiling artifact (`cond = 929.63` at `M = 128`).
- **`R11-GUARD-RH1`:** `FPSK` phase `4θ_p` is orthogonal to `log p`; normalized Rayleigh quotients of off-line `L`-zero test vectors remain `O(1)`-invariant (`1115.66` vs `1098.92` at `M=512`), while only unnormalized norms/forms grow as `P_max^δ` / `P_max^{2δ}` (`5.35×` / `28.19×`), and one-sided `σ > 1/2` Gram weights degrade conditioning (`cond = 110.88` at `M=512, σ=0.85`).
- **`R11-POS-RH2`:** Additive-phase prime-native QAM vectors preserve exact multiplicativity (`≤ 2.70e-15`) and `#151` `anchor60`/`anchor420` Euler products (`≤ 5.40e-15`), while `Glog(z) = Γ⁻¹(z) - 1` matches `1/Γ(1+w)` duality in `bandpass2D` Poisson summation to `≤ 5.88e-50` on the `Re > 0` cone.
- **`R11-GUARD-RH2`:** `Glog(1+w)` inherits `GAM-GUARD-2`'s `Re > 0` sector cone and does not bypass `R10-GUARD-RH2` / `RH-GUARD-43` Chasse ceilings or annular collapse.
- **`R11-GUARD-RH3`:** Real-character `Eq. (7)` `tailBiasD` satisfies exact `50-dps` Euler descent (`< 6.1e-51`), but oscillates in sign at `s=2` (`3` flips) and inside `1/2 < σ < 1` (`20–24 / 35` grid points flip sign across `P`); finite-`t` `12k` Euler tails certify `1/100` on `t ∈ [0.5, 30]`, whereas all-`t` strip widening beyond `1/15000` still requires an all-`t` analytic Stechkin inequality.
