# Run 10 Worker W4 (`R4`) Findings — Integer-Plücker `M9` One-Level Density Bridge, Uncapped `I×I / C×C` Decomposition, Complex Non-Integer Gamorial `Γ(1+w) × FPSK` & Silo-A × Silo-B `C1/C2` Stress Tests

**Script:** `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w4_plucker_m9_gamorial_siloab.py`  
**Receipt:** `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/receipt_r10_w4.json`  
**Deterministic `"results"` SHA-256:** `70d075515c951f1d34436fb46a4ab8270e9928a9935dc7d3e7948eb2f2e313a7`  
**Runtime:** `26.22 s` (Run 1) / `25.72 s` (Run 2), strictly `< 180 s` (`OPENBLAS_NUM_THREADS=1`)  
**Total Native Operator Checks (`all_checks_ok: true`):** `245,190` (`b_pulse_z`: `64,881`, `b_pulse_gauss`: `12,201`, `#013` live wave-shear checks: `145,023`, `FPSKRowClock`: `90`, `bandpass2D`: `22,863`, Plücker/`M9`: `54`, `#085` crescent: `29`, Gamorial/`Model-B`: `28`, Silo-A×B `C1/C2`: `21`).

---

## 1. Integer-Plücker `M9` One-Level Density Bridge & Uncapped `I×I / C×C` Decomposition

### 1.1 Uncapped `K ∈ {20, 30, 50, 80}` Plücker Band Concentration (`K² det² ≤ 4 p q`)
Using the `#013` `(t_wave, r_slot, u_cof, rem)` prefix-to-tail `WaveRasterCarrier` at master anchor `A = 720 = 6!` up to `p_max = 350,000` (`29,977` odd primes, `14,915` split primes `p ≡ 1 (mod 4)`), every `(K, α)` pair with `K ∈ {20, 30, 50, 80}` and `α ∈ {0.60, 0.80, 1.00, 1.15, 1.30, 1.45}` satisfies `cutoff = ⌊K^{2α}⌋ ≤ 330,339 < 350,000` (**zero capping artifacts**).

- **Exact Astra Baseline Reproduction (`K = 30, α = 1.30`):** `cutoff = 6926`, `438` split primes, `15,775 / 95,703` pairs in the integer Plücker band `K² (a_i b_j - a_j b_i)² ≤ 4 p_i p_j`, `signed_share = 1.01049`, `abs_share = 0.92391` (matching `review.json` to full precision).
- **Geometric Equivalence:** Since `det = a_i b_j - a_j b_i = √(p_i p_j) sin(θ_j - θ_i)`, the integer Plücker band `K² det² ≤ 4 p_i p_j` is identically the difference-angle resonance band `|sin((φ_j - φ_i)/4)| ≤ 2/K` (`|φ_j - φ_i| ≲ 8/K ≈ 2.55 π / K`, `φ_p = 4 atan2(b, a)`).
- **Uncapped Scaling Across `K` (`α ≥ 1.0`):**

| `K` | `α` | `cutoff` (`K^{2α}`) | Split Primes | Plücker Pairs / Total | Signed Share | Abs Share | `|II| / |CC|` (Net Mag) | `II / CC` (Abs Pair Sum) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `20` | `1.00` | `399` | `37` | `161 / 666` | `1.08604` | `0.87867` | `0.816×` | `1.094×` |
| `20` | `1.45` | `5,929` | `381` | `17,468 / 72,390` | `1.02351` | `0.94046` | `4.382×` | `1.113×` |
| `30` | `1.00` | `900` | `74` | `435 / 2,701` | `1.10219` | `0.88069` | `3.244×` | `1.150×` |
| `30` | `1.30` | `6,926` | `438` | `15,775 / 95,703` | `1.01049` | `0.92391` | `2.852×` | `1.112×` |
| `30` | `1.45` | `19,215` | `1,080` | `95,031 / 582,660` | `0.98303` | `0.93244` | `3.356×` | `1.094×` |
| `50` | `1.00` | `2,499` | `180` | `1,582 / 16,110` | `1.00984` | `0.93306` | `1.608×` | `1.137×` |
| `50` | `1.45` | `84,530` | `4,105` | `838,862 / 8,423,460` | `0.93477` | `0.93433` | `1.437×` | `1.063×` |
| `80` | `1.00` | `6,399` | `409` | `5,200 / 83,436` | `0.97653` | `0.91102` | `1.327×` | `1.160×` |
| `80` | `1.30` | `88,722` | `4,284` | `575,252 / 9,174,186` | `0.89864` | `0.92599` | `1.356×` | `1.076×` |
| `80` | `1.45` | `330,339` | `14,179` | `6,307,760 / 100,514,931` | `0.79621` | `0.92940` | `1.421×` | `1.054×` |

**Key Observation:** While the **absolute share** in the Plücker band holds tightly at `91%–94%` across all `K ∈ {20..80}` (`α ≥ 1`), the **signed share** at `α = 1.45` decreases monotonically as `K` increases (`1.0235 → 0.9830 → 0.9348 → 0.7962` for `K = 20 → 30 → 50 → 80`) because the out-of-band `O(1/K)` cross-prime tail contributes slightly more net negative sign cancellation as the number of pairs grows to `10^8`.

### 1.2 Dyadic-Band `I×I` vs. `C×C` Decomposition: Explaining the `~3.35×` Magnitude Ratio
Partitioning `C = {a⁴ + b⁴ > 6 a² b²}` (`φ ∈ (0, π/2)`) and `I = ¬C` (`φ ∈ (π/2, π)`):
1. **No Raw Pair-Weight Asymmetry:** Across ALL `K ∈ {20..80}` (`α ≥ 1.0`), the **absolute** pair magnitude ratio `|II|_abs / |CC|_abs` is only **`1.054×–1.160×`** (near parity).
2. **Finite-`K` Small-Prime Sign Cancellation (`p < 1024`) Drives the `3.356×` Net Ratio at `K = 30`:**
   - At `K = 30, α = 1.30`: `II_diff = -0.024557`, `II_sum = -0.001347` (`II_signed = -0.025904`) vs. `CC_diff = -0.009011`, `CC_sum = -0.000072` (`CC_signed = -0.009083`).
   - In `C × C`, the lowest dyadic bands (`[16, 31]`: `+0.000102`, `[128, 255]`: `+0.000905`) carry **positive** difference-angle coherence that partially cancels `[32, 63]` (`-0.002494`), whereas in `I × I` the `[64, 127]` (`-0.005244`) and `[128, 255]` (`-0.003835`) bands align with negative Hann sidelobes.
   - Simultaneously, `|II_sum|` is **`18.7×`** larger than `|CC_sum|` at `K = 30, α = 1.30` because `I`'s boundary gap at `φ = π` (`sin(π/4 - θ) = (a-b)/√(2p) ≥ 1/√(2p)`) is `√2×` narrower than `C`'s gap at `φ = 0` (`sin θ = b/√p ≥ 1/√p`), placing small-prime `φ_p + φ_q` pairs closer to `2π - 3π/K` (negative Hann sidelobe).
   - **Asymptotic Decay of the `3.35×` Ratio:** As `K` increases (`30 → 50 → 80`) and the Hann sidelobe width `π/K` shrinks past small-prime angular gaps, `|II| / |CC|` drops sharply from **`3.356×` (`K=30`)** to **`1.437×` (`K=50`)** and **`1.421×` (`K=80`)** at `α = 1.45`.

### 1.3 Exact `M9` One-Level Density Channel `C.splitOffDiagHann(K, α)` vs. Quadratic Variance (`R10-GUARD-KS1`)
Testing `BeyondWaxmanFPSKRestorationContract` (`KatzSarnakGRH8SymplecticFamilyBridge.lean:482–502`, `Matched2DThetaWaxmanBeyondOneBridge.lean:47–195`) at canonical scale `X_can = exp(α L_avg)` (`X_α = π exp(α L_avg)`), Waxman Fejér weights `w_sp = max(0, 1 - (log p / L_avg)/α)`, across `K ∈ {20, 30, 50, 80, 150}`:

| `K` | `α` | `α_thresh` (`R6-GUARD-KS2`) | `n_req` | `C.splitOffDiagHann` (1-level) | `M9` Target `(α-1)²/(2α)` | `total_1level` | `USp` Target | Waxman `offdiag` Plücker Abs Share |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `30` | `1.00` | `1.426` | `64` | `+0.00016` | `0.00000` | `0.67914` | `0.50000` | `0.2763` |
| `30` | `1.45` | `1.426` | `405` | `+0.00935` | `0.06983` | `0.42560` | `0.34483` | `0.8819` |
| `80` | `1.00` | `1.317` | `392` | `+0.00003` | `0.00000` | `0.59838` | `0.50000` | `0.8831` |
| `80` | `1.30` | `1.317` | `2,344` | `+0.00180` | `0.03462` | `0.43328` | `0.38462` | `0.9118` |
| `80` | `1.45` | `1.317` | `5,737` | `+0.01390` | `0.06983` | `0.36296` | `0.34483` | `0.9181` |
| `150` | `1.00` | `1.270` | `1,317` | `-0.00012` | `0.00000` | `0.57032` | `0.50000` | `0.8739` |
| `150` | `1.30` | `1.270` | `11,344` | `+0.00248` | `0.03462` | `0.40859` | `0.38462` | `0.9141` |
| `150` | `1.45` | `1.270` | `33,311` | `+0.02477` | `0.06983` | `0.34900` | `0.34483` | `0.9219` |

- **Guardrail `R10-GUARD-KS1` (Decoupling of Plücker Pair Localization from `M9` 1-Level Limit):**
  1. The Plücker concentration (`88%–94%` abs share, `~80%–109%` signed share) measures off-diagonal localization `|φ_i - φ_j| ≲ 8/K` in the **quadratic 2nd-moment** `E_Hann[(S_split)²] - Diag` across **both** `α ≤ 1` (`0.8831` at `K=80, α=1.0`) and `α > 1` (`0.9181` at `K=80, α=1.45`).
  2. By contrast, `M9`'s `C.splitOffDiagHann(K, α)` is the **linear** 1-level split-prime sum `∑ c_p^{Wax} hannAvg(K, 4θ_p)`, which only activates above `R6-GUARD-KS2`'s finite-`K` Poisson threshold `α_thresh = 2 log(2K/π)/L_avg` (`1.270` at `K=150`) and reaches only `0.02477 / 0.06983 = 35.5%` of `(α-1)²/(2α)` at `K=150, α=1.45`. Plücker concentration does **not** by itself transfer to `(α-1)²/(2α)` without narrow-sector (`4θ_p ≲ π/K`) linear-sum phase cancellation.

---

## 2. Complex Non-Integer Gamorial `Γ(1+w)` × `FPSK` × `bandpass2D` & `#085` Stitching

1. **`#085` Crescent/Ovoid Geometry (`mpmath` 50-dps):**
   - Verified `|1 - 1/s|² - 1 = (1 - 2 Re(s))/|s|²` and `|u - 1/2|² - 1/4 = (1 - Re(s))/|s|² = (1 - Re(s)) |1 - u|²` across `σ ∈ {0.25, 0.5, 0.75, 0.9, 1.0, 1.5}` and `t ∈ {0.5, 2.0, 14.134725}` to `< 1e-45`, confirming exact bijective equivalence `1/2 < Re(s) < 1 ↔ |u| < 1 ∧ |u - 1/2| > 1/2`.
   - Verified `kRootTowerGridLift` (`k=1`: `1/(1 + h₉₀(t, r)) = 1/2 + i r/(2t)`) and `bangZeroCircleSwitch` `J_R(z) = -R²/z` (`+d ↔ -u`, fixed poles `±i R`) to `< 1e-46`.
2. **Complex Non-Integer Gamorial `A(w) = Γ(1+w)` × `FPSK` × `bandpass2D` (`π = (2, 1), N_π = 5`):**
   - Evaluated across `w = N + 1/2 + i t_w` for `N ∈ {0, 1, 2, 3, 4}` and `t_w ∈ {0.25, 0.5, 1.0, 2.0, 4.0}`, verifying `A(w+1) = (1+w)A(w)` and `offsetTransport` to `< 1e-44`, and Stirling envelope `|A(w)| / exp(log|Γ|_Stirling) ∈ [1.0135, 1.0549]`.
   - Using `X_env(w) = π |Γ(1 + w)|` on the `[-85, 85]²` `bandpass2D` grid, primal lattice sums match exact Poisson dual sums across `18` orders of magnitude: e.g., at `N=1, t_w=1.0` (`X_env = 3.2964`), `primal = dual = 1.875040` (`rel_err = 1.43e-51`, `asym_L = 1.871293`); at `N=3, t_w=0.25` (`X_env = 36.2594`), `primal = dual = asym_L = 1.850062e-08` (`rel_err = 5.03e-43`); at `N=4, t_w=0.25` (`X_env = 163.4189`), `primal = dual = asym_L = 1.668709e-42` (`rel_err = 1.39e-20`).
   - Using direct complex `X_cx = Γ(1 + w)`, Poisson duality matches to `1e-53 .. 3e-18` on the `Re Γ(1+w) > 0` sector (`N=0..3, t_w ≤ 1.0`), and cleanly shuts off (`GAM-GUARD-2`) when `Re Γ(1+w) ≤ 0` (`t_w ≥ 2.0` at `N=1..3` or `t_w ≥ 1.0` at `N=4`).
3. **Even-Omega `Model-B r = -1` Involution Across `[-1, +1]` (`Q_1`, `N(α) ≤ 2,500`, `412` even-`Ω` addresses):**
   - Evaluated `S(r) = S_PB + r · S_SqMixed` at `s = 1.25 + 0.5i`, `k = 1`, `X = π |Γ(1 + w)|` across `r ∈ {-1.0, -0.5, 0.0, 0.5, 1.0}` for `w ∈ {0.5+0.5i, 2.5+0.5i, 3.5+1.0i}`. Verified exact `Model-B r = -1` squarefree isolation `S(+1) + S(-1) = 2 S_PB` and `S(+1) - S(-1) = 2 S_SqMixed` to `< 1e-13`.

---

## 3. Silo-A × Silo-B `C1 / C2` Conditioning Stress Tests (`R10-GRH1` / `R10-GRH2`)

### 3.1 `C1` (`R10-GRH1`): 2D `bandpass2D` + `Squier LDL^H` vs. `RH-GUARD-42` (`576 x²`)

| `M` | `W_M` Metric Err | `G_1D(x=64)` `cond` | `H_3⁻¹ ⊗ G_1D(x=64)` `cond` | `FPSK` Half-Arc `(0,π)` `λ_min` | `FPSK` Full-`Q_1` `(0,2π)` `cond` | `bandpass2D` Hankel `cond` |
|---:|---:|---:|---:|---:|---:|---:|
| `8` | `5.78e-15` | `2.936e+02` | `2.663e+03` | `5.689e-04` | `1.483` | `2.446e+12` |
| `16` | `6.36e-15` | `3.092e+03` | `2.804e+04` | `3.638e-10` | `2.182` | `2.368e+16` |
| `32` | `6.61e-15` | `3.372e+04` | `3.058e+05` | `-1.717e-14` | `5.369` | `2.443e+16` |
| `64` | `5.18e-15` | `2.527e+05` | `2.292e+06` | `-5.056e-14` | `22.216` | `1.471e+16` |
| `128` | `1.46e-14` | `7.144e+05` | `6.480e+06` | `-1.121e-13` | `929.628` | `1.028e+16` |

- **Verified `RH-GUARD-42` Baseline:** For `x ∈ {4, 16, 64, 256}`, `2x²/81 ≤ cond(G_1D) ≤ 576 x²` holds universally (`cond(G_1D(128, x=256)) = 3.899e+06 ≤ 3.775e+07`).
- **Guardrail `R10-GUARD-RH1`:**
  1. Pure Squier `LDL^H` (`cond(H_3(s_{4+i})⁻¹) = 9.0706`, `|λ(W_M)| = 1` to `1.46e-14`) is `O(1)`-conditioned on its own, **but** coupling it to dynamic-anchor `w = 1/√x` Toeplitz kernels (`H_3⁻¹ ⊗ G_1D`) simply multiplies `cond(G_1D)` by `9.0706×` (`6.480e+06` at `M=128, x=64`), and `bandpass2D` Hankel moment Gram matrices blow up to `~10^{16}` by `M = 16`.
  2. Furthermore, a **half-arc** `(a > b, φ ∈ (0, π))` 2D `FPSK` character Gram triggers Szegő-arc exponential collapse (`λ_min → 0` by `M = 32`); only the **full `Q_1` conjugate-paired** `(a, b) ∪ (b, a)` (`φ ∈ (0, 2π)`) `FPSK` Gram remains well-conditioned (`cond = 1.483..22.216` for `M = 8..64`, rising to `929.6` at `M = 128` as `M` approaches the `332`-prime carrier ceiling).

### 3.2 `C2` (`R10-GRH2`): `Model-B r = -1` + `Γ(1+w)` Moment Scaling vs. `RH-GUARD-43`
- **Chasse First-Zero Ceilings:** `χ_{+12}` (`T₁ = 3.81`): `d_max = 15.02 < 16`; `χ_{-4}` (`T₁ = 6.0209`): `d_max = 36.75 < 37`; Riemann `ξ` (`T₁ = 14.1347`): `d_max = 200.29 ≥ 200`.
- **Effect of `Model-B r = -1` on `L(s, χ_{-4})` Polya vs. 2D `Q_1` Moments:**
  - On the real Polya theta kernel `K_{-4}(u)` (`t = e^{2u} ≥ 1`), the smallest odd non-squarefree integer `n = 9` enters as `exp(-81 π e^{2u}/4) ≪ 10^{-28}`, leaving `μ_{15}(χ_{-4}) = 1.347174` (`kimLeeRadius = 28.928`) invariant across `r ∈ {+1, 0, -1}`.
  - On linear-norm 2D `Q_1` smooth moments (`X = 25`), stripping `PS_SQ` at `r = -1` shifts `μ_n` **upward** slightly (`μ_2: 3.6162 → 3.7276`), which slightly **reduces** `kimLeeRadius`.
- **Guardrail `R10-GUARD-RH2`:** Neither `Model-B r = -1` nor `Γ(1+w)` moment rescaling removes `RH-GUARD-43`: at any fixed outer radius (`R = 220`, `S_crit = 194.15` for `r₀ = 0.25`; or Gamorial `R = 11.11`, `S_crit = 9.805`; `R = 243.5`, `S_crit = 214.89`), the annular pair-margin `2 log(R/S) - r₀` collapses below `0` whenever `S / R > exp(-r₀/2) = 0.8825`.
