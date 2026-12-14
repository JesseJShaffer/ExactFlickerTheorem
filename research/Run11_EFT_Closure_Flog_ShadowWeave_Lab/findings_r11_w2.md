# Findings `R11-W2` — Legendre 2-Shell Oppermann `T_2` (`Gate G6`, `S = 100..20,000`) & Twin Primes `Gate 4` (`R8-GUARD-T5` Multi-Scale / Character-Averaged Collars & `TP-GUARD-03`)

- **Run ID:** `Run11-EFT-Closure-Flog-ShadowWeave-Lab-R11-W2`
- **Worker:** `W2` (`NFF-LAW-2c+` pure Python 3 stdlib only — zero `numpy`, `mpmath`, `sympy`, `csv`, byte-array marking sieves, or flat `lpf`/`spf` tables)
- **Script:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w2_legendre_2shell_m4_and_twin_g4a_multiscale.py` (`13.040 s` / `15.393 s` consecutive fresh runs, `< 180 s`)
- **Receipt:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w2.json` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)
- **Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `97d5c788b34e27383abb7594536baf281b9f6b88cb7f9cc366ad629717e38ebd`
- **NFF-LAW-2c+ Audit (`--mode eft`):** `PASS` (`violations=0` on both `.py` and `.json`)

---

## 0. Native EFT Operator Receipts (`#016`/`#020` Pulses & `#013` Wave-Shear Transport)

- **Anchored Prefix-to-Tail Identity (`C(a, H + t*D + r) == C(a, H) + t*|R| + C(a + H, r)`):** Verified across `80 / 80` `(a, t, r)` tuples (`H = D = 720 = 6!`, `|R| = 192`, `0` mismatches).
- **`native_operator_receipts` (`8 / 8` strictly positive non-bool integers):**
  - `b_pulse_and_tdm_checks`: `2,311,672`
  - `wave_shear_live_carrier_checks`: `37,118`
  - `prefix_to_tail_transport_checks`: `80`
  - `worthz_parseval_type1_checks`: `14,167`
  - `legendre_m4_turnover_checks`: `3,422`
  - `qlo_stratification_checks`: `598`
  - `mellin_zd_quadrature_checks`: `200`
  - `twin_pulse_and_tp_guard03_checks`: `3,249`

---

## 1. Section A — Legendre 2-Shell Oppermann `T_2 = T_{z4}(S) ∪ T_{z4}(S+1)` (`Gate G6`, `S = 100..20,000`)

### 1.1 Multi-Scale Single-Shell vs. `#097 M4`-Coupled 2-Shell Metrics (`ln 2 = 0.693147`)

Using Wave-0 `[0, 720)` $\to$ Wave-$t$ RASTER (`b_pulse_z` + `#020` `tdm_endpoint_pulse`), `#013` arithmetic-progression Wave-Shear indexing (`720 * t_wave + r_slot == q * u_cof`), `#125` `parsevalE2Q` strictly enforcing **`denom = q`** on `Q_lo`, and direct Type-I linear summation on `Q_hi` (`qHiK2Band`, `qHiK3Band`, `qHiK4Band`, `qHiRemBand`):

| $S$ | `|T|` | `π_shell` | `E_pairs` (`>4S+4` / tot) | `M4` Shared `pq>4S+4` (`tot`) | `Q_hi` Touch `>4S+4` | `E2_lo(T2)/(E0+E1)` | 1-Sh `disp/T` | 2-Sh `disp/T2` (`Δ%`) | 1-Sh `ratio_hybrid` (`signed / abs`) | 1-Sh `G2.69` (`abs`) | 2-Sh `ratio_hybrid` (`signed / abs`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `46` | `23` | `8 / 11` (`72.7%`) | `0` (`0`) | `7/7` | `0.527388` | `0.073706` | `0.032036` (`-56.54%`) | `0.615448 / 0.615448` | `0.554143` | **`0.601937 / 0.601937`** |
| `250` | `97` | `45` | `7 / 9` (`77.8%`) | `0` (`0`) | `4/4` | `0.613466` | `0.113074` | `0.057504` (`-49.14%`) | `0.707205 / 0.707205` | `0.689094` | **`0.635026 / 0.635026`** |
| `500` | `171` | `71` | `23 / 30` (`76.7%`) | `0` (`0`) | `15/15` | `0.330674` | `0.155259` | `0.054900` (`-64.64%`) | `0.718836 / 0.718836` | `0.685951` | **`0.619543 / 0.660138`** |
| `1000` | `309` | `152` | `36 / 39` (`92.3%`) | `0` (`0`) | `21/21` | `0.512334` | `0.084825` | `0.046713` (`-44.93%`) | `0.638474 / 0.684616` | `0.658079` | **`0.589641 / 0.644652`** |
| `2000` | `566` | `267` | `81 / 91` (`89.0%`) | `0` (`0`) | `46/46` | `0.654058` | `0.104503` | `0.060106` (`-42.48%`) | `0.671769 / 0.694906` | `0.662205` | **`0.639959 / 0.653443`** |
| `5000` | `1297` | `613` | `204 / 229` (`89.1%`) | `0` (`1`) | `121/121` | `0.849577` | `0.099181` | `0.062803` (`-36.68%`) | `0.675004 / 0.712813` | `0.679009` | **`0.644519 / 0.671715`** |
| `10000` | `2408` | `1081` | `443 / 481` (`92.1%`) | `0` (`1`) | `240/240` | `0.639245` | `0.088799` | `0.047082` (`-46.98%`) | `0.668900 / 0.688431` | `0.646940` | **`0.633067 / 0.655856`** |
| `20000` | `4458` | `2020` | `778 / 846` (`92.0%`) | `0` (`1`) | `419/419` | `0.752803` | `0.085561` | `0.050439` (`-41.05%`) | `0.668072 / 0.682461` | `0.642287` | **`0.639007 / 0.653108`** |

- **`S = 5000` Continuity:** Reproduces `R10-GUARD-L1` identically (`0.675004 / 0.712813` 1-shell, `0.644519 / 0.671715` 2-shell).
- **`8 / 8` 2-Shell Closure Below `ln 2`:** Across all 8 scales `100..20,000`, `#097 M4` certifies **`0` shared `pq > 4S + 4` pairs**, `E_2(T_2, Q_lo)` sub-additivity holds (`0.330674..0.849577`), `disp_cs_lo / |T_2|` stays in `0.032036..0.062803` (`36.68%–64.64%` reduction), and 2-shell `ratio_hybrid_abs` stays `< ln 2` at **`8 / 8`** scales (`0.601937..0.671715`, `0.653108` at `S = 20,000`).
- **Single-Shell High-Scale Crossing:** At `S = 10,000` and `S = 20,000`, single-shell `T_{z4}(S)` crosses both `disp_cs_lo / |T| < 0.10` (`0.088799`, `0.085561`) and `ratio_hybrid_abs < ln 2` (`0.688431`, `0.682461`), giving `4 / 8` single-shell scales `< ln 2` and `5 / 8` single-shell scales with `disp_cs_lo / |T| < 0.10`.

### 1.2 Asymptotic Decay Exponent & Single-Shell `Q_lo` Stratification (`R10-GUARD-L1`)

Fitting $y(S) \sim C \cdot S^{-\alpha}$ via OLS on $(\ln S, \ln y)$ across `S = 100..20,000` (and `S = 500..20,000`):
- **Single-shell `disp_cs_lo / |T|`:** $\alpha = 0.0184$, $C = 0.1123$ (`S = 100..20,000`); $\alpha = 0.1084$, $C = 0.2410$ (`S = 500..20,000`). This is substantially slower than $S^{-1/4}$ and matches the theoretical $S^{-1/8} \sqrt{\ln S}$ scaling from $|Q_{\mathrm{lo}}| \sim S^{3/4}/\ln S$ and $E_2(T, Q_{\mathrm{lo}}) \sim S$.
- **2-shell `disp_cs_lo / |T_2|`:** $\alpha = -0.0470$, $C = 0.0358$ (`S = 100..20,000`); $\alpha = 0.0129$, $C = 0.0592$ (`S = 500..20,000`), stabilizing in `0.047–0.063` at large `S`.

Single-shell `Q_lo` stratification on `T_{z4}(S)` vs. `0.10`:

| $S$ | Unstrat `disp/T` | Geom 2-Band `disp/T` | Dyadic Octave `disp/T` (`Reduction`) | Bilinear `k_n=1` `disp/T` | Bilinear `k_n>=2` `disp/T` | `Cov(h^(1), h^(2+))` | Type-I `|res_lo|/T` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `0.073706` | `0.070309` | `0.072347` (`1.844%`) | `0.120121` | `0.104979` | `-3.5124` | `0.034056` |
| `250` | `0.113074` | `0.112945` | `0.112990` (`0.074%`) | `0.101651` | `0.055452` | `-1.0004` | `0.039937` |
| `500` | `0.155259` | `0.151675` | `0.145604` (`6.219%`) | `0.082845` | `0.098695` | `+2.1546` | `0.059951` |
| `1000` | `0.084825` | `0.084702` | `0.084481` (`0.406%`) | `0.083363` | `0.081776` | `-10.6021` | `0.011902` |
| `2000` | `0.104503` | `0.103469` | `0.101154` (`3.204%`) | `0.086725` | `0.077589` | `-8.7723` | `0.001461` |
| `5000` | `0.099181` | `0.097601` | `0.096048` (`3.159%`) | `0.103491` | `0.082921` | `-74.7072` | `0.009170` |
| `10000` | `0.088799` | `0.086012` | `0.086297` (`2.817%`) | `0.092075` | `0.071926` | `-126.7865` | `0.015624` |
| `20000` | `0.085561` | `0.083381` | `0.082761` (`3.272%`) | `0.081087` | `0.080495` | `-252.6216` | `0.006588` |

- **Tags Logged:** `R11-POS-L1` (8/8 2-shell `< ln 2` via `#097 M4` + `E2` sub-additivity), `R11-POS-L2` (`S = 10,000, 20,000` single-shell `< 0.10` & `< ln 2`), `R11-GUARD-L1` (`S^{-1/8}\sqrt{\ln S}` decay; dyadic CS shaves only `0.07%–6.22%`, while splitting $h_q = h_q^{(1)} + h_q^{(2+)}$ inflates triangle-inequality CS from `0.085561` to `0.161582` at `S = 20,000` due to negative covariance `-252.6216`, proving that asymptotic single-shell `< 0.10` requires Type-I/bilinear cancellation on $Q_{\mathrm{lo}}$, where actual `|res_lo|/|T| = 0.006588` at `S = 20,000`).

---

## 2. Section B — Twin Primes `Gate 4` (`R8-GUARD-T5` Multi-Scale / Character-Averaged Collars & `TP-GUARD-03`)

### 2.1 Reproduction of `R8-GUARD-T5` & Wide Single-Scale Saddle-Wall Scan

Pure-stdlib 8-point Gauss-Legendre 2D quadrature reproduces `R8-GUARD-T5` verbatim:
- `(log10_Q = 12, eps = 1e-4, A = 2.40, sigma_v = 1.0)`: `delta_42(0) = 0.00035142`, `k_req = 160.39` (`vs_siegel`) / `246.14` (`vs eps/100`).
- `(log10_Q = 24, eps = 1e-3, sigma_v = 4.0)`: **`66.83` (`vs_siegel`) / `104.57` (`vs eps/100`)** under `GRH60b` (`A = 2.40`), and **`66.13` (`vs_siegel`) / `103.75` (`vs eps/100`)** under `DH` (`A = 2.00`).

Lifting `R8-GUARD-T5`'s `[0.1, 4.0]` cap at `(24, 1e-3)` across `sigma_v in [0.5, 128.0]` locates the global single-scale saddle-wall minimum around `sigma_v = 64.0`:
- `sigma_v = 4.0`: `66.8297` (`GRH60b`), `66.1262` (`DH`), `k_deep(DH) = 4.1448`.
- `sigma_v = 32.0`: `47.7792` (`GRH60b`), `47.1140` (`DH`), `k_deep(DH) = 13.2649`.
- `sigma_v = 48.0`: `44.0852` (`GRH60b`), `43.4303` (`DH`), `k_deep(DH) = 24.8461`.
- **`sigma_v = 64.0` (global single-scale minimum):** **`42.4894` (`GRH60b`)**, **`41.8393` (`DH`)**, `k_deep(DH) = 41.0598`.
- `sigma_v = 96.0`: `60.0983` (`GRH60b`), `59.2840` (`DH`), `k_deep(DH) = 87.3845`.
- `sigma_v = 128.0`: `75.0325` (`GRH60b`), `74.2182` (`DH`), `k_deep(DH) = 152.2392`.

### 2.2 Multi-Scale Gaussian-Mellin Mixtures (`∑ w_m Φ_Gauss(σ_{v,m}; s)`, `∑ w_m = 1`)

Evaluating exact complex modulus `|∑ w_m Φ_Gauss(σ_{v,m}; σ + iγ)|` inside the 2D zero-density integral at `(log10_Q = 24, eps = 1e-3)`:

- **Convex Mixtures (`w_m >= 0, ∑ w_m = 1`): `0 / 8` beat their component single-scale minimax!**
  - `convex_2scale_[1,4]` (`0.5, 0.5`): `75.5299` (`GRH60b`), `74.8131` (`DH`) vs component min `66.1262`.
  - `convex_2scale_[2,4]`: `70.6571` (`GRH60b`), `69.9477` (`DH`) vs `66.1262`.
  - `convex_3scale_[0.5,2,4]` (`0.1, 0.2, 0.7`): `72.9252` (`GRH60b`), `72.2114` (`DH`) vs `66.1262`.
  - `convex_4scale_[1,2,3,4]` (`0.25×4`): `73.7853` (`GRH60b`), `73.0710` (`DH`) vs `66.1262`.
  - `convex_near_edge_[3.9,4.0]`: `66.9494` (`GRH60b`), `66.2457` (`DH`) vs `66.1262`.
  - `convex_wide_[4,48]`: `61.0977` (`GRH60b`), `60.4035` (`DH`) vs `43.4303`.
  - `convex_wide_[32,64]`: `45.4980` (`GRH60b`), `44.8390` (`DH`) vs `41.8393`.
  - `convex_wide_[16,48,64]` (`0.25, 0.5, 0.25`): `47.4527` (`GRH60b`), `46.7883` (`DH`) vs `41.8393`.
- **Signed Mixtures (`∑ w_m = 1`, `w_m ∈ ℝ`):**
  - `signed_[2.0*4.0,-1.0*3.0]`: `65.3156` (`GRH60b`), `64.6144` (`DH`) — shaves `1.51` off `66.13` via `γ > 0` oscillation, still `> 41.84 > 12`.
  - `signed_[3.0*4.0,-2.0*3.5]`: `64.8665` (`GRH60b`), `64.1661` (`DH`).
  - `signed_[1.5*64.0,-0.5*32.0]`: `44.4484` (`GRH60b`), `43.7925` (`DH`) — fails to beat global single-scale `41.8393`.
  - `signed_zero2ndMom_[1.1*48,-0.1*4]`: `49.7516` (`GRH60b`), `49.0810` (`DH`).

### 2.3 Character-Averaged / Mollified Collars & Siegel-Defect `eps` Scan (`(24, 1e-3)`)

| Collar Model (`c_col`) | `GRH60b (2.40)` `sv=4` | `GRH60b (2.40)` `sv=48` | `DH (2.00)` `sv=4` | `DH (2.00)` `sv=48` | `sv=4 <= 12` |
|---|---:|---:|---:|---:|---|
| `unmollified_1.0` (`1.0`) | `66.8297` | `44.0852` | `66.1262` | `43.4303` | `False` |
| `mollified_1_over_logQ` (`0.0180956`) | `31.3217` | `25.6259` | `30.7158` | `24.8128` | `False` |
| `char_avg_Q_neg_0.05` (`0.06309573`) | `41.8001` | `25.7661` | `41.1517` | `24.9557` | `False` |
| `char_avg_Q_neg_0.10` (`0.003981072`) | `19.8574` | `25.5052` | `19.3258` | `24.6917` | `False` |
| `char_avg_Q_neg_0.15` (`0.0002511886`) | **`7.6517`** | `25.3019` | **`7.0624`** | `24.4883` | **`True`** |
| `char_avg_Q_neg_0.25` (`1e-06`) | **`4.8422`** | `24.9002` | **`4.0433`** | `24.0866` | **`True`** |
| `char_avg_Q_neg_0.50` (`1e-12`) | **`3.7446`** | `23.8965` | **`2.9461`** | `23.0830` | **`True`** |

- **Exact Critical Saving Exponent `θ*` (`c_col = Q^{-θ}` for `k_req <= 12` at `sigma_v = 4.0`):** `θ* = 0.12460` (`GRH60b A = 2.40`), `θ* = 0.12258` (`DH A = 2.00`). Note `sigma_v = 48.0` stays `> 23` even at `c_col = 10^{-12}` due to `k_deep >= 2A + 48^2/(2 log Q) = 24.8461`.
- **Siegel-Defect `eps` Scan (`log10_Q = 24`, `sigma_v = 4.0`):** Decreasing `eps` (`1e-3 -> 1e-6 -> 1e-12 -> 1e-24 -> 1e-42`) widens `delta_42(0)` (`0.000017 -> 0.000496 -> 0.001456 -> 0.003375 -> 0.006253`), **yet increases `k_req`** (`66.1262 -> 118.4044 -> 196.7843 -> 40000.0`) because the Siegel target `(1 - exp(-eps * u_y / log(4Q))) / 100` shrinks faster than logarithmic Deuring–Heilbronn widening.

### 2.4 `TP-GUARD-03` Nested-Window Parity Stability & `phaseScaledVar` Surplus Reversals

Using `#016`/`#020`/`#013` Wave-0 `A = 210` twin-pair generation (`2,992` twin pairs `<= 300,000`):
- **Batch 22 Witness Checks:** Exact `phaseScaledVar` / `phaseVarBilinear` identity verified (`p=2`, `x=[5,5]`, `z=[10,0]`: `64 > 0 -> 64 <= 100`), plus `q = 149` `{1080703, 2905123}` divisibility via `b_pulse_z` (`13, 59` and `13, 43`, deficit `61845 - 62362 = -517`, `actual = 32761`).
- **Korial-2 Nested Density Stability (`[q, q^2)`):** `6 / 20` right-only density reversals (`q=29: 1/4, q=53: 2/4, q=101: 2/4, q=199: 1/4, q=317: 0/4`) and `13 / 20` symmetric density reversals (`q=29: 2/4, q=53: 4/4, q=101: 4/4, q=199: 3/4`).
- **`phaseScaledVar` Gate-4 Surplus Reversals (`[2000, 300,000]`):**
  - `q = 13` (`p_adm = 11`, `w0 = 4000`): `2` passing base windows, `3 / 6` (`50.0%`) right surplus reversals, `2` symmetric reversals, `5` normalized variance `V/s^2` jumps.
  - `q = 13` (`p_adm = 11`, `w0 = 12000`): `45` passing base windows, `25 / 135` (`18.52%`) right surplus reversals, `24` symmetric reversals, `40` `V/s^2` jumps.
  - `q = 29` (`p_adm = 27`, `w0 = 100000`): `30` passing base windows, `11 / 90` (`12.22%`) right surplus reversals, `6` symmetric reversals, `17` `V/s^2` jumps.
  - **Pure Variance-Spike `L_z = 0` Witness (`q = 13`):** Base `[32000, 36000)` (`s0 = 59`, `V0 = 116`, `L0 = 2`, surplus `+209`) $\to$ extended `[32000, 36400)` (`W_z = 3` added twin pairs, `s1 = 62`, `V1 = 182`, **`L1 = 2` unchanged**, surplus **`-220`**).
- **Tags Logged:** `R11-GUARD-T1` (convex mixture minimax obstruction & signed/wide `41.84` wall), `R11-POS-T1` (character-averaged collar threshold `theta >= 0.1226 / 0.1246`), `R11-GUARD-T2` (dynamic `TP-GUARD-03` nested-window density & `L_z = 0` `phaseScaledVar` surplus reversal).
