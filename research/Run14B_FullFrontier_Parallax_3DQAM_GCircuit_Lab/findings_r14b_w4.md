# Findings `R14B-W4` — Twin Primes `Wall 2A` (3-Zone Outward Causal Wave-Expansion & `2q → q²` Buffer), `Wall 2B` (Pure Discrete Monotone `Plog`-Aligned Certificate vs. `TP-GUARD-03`) & `Wall 2C` (2D Complex OMC `ℤ[i] × ℤ[ω]` × QAM-`FPSK` + `NativeOmegaV4` + `RMHB` Aliasing Matrix `‖E_A‖_max`)

- **Run ID:** `Run14B-FullFrontier-Parallax-3DQAM-GCircuit-Lab-R14B-W4`
- **Worker:** `R14B-W4` (`Phase B` — Full Frontier Empirical Bisection Lab)
- **Lean Anchor Alignment:** `12A L1` (`ZeroOracleShadowWeaveAndKorialCalculusBridge.lean`), `13 S5-M1` (`ComplexOMCAndRational3DInversionBridge.lean` / `EisensteinComplexOMCPvenGuardAndConeBridge.lean`), `14A-M2` (`ERHThreeChannelDecoupledAlignmentBridge.lean`: `qamOmegaSignal`, `qamOmegaSignal_three_modes_and_parity_antiphase`, `rmhb_collocation_aliasing_split`), `Batch22ThreeStagePhaseVarianceAndExtensionGuard.lean`
- **Script:** `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w4_twin_wall2a_causal_wall2b_monotone_wall2c_omc_omega.py` (100% pure Python 3 stdlib, `NFF-LAW-2c+` compliant)
- **Runtime (`OPENBLAS_NUM_THREADS=1 python3 -B`):** `3.763 s` (Run 1) / `3.485 s` (Run 2), strictly `< 180 s` (`carrier=0.12–0.15 s`, `A=2.53–2.76 s`, `B=0.06 s`, `C=0.75–0.77 s`)
- **Receipt:** `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w4.json` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)
- **Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `714108be34e1b13d6ad90c4b13ab9d8d963bdc8f7a405b0cef8d74b534115690`
- **`NFF-LAW-2c+` External Audit (`--mode eft --json`):** `PASS` (`passed: true`, `violation_count: 0` on both `.py` and `.json`)

---

## 0. Wave-RASTER Carrier (`#016`/`#020`/`#013`) & Native Operator Receipts

All `78,498` rational primes up to `N = 1,000,000` across the four Mod-12 prime rails (`R1 = 19,564`, `R5 = 19,611`, `R7 = 19,667`, `R11 = 19,654`, plus `{2, 3}`) and all `8,169` twin pairs (`4,046` on `R5 ↔ R7`, `4,122` on `R11 ↔ R1`, plus `(3, 5)`) are constructed cleanly in **`0.12–0.15 s`** via `#016` `b_pulse_z`, `#020` `tdm_endpoint_pulse`, and live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-0-to-Wave-`t` transport on `A = 2520` (`576` Wave-0 coprime slots, `144` per Mod-12 rail, cross-checked against `A = 720` and `W_4# = 210`; zero `bytearray` marking sieves, zero flat `lpf`/`spf` arrays).

All `10` counters in `native_operator_receipts` are strictly positive non-boolean integers totaling **`775,291`**:

| Native Operator Receipt Key | Count |
|---|---:|
| `b_pulse_z_calls` | `265,838` |
| `wall2a_causal_pair_checks` | `223,728` |
| `wave_shear_013_checks` | `217,464` |
| `bezout_quotient_sub_calls` | `43,097` |
| `eisenstein_norm_pulse_checks` | `7,581` |
| `qam_omega_and_rmhb_checks` | `7,534` |
| `gaussian_norm_pulse_checks` | `7,313` |
| `tdm_endpoint_pulse_checks` | `1,499` |
| `wall2b_monotone_window_checks` | `1,221` |
| `complex_omc_2d_midpoint_checks` | `16` |
| **Total** | **`775,291`** |

---

## 1. Section A (`Wall 2A`) — 3-Zone Outward Causal Wave-Expansion Split & First-Semiprime-to-Square Buffer (`2q → q²`)

### 1.1 Exact Scope & `2q → q²` First-Semiprime-to-Square Buffer Audit
The full prime modulus range `5 ≤ q ≤ 1,500` contains **`237` exact primes** (`π(1500) - 2 = 237`, max prime `1,499`), yielding **`27,966` distinct prime pairs** `5 ≤ q_1 < q_2 ≤ 1,500` evaluated analytically via quotient-subtraction Bezout (`bezout_pos(q_1, q_2)`) across all `4` CRT kill-phase channels (`LL, LR, RL, RR`) and `4` scales `X ∈ {100_000, 300_000, 600_000, 1_000_000}` on strictly separated Mod-12 twin lanes **`R5 ↔ R7`** (`(12m + 5, 12m + 7)`) and **`R11 ↔ R1`** (`(12m - 1, 12m + 1)`).

- **Exact `2q → q²` Buffer (`12A L1`):** Across all `164` prime owners `11 ≤ q ≤ 997`, **`0` LPF=`q` composite strikes** occur inside `[2q, q²)` (`lpf_owner_violations_in_2q_to_qsq = 0`).
- **Mod-12 Square-Immunity Asymmetry:** Every square `q² ≡ 1 (mod 12)` (`164/164`) lands strictly on `R1` (the right arm of `R11 ↔ R1`), leaving **`0` prime-square hits on `R5 ↔ R7`**. Consequently, every owner `q`'s first LPF=`q` strike on `R5 ↔ R7` is delayed strictly beyond `q²`: e.g., `q = 11`: `121 → 187` (`+66`, `u = 17`), `q = 13`: `169 → 221` (`+52`, `u = 17`), `q = 17`: `289 → 391` (`+102`, `u = 23`), `q = 29`: `841 → 1,073` (`+232`, `u = 37`), `q = 53`: `2,809 → 3,127` (`+318`, `u = 59`), `q = 101`: `10,201 → 10,807` (`+606`, `u = 107`), `q = 499`: `249,001 → 250,997` (`+1,996`, `u = 503`), and `q = 997`: `994,009 → None ≤ 1,000,000`.

### 1.2 Full-Matrix Empirical Saving Exponents `θ_emp` vs. `Q ≤ 1,499` (`θ* = 0.12266 DH / 0.12464 GRH60b`)

| Lane | Scale `X` | Cells `M` | Twins | Single-Mod `L¹` | Mean `|ρ_shift|` | Signed `ρ_shift` | Signed `Cov_wave` | Mean `|Cov_wave|` | Signed `C_wave` | Mean `|C_wave|` | Signed `C_twin` | Mean `|C_twin|` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `R5 ↔ R7` | `100,000` | `8,333` | `604` | `-0.66615` | `0.38555` | `0.45102` | `0.99403` | `0.05837` | `-0.59187` | `-0.72212` | `1.04774` | `0.68329` |
| `R5 ↔ R7` | `300,000` | `25,000` | `1,474` | `-0.64042` | `0.44105` | `0.62979` | `0.61495` | `0.00113` | `-1.24075` | `-0.83823` | `1.28990` | `0.84239` |
| `R5 ↔ R7` | `600,000` | `50,000` | `2,631` | `-0.63943` | `0.46710` | `0.89218` | `0.35749` | `-0.03494` | `-0.44839` | `-0.89860` | `1.52999` | `0.96515` |
| `R5 ↔ R7` | `1,000,000` | `83,333` | `4,046` | `-0.63324` | `0.44979` | `0.71094` | `0.59001` | `-0.01023` | `-0.17708` | `-0.89639` | `1.65467` | `1.03717` |
| `R11 ↔ R1` | `100,000` | `8,333` | `619` | `-0.64865` | `0.37757` | `0.34166` | `0.37581` | `0.00038` | `-0.71218` | `-0.77282` | `1.38146` | `0.69017` |
| `R11 ↔ R1` | `300,000` | `24,999` | `1,519` | `-0.60343` | `0.53025` | `1.35275` | `0.63616` | `-0.00745` | `-0.82652` | `-0.83720` | `1.32621` | `0.89490` |
| `R11 ↔ R1` | `600,000` | `49,999` | `2,699` | `-0.62738` | `0.48994` | `1.23913` | `-0.03939` | `-0.03375` | `-0.46946` | `-0.90218` | `1.51699` | `0.99071` |
| `R11 ↔ R1` | `1,000,000` | `83,333` | `4,122` | `-0.62257` | `0.40707` | `0.23239` | `0.04804` | `-0.01833` | `-0.45273` | `-0.89501` | `1.33691` | `1.04470` |

### 1.3 Three-Zone Outward Causal Wave-Expansion Split at `X = 1,000,000` & `X`-Decay Exponents (`X ∈ [100k, 1M]`)

Every single one of the `4` scales `X ∈ {100k, 300k, 600k, 1M}` across BOTH lanes verifies **`0` multi-period CRT collisions (`c ≥ 2`) in Zone 1 (`12 q_1 q_2 > X`)** (`zone1_total_multiperiod_violations_across_all_scales_and_lanes = 0`, `max_channel_hits = 1`). Active-cutoff `θ_Q` regressions fit strictly over cutoffs where `pairs_in_zone` strictly increases (eliminating Zone-3 saturation above `Q = √X / 5 = 199`):

| Lane & Zone (`X = 1,000,000`) | Pairs | Multi-Period Channels (`≥ 2`) | Max Hit | `|Signed Cov_w|` (`Q=1500`) | `|Signed C_w|` (`Q=1500`) | `|Signed C_t|` (`Q=1500`) | Active `θ_Q` (`Signed Cov_w` / `C_w` / `C_t`) | `X`-Decay (`Signed Cov_w` / `|Cov_w|` / `Signed C_w` / `|C_t|`) |
|---|---:|---:|---:|---:|---:|---:|---|---|
| **`R5 ↔ R7` Zone 1** (`12 q_1 q_2 > X`) | `21,584` | **`0`** | `1` | `5.049e-07` | `1.961e-04` | `7.697e-07` | `-1.6449` / `-2.8132` / **`+3.0432`** (`3` pts) | `0.3488` / `0.6435` / `0.9440` / `0.8341` |
| **`R5 ↔ R7` Zone 2** (`√X < q_1 q_2 ≤ X/12`) | `6,253` | `19,534` | `84` | `1.130e-07` | `4.753e-06` | `1.578e-06` | **`+0.7956`** / **`+0.9289`** / **`+0.2784`** (`8` pts) | **`1.4900`** / **`0.9768`** / **`1.1119`** / `0.8902` |
| **`R5 ↔ R7` Zone 3** (`q_1 q_2 ≤ √X`) | `129` | `516` | `2,381` | `5.922e-07` | `5.026e-06` | `4.062e-04` | **`+0.5214`** / **`+0.3434`** / **`+0.5454`** (`7` pts) | **`1.5514`** / **`1.0012`** / **`1.4587`** / `0.4119` |
| **`R11 ↔ R1` Zone 1** (`12 q_1 q_2 > X`) | `21,584` | **`0`** | `1` | `5.152e-07` | `2.023e-04` | `3.040e-07` | `-3.0860` / `-2.4270` / **`+2.0222`** (`3` pts) | `0.1753` / `0.6439` / `0.8095` / `0.7826` |
| **`R11 ↔ R1` Zone 2** (`√X < q_1 q_2 ≤ X/12`) | `6,253` | `19,547` | `83` | `3.278e-08` | `4.356e-06` | `1.398e-05` | **`+0.9361`** / **`+0.5167`** / `+0.0504` (`8` pts) | **`1.5530`** / **`0.9848`** / **`1.0471`** / `0.8381` |
| **`R11 ↔ R1` Zone 3** (`q_1 q_2 ≤ √X`) | `129` | `516` | `2,381` | `3.735e-07` | `7.311e-06` | `1.601e-04` | `-0.4602` / `-0.1769` / **`+0.9381`** (`7` pts) | **`1.9151`** / **`0.9530`** / **`1.5563`** / `0.3784` |

**Honest Interpretation (`R14-POS-TP1` / `R14-GUARD-TP1`):**
1. **Zone 1 (`Outer Causal Void`, `12 q_1 q_2 > X`):** Exact outward-expansion exclusion holds with **`0` multi-period CRT collisions** across all `4` scales and both lanes (`62,766` zero-hit + `23,570` single-crossing channels on `R5 ↔ R7` at `1M`; `62,746` zero-hit + `23,590` single-crossing on `R11 ↔ R1`).
2. **Zone 2 (`Mid Expanding-Stride Band`, `√X < q_1 q_2 ≤ X/12`):** `F37` stride-drift yields strong signed cancellation on density covariance (`θ_mid(signed Cov_wave) = 0.7956` on `R5 ↔ R7`, `0.9361` on `R11 ↔ R1`) and standardized wave correlation (`0.9289` / `0.5167`), all far above `θ* = 0.12266 / 0.12464`, with `X`-decay `~X^{-1.0}` for `|Cov_wave|` and `~X^{-1.5}` for signed `Cov_wave`.
3. **Zone 3 (`Inner Full-Wave Core`, `q_1 q_2 ≤ √X`):** `mean |Cov_wave|` obeys the exact aligned full-wave `O(1/M) ~ X^{-1.00}` law (`1.0012` on `R5 ↔ R7`, `0.9530` on `R11 ↔ R1`), while signed `Cov_wave` decays as `X^{-1.55}` / `X^{-1.92}` and `θ_inner(signed C_twin)` reaches `0.5454` (`R5 ↔ R7`) and `0.9381` (`R11 ↔ R1`).
4. **Honest `R14-GUARD-TP1` Limitation:** Single-modulus unweighted `L¹` discrepancy grows as `~Q^{+0.63}` (`θ_emp ∈ [-0.666, -0.603]`), and Pearson-standardized `mean |C_wave|` grows as `~Q^{+0.90}` (`θ_emp ≈ -0.90`) because dividing the `O(1/M)` CRT residual by `√(Var_1 Var_2) ~ 2/√(q_1 q_2)` amplifies sparse `0/1` Zone-1 crossings by `√(q_1 q_2)`. Signed finite-`X` cancellation also exhibits sample-dependent sign crossings in small-pair zones (`R11 ↔ R1` Zone 2 `signed C_twin`: `0.0504` at `1M` vs. `0.3888` at `300k`), and lifting finite-`X` cancellation uniformly to the `Q = 10^{24}` zero-density collar remains open.

---

## 2. Section B (`Wall 2B`) — Pure Discrete Monotone `Plog`-Aligned Certificate Eliminating `TP-GUARD-03` Reversals

### 2.1 Verbatim `TP-GUARD-03` / `R11-GUARD-T2` Witness Replication (`q = 13`, `[32_000, 36_000) → [32_000, 36_400)`)
Reproduced verbatim from our pure `#016`/`#013` twin generator (matching `receipt_r11_w2.json` to every integer):
- `q = 13`, `p_adm = 11` admissible residues (`r ∈ {1..12} \ {11}`), `L_0 = L_1 = 2`
- Base `[32_000, 36_000)`: `x_0 = [5, 5, 3, 5, 5, 6, 6, 5, 7, 6, 6]`, `s_0 = 59`, `V_0 = 116`, **`phaseScaledVar` surplus = `+209`**
- Extended `[32_000, 36_400)`: `x_1 = [6, 5, 3, 5, 5, 8, 6, 5, 7, 6, 6]` (`z = [1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]`, `W_z = 3` added twins), `s_1 = 62`, `V_1 = 182`, **`phaseScaledVar` surplus = `-220`** (sign flip `+209 → -220`!)
- **Pure Discrete Monotone Functionals on the EXACT Same Witness:**
  - `S_mono(x; L) = ∑_{r ∈ Adm(q)} min(x_r, L + 1) - p_adm · L`: **`11 → 11`** (exact full coverage `== p_adm`, **`0` reversal**!)
  - `M_mono(x; L) = min_{r ∈ Adm(q)} x_r - L`: **`1 → 1`** (`min_r x_r = 3 ≥ 2 + 1`, **`0` reversal**!)
- **Minimal Fixed-`L` Algebraic Witness (`p_adm = 3, L = 4`):** `x_0 = [5, 5, 5]`, `z = [10, 0, 0]` (`x_1 = [15, 5, 5]`): `phaseScaledVar` flips `+9 → -231`, while `S_mono` stays `3 → 3` and `M_mono` stays `1 → 1`.

### 2.2 Sliding `Plog`-Aligned Window Suite (`305` Windows, `915` Extensions, `22,275` Perturbations)

| `Plog` Config | Tile `W` | `q` (`p_adm`) | Base Width | Windows | `PSV` Pass | `S_mono` Full | Fixed-`L` Ext. | `PSV` Rev. | `S_mono` / `M_mono` Rev. | Perturbations (`1`-twin / Multi) | `PSV` Pert. Rev. | `S_mono` / `M_mono` Pert. Rev. | Prop.-`L` Ext. (`PSV` / `S_mono` Rev.) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---|
| `Plog_3#_30_q13` | `30` | `13` (`11`) | `6,000` | `80` | `29` | `78` | `240` | `6` | **`0` / `0`** | `880` / `3,520` | `467` | **`0` / `0`** | `180` (`9` / `2`) |
| `Plog_4#_210_q13` | `210` | `13` (`11`) | `8,400` | `80` | `52` | `79` | `240` | `18` | **`0` / `0`** | `880` / `3,520` | `1,060` | **`0` / `0`** | `234` (`21` / `3`) |
| `Plog_4#_210_q17` | `210` | `17` (`15`) | `12,600` | `60` | `19` | `59` | `180` | `3` | **`0` / `0`** | `900` / `3,600` | `245` | **`0` / `0`** | `177` (`3` / `9`) |
| `Plog_5#_2310_q19` | `2,310` | `19` (`17`) | `23,100` | `50` | `35` | `50` | `150` | `7` | **`0` / `0`** | `850` / `3,400` | `1,003` | **`0` / `0`** | `150` (`8` / `9`) |
| `Plog_5#_2310_q29` | `2,310` | `29` (`27`) | `55,440` | `35` | `14` | `35` | `105` | `2` | **`0` / `0`** | `945` / `3,780` | `678` | **`0` / `0`** | `105` (`3` / `5`) |
| **Totals** | — | — | — | **`305`** | **`149`** | **`301`** | **`915`** | **`36`** | **`0` / `0`** | **`4,455` / `17,820`** | **`3,453`** | **`0` / `0`** | **`846` (`44` / `28`)** |

- **Algebraic Dominance Verified:** On `149/149` (`100%`) base windows where `phaseScaledVar` passes at `L`, both `S_mono(x; L) == p_adm` and `M_mono(x; L) ≥ 1` hold unconditionally.
- **Exact Zero Reversal (`R14-POS-TP2`):** Across all `915` fixed-`L` `Plog`-aligned extensions (`36` `phaseScaledVar` reversals) and all `22,275` single-twin + multi-twin addition perturbations (`3,453` `phaseScaledVar` reversals), BOTH `S_mono` and `M_mono` achieve strictly **`0` reversals**.
- **Honest Scope Boundary (`R14-GUARD-TP2`):** Under proportional threshold increases `L_1 = round(L_0 · (w + Δ) / w) > L_0` (`846` extensions), `S_mono`/`M_mono` still report `28` threshold dips (`3.31%`, vs. `44` for `phaseScaledVar`), cleanly distinguishing genuine local prime-gap deserts on a single residue rail from eliminated variance-spike artifacts. Moreover, certifying `S_mono`/`M_mono` unconditionally requires per-rail occupancy lower bounds rather than raw `L²` dispersion alone.

---

## 3. Section C (`Wall 2C`) — Large-Scale 2D Complex OMC `ℤ[i] × ℤ[ω]` × QAM-`FPSK` + `NativeOmegaV4` + `RMHB` Aliasing Matrix `‖E_A‖_max`

### 3.1 Multi-Scale Separation: All True `R5 ↔ R7` Twins vs. All `R12-GUARD-TP1` Fake Twins (`LPF > 29`, `Ω` Even `≥ 2`)

| Scale `N` | True Twins | Fake Twins (`Ω` even, `LPF>29`) | True Pass (`r₂/4=2 ∧ r₃/6=2`) | Fake Leaks | Disjoint Fake Eliminations (`0/0` · `0/≥4` · `≥4/0` · `≥4/≥4`) | `∑ i^{Ω_a+Ω_b}` (True vs. Fake) | `RMHB` `‖E_A‖_max` (1D `q≤29` vs. Emp. Res. vs. 2D OMC+`Ω`) |
|---:|---:|---:|---:|---:|---|---|---|
| `50,000` | `352` | `94` | `352` (`100.0%`) | **`0`** (`0.0%`) | `21` · `30` · `21` · `22` | `-352` vs. `+94` | `1.0` (`0.989403`) vs. **`0.0`** |
| `200,000` | `1,067` | `565` | `1,067` (`100.0%`) | **`0`** (`0.0%`) | `167` · `146` · `119` · `133` | `-1,067` vs. `+565` | `1.0` (`0.996360`) vs. **`0.0`** |
| `500,000` | `2,246` | `1,609` | `2,246` (`100.0%`) | **`0`** (`0.0%`) | `420` · `453` · `357` · `379` | `-2,246` vs. `+1,609` | `1.0` (`0.997983`) vs. **`0.0`** |
| `1,000,000` | `4,046` | `3,461` | `4,046` (`100.0%`) | **`0`** (`0.0%`) | `905` · `940` · `803` · `813` | `-4,046` vs. `+3,461` | `1.0` (`0.999298`) vs. **`0.0`** |

- **Channel 1 (`ℤ[i] × ℤ[ω]` 2D Complex OMC + Two-Directional QAM-`FPSK`):**
  - Across ALL `4,046` true `R5 ↔ R7` twins `≤ 1,000,000`, constructive `#016`-norm-pulse enumeration confirms `r_2(a)/4 == 2 AND r_3(b)/6 == 2` at **`100.0%`**.
  - Across ALL `3,461` `R12-GUARD-TP1` `Ω`-even `LPF > 29` fake twins `≤ 1,000,000`, leakage is strictly **`0.0%` (`0` leaks)** with **`0` square hits** (`r_2/4 ∉ {1, 3}`, `r_3/6 ∉ {1, 3}` — `R5`/`R7` square-immunity!). At `N = 1,000,000`, `2,648` (`76.51%`) have at least one norm-empty arm (`905` both `0`, `940` `r_2=0 ∧ r_3/6 ≥ 4`, `803` `r_2/4 ≥ 4 ∧ r_3=0`) while the remaining `813` (`23.49%`) are eliminated specifically by two-directional opposite-angle `φ_1 ± φ_2` multi-arm multiplicity on both rings (`r_2(a)/4 ≥ 4 ∧ r_3(b)/6 ≥ 4`; marginals: `r_2=0`: `1,845`, `r_3=0`: `1,708`, `r_2/4 ≥ 4`: `1,616`, `r_3/6 ≥ 4`: `1,753`).
- **Channel 2 (`14A-M2` `qamOmegaSignal` / `NativeOmegaV4` `i^Ω` & `Model-B` `(-1)^Ω`):**
  - Complete multiplicativity of `qamOmegaSignal` with `Θ(n) = log n` verified to `4.965e-16` across `r ∈ {1, i, -1}`.
  - Exact discrete `GaussInt` quarter-turn rotor squaring `rotor(Ω)^2 == ((-1)^Ω, 0)` verified on every pair; `Model-B` separates `4,046/4,046` true twins `(-1, -1)` from `3,461/3,461` fake twins `(+1, +1)` at `100.0%`.
  - Below `N = 1,000,000`, since the smallest `LPF > 29` integer with `Ω = 4` is `31⁴ = 923,521 ≡ 1 (mod 12)` (`R1`) and the smallest on `R5`/`R7` is `31³ · 37 = 1,102,267 > 1,000,000`, every `Ω`-even `LPF > 29` fake twin has `Ω_a = Ω_b = 2` (`Ω_a + Ω_b ≡ 0 mod 4`), giving `100%` exact anti-phase `∑ i^{Ω_a + Ω_b} = +3,461` vs. `-4,046` on true twins (above `1,102,267`, `(4, 2)` pairs introduce `-1` terms in `i^{Ω_a + Ω_b}` while `Model-B` `(+1, +1)` stays `100%` disjoint forever).
- **Channel 3 (`14A-M2` Wang–Yan–Dai `RMHB` Aliasing Matrix `E_A = E^* E_1`):**
  - Verified in exact `Fraction` arithmetic: 1D small-modulus `q ≤ 29` Ramanujan/Fourier collocation has `E_1 = E` identically across all `4` fake classes (`‖E_A‖_max = 1.0`, `100%` fake leak; empirical `124`-bin residue-profile projection approaches `0.999298` at `1M`), whereas the decoupled 2D Complex OMC + Omega Signal (and each channel individually!) satisfies `E^* E = 1` and `E_A = E^* E_1 = 0` (`‖E_A‖_max = 0.0`, `0` leaks across all `4` scales).

### 3.2 Midpoint-Centered 2D Complex OMC 6-Cardinality Conservation (`13 S5-M1` / `14A-M2`)
For all `8` representative `R5 ↔ R7` twin midpoints `E_0 = p_1 + p_2 = 24m + 12` (`E_0 ≡ 0 mod 12`, simultaneously triggering `COMPLEX-OMC-GUARD-1` and `R12-GUARD-ZW1` on the 1D real axis with `W_1D = 0`), midpoint-centered 2D boxes recover `W_PA > 0` and conserve both exact 6-cardinality laws (`|P_low| = W + |A_miss|`, `W + |W_win| = |P_low| + |P_up| + |CC|`) in BOTH `ℤ[i]` and `ℤ[ω]`:

| Twin `(p_1, p_2)` | `M` (`E_0`) | `|W_win|` | `W_1D` (`ℤ[i]`/`ℤ[ω]`) | `ℤ[i]` `(|P_low|, |A_miss|, |CC|, W_PA)` | `ℤ[ω]` `(|P_low|, |A_miss|, |CC|, W_PA)` |
|---|---:|---:|---:|---|---|
| `(5, 7)` | `6` (`12`) | `275` | `0 / 0` | `(79, 37, 159, 42)` | `(107, 35, 133, 72)` |
| `(17, 19)` | `18` (`36`) | `625` | `0 / 0` | `(132, 76, 417, 56)` | `(173, 81, 371, 92)` |
| `(29, 31)` | `30` (`60`) | `625` | `0 / 0` | `(109, 43, 473, 66)` | `(148, 84, 393, 64)` |
| `(41, 43)` | `42` (`84`) | `625` | `0 / 0` | `(99, 69, 457, 30)` | `(129, 53, 443, 76)` |
| `(59, 61)` | `60` (`120`) | `625` | `0 / 0` | `(91, 43, 491, 48)` | `(124, 74, 427, 50)` |
| `(101, 103)` | `102` (`204`) | `625` | `0 / 0` | `(80, 56, 489, 24)` | `(115, 85, 425, 30)` |
| `(137, 139)` | `138` (`276`) | `625` | `0 / 0` | `(89, 67, 469, 22)` | `(106, 76, 443, 30)` |
| `(149, 151)` | `150` (`300`) | `625` | `0 / 0` | `(76, 38, 511, 38)` | `(102, 56, 467, 46)` |

### 3.3 Honest `Ω`-Odd (`≥ 3`) Square-Factor Boundary (`R14-GUARD-TP3`)
Up to `N = 1,000,000`, there are `30` composite `R5 ↔ R7` pairs with `LPF > 29` and BOTH `Ω(a), Ω(b) ≥ 3` odd, and `0/30` leak even non-primitive `(r_2/4 == 2 ∧ r_3/6 == 2)`. However, single-arm `Ω = 3` square-factor witnesses `a = 41 · 31² = 39,401 ≡ 5 (mod 12)` (`r_2(a)/4 = 2`, primitive `= 0`) and `b = 43 · 29² = 36,163 ≡ 7 (mod 12)` (`r_3(b)/6 = 2`, primitive `= 0`) explicitly confirm that non-primitive norm multiplicity `2` admits `p q²` composites; primitive `gcd = 1` eliminates them cleanly while unconditional prime certification retains `R8.1-GUARD-MIG1`'s `Q_band` non-circularity requirement.

---

## 4. Disjoint Run 14B Tags Summary (`R14-POS-TP*` / `R14-GUARD-TP*`)

- **`R14-POS-TP1`:** Wall 2A 3-Zone Outward Causal Wave-Expansion Split across all `27,966` prime pairs (`5 ≤ q_1 < q_2 ≤ 1,500`) on `R5 ↔ R7` and `R11 ↔ R1` (`X ∈ {100k, 300k, 600k, 1M}`): strictly `0` Zone-1 multi-period CRT collisions (`12 q_1 q_2 > X`), `0` LPF=`q` strikes in `[2q, q²)` (`0` squares on `R5 ↔ R7`), Zone-2 `F37` stride-drift `θ_mid(signed Cov_w) = 0.7956 / 0.9361 > θ*`, and Zone-3 full-wave `|Cov_w| ~ X^{-1.00}` / `signed ~ X^{-1.55..-1.92}` decay.
- **`R14-GUARD-TP1`:** Wall 2A finite-`X`/large-`Q` boundary: unweighted single-modulus `L¹` grows as `~Q^{+0.63}`, Pearson-standardized `mean |C_wave|` grows as `~Q^{+0.90}` via `√(q_1 q_2)` sparse-hit amplification in Zone 1, small-sample signed oscillations occur across zones, and lifting finite-`X` cancellation uniformly to `Q = 10^{24}` remains open.
- **`R14-POS-TP2`:** Wall 2B pure discrete monotone `Plog`-aligned functionals `S_mono(x; L)` and `M_mono(x; L)` reproduce `TP-GUARD-03` verbatim (`q = 13`, `[32k, 36k) → [32k, 36.4k)`, `+209 → -220` vs. `S_mono: 11 → 11`, `M_mono: 1 → 1`), strictly dominate `phaseScaledVar` (`149/149`), and achieve strictly `0` reversals across `305` `Plog`-aligned windows (`915` fixed-`L` extensions, `22,275` single/multi-twin perturbations vs. `36` / `3,453` `phaseScaledVar` reversals).
- **`R14-GUARD-TP2`:** Wall 2B scope boundary: `S_mono`/`M_mono` eliminate `100%` of fixed-`L` variance-spike reversals, while proportional `L_1 > L_0` jumps retain `28/846` genuine local-rail prime-gap desert dips, and unconditional analytic certification of `S_mono`/`M_mono` requires per-rail occupancy lower bounds rather than raw `L²` dispersion.
- **`R14-POS-TP3`:** Wall 2C decoupled 2D Complex OMC (`ℤ[i] × ℤ[ω]`) + `NativeOmegaV4`/`Model-B` + `RMHB` aliasing separation across `N ∈ {50k, 200k, 500k, 1M}`: `100.0%` true `R5 ↔ R7` twin pass (`4,046/4,046`), `0.0%` (`0/3,461`) `R12-GUARD-TP1` fake leak (`0` squares; exact 4-cell breakdown `905 / 940 / 803 / 813`), exact anti-phase rotor sum (`-4,046` vs. `+3,461`), exact 2D midpoint 6-cardinality conservation on `8/8` twin midpoints escaping `COMPLEX-OMC-GUARD-1` & `R12-GUARD-ZW1`, and exact `Fraction` `RMHB` `‖E_A‖_max` collapse from `1.0` (`0.999298` emp.) to `0.0`.
- **`R14-GUARD-TP3`:** Wall 2C `Ω`-odd (`≥ 3`) square-factor boundary (paired with `R8.1-GUARD-MIG1`): `p q²` composites (`41·31²`, `43·29²`) hit non-primitive `r_2/4 = 2` or `r_3/6 = 2` (eliminated by `gcd = 1` primitivity), while unconditional prime certification still requires `Q_band` non-circularity up to `√N`.
