# Findings `R12B-W1` — K-orial Discrete Calculus, `105/120/121` Class-3 Hybrid, 4-Class Gap Taxonomy, Mod-12 Separate Twin Lanes (`R5 ↔ R7`, `R11 ↔ R1`) & `R11-GUARD-T3` Graded Quadrature / Collar Analysis

- **Run ID:** `Run12B-Step45-Mod12Class4-ComplexOMC-ERH3D-Lab-R12B-W1`
- **Lean Anchor Alignment:** `12A` `L1` (`Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean`), `#044` `FibonacciGearTransitions`, `#045` `LucasLimiters`, `#097` `OvercomingSelbergParity`
- **Script:** `research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w1_mod12_class4_korial_and_graded_twin_theta.py` (pure Python 3 stdlib, `NFF-LAW-2c+` compliant)
- **Runtime (`OPENBLAS_NUM_THREADS=1 python3 -B`):** `89.1797 s` (Run 1) / `84.8984 s` (Run 2), strictly `< 180 s`
- **Receipt:** `research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/receipt_r12b_w1.json` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)
- **Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `fcc9a59237274027fffd60106d17716b65de8d837dc8ff34141a0d4571fc8f79`
- **`NFF-LAW-2c+` Audit (`--mode eft`):** `PASS` (`0` violations on script and receipt)

---

## 0. Native EFT Operator Receipts (`#016` / `#020` Pulses & `#013` Wave-Shear)

All `10` counters in `native_operator_receipts` are strictly positive non-boolean integers totaling `47,968,021`:

- `b_pulse_z_calls`: `47,496,967`
- `omega_parity_control_checks`: `308,213`
- `wave_shear_013_checks`: `149,440` (`A = 5040` and `A = 720` live `(t_wave, r_slot, u_cof, rem)` transport)
- `gap_taxonomy_and_lucas_fib_checks`: `10,268`
- `korial_calculus_and_105_120_121_checks`: `1,535`
- `tdm_endpoint_pulse_checks`: `1,416`
- `character_phase_collar_checks`: `76`
- `graded_quadrature_zd_checks`: `58`
- `mod12_4rail_and_twin_checks`: `24`
- `fft_major_minor_checks`: `24`

---

## 1. Part (A) — K-orial Calculus, `105/120/121` Class-3 Hybrid & 4-Class Gap Taxonomy

### 1.1 K-orial Discrete Calculus (`L1` Alignment)
All exact `ℕ`/`ℤ` K-orial identities from `ZeroOracleShadowWeaveAndKorialCalculusBridge.lean` (§4) are verified strictly via `#016` `b_pulse_z` (`b_pulse_z(q, x)` in Python vs. `b_pulse_z x q` in Lean):
- **`korial_eq_factorial_mul_choose` & `factorial_dvd_korial`:** `180/180` pairs (`a ∈ 1..20, L ∈ 0..8`) satisfy `K(a, L) = L! · C(a+L-1, L)` and `b_pulse_z(L!, K(a, L)) == 1`.
- **`korial_newtonian_diff`:** `160/160` pairs (`a ∈ 1..20, L ∈ 1..8`) satisfy `K(a+1, L) - K(a, L) = L · K(a+1, L-1)`.
- **`M1` `korial_corner_swap`:** `1,040/1,040` triples (`0 ≤ a ≤ b ≤ 15, L ∈ 0..7`) satisfy `K(b, L) - K(a, L) = (b - a) ∑_{m < L} K(b, m) K(a+m+1, L-1-m)`.
- **`korial_shifted_zero_block`:** `297/297` triples (`a ∈ 2..12, L ∈ 2..7, j < L`) satisfy `b_pulse_z(a+j, K(a, L)) == 1`, `b_pulse_z(a+j, K(a, L) + (a+j)) == 1`, and `b_pulse_z(a+j, K(a, L) - (a+j)) == 1`.
- **Half-Factorial K-orials & Switches:** Verified `K(4,4) = 840 = 7!/3!` (`rad 210`), `K(6,6) = 332,640 = 11!/5!` (`rad 2310`), `K(7,7) = 8,648,640 = 13!/6!` (`rad 30,030`), Length-3 parity switch `K(17,3) = 5,814 ≡ 6 (mod 12)` vs. `K(11,3) = 1,716 ≡ 0 (mod 12)`, and `K(4,4) = 840` Channel-Isolation Switch at `q = 11` (`E = 720 → -11`, `E = 770 → 110`).

### 1.2 Exact `105 / 120 / 121` Class-3 Hybrid Decomposition of Width-`14` Gap `113..127`
Strictly via `#016` `b_pulse_z` + `#013` `A = 210` Wave-Shear (`odd_lpf_word = [5, 3, 7, 11, 3, 5]`, `wheel_2310_interior_survivors = 0`, matching `oddPvenLabeledGapPolynomial_113_127_witness`):
- **`120 = 5! = K(2, 4) = K(1, 5)` (Class-1 Sequential Core):** Covers `11/13` interior composites (`114..118 = 120 - {6..2}`, `120`, `122..126 = 120 + {2..6}`) via `b_pulse_z(|x - 120|, 120) == 1`.
- **`105 = 3 · 5 · 7` (`7#/2` Primorial Phase Bridge):** Bridges the `-1` shoulder `119 = 105 + 14 = 7 · 17` via `b_pulse_z(7, 105) == 1` and `b_pulse_z(7, 119) == 1`.
- **`121 = 11²` (Class-2 Non-Sequential Square-Onset Cap):** Plugs the `+1` shoulder `120 + 1 = 121` via `b_pulse_z(11, 121) == 1` and `b_pulse_z(11, 11) == 1`.

### 1.3 Jesse's 4-Class Gap Taxonomy Across `Flog` / `Plog` Waves & Goldbach Dead-Zones
*(Note: The 4-Class Taxonomy is a Run 12B probe framework defined on top of `L1` K-orial anchors and `#016` LPF owners, not yet a named Lean definition in `v1.19.0`.)*

| Wave / Window | Range | Wheel `p` | Gaps | `Class 1` Seq | `Class 2` CRT | `Class 3` Hybrid | `Class 4` Harmonic | Max Gap (`[p_a, p_b]`, Class) |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `Flog_6!_720` | `[2, 720]` | `5` | `127` | `60` | `47` | `20` | `0` | `18` (`[523, 541]`, `Class_3_Hybrid`) |
| `Plog_11#_2310_w0` | `[2, 2310]` | `11` | `342` | `140` | `125` | `75` | `2` | `34` (`[1327, 1361]`, `Class_3_Hybrid`) |
| `Plog_11#_2310_w1` | `[2310, 4620]` | `11` | `279` | `92` | `104` | `77` | `6` | `30` (`[4297, 4327]`, `Class_3_Hybrid`) |
| `Flog_7!_5040` | `[2, 5040]` | `7` | `674` | `250` | `246` | `165` | `13` | `34` (`[1327, 1361]`, `Class_3_Hybrid`) |
| `Plog_13#_30030_w0` | `[2, 30030]` | `13` | `3,247` | `936` | `1,238` | `1,014` | `59` | `52` (`[19609, 19661]`, `Class_3_Hybrid`) |
| `Plog_13#_30030_w1` | `[30030, 60060]` | `13` | `2,813` | `685` | `1,014` | `1,027` | `87` | `72` (`[31397, 31469]`, `Class_3_Hybrid`) |
| `Plog_13#_near_6!sq` | `[518400, 548430]` | `13` | `2,259` | `473` | `735` | `941` | `110` | `88` (`[544279, 544367]`, `Class_3_Hybrid`) |

Bilateral Goldbach `PA-PA` dead-zone runs across `11` targets (`720..724`, `2310..2314`, `5040..5044`, `30030..30034`) likewise transition from `Class 2`/`Class 3` dominance at `6!` (`E = 720`: `W = 39`, `36` dead-zones `[4, 16, 14, 2]`) to `Class 3`/`Class 4` dominance at `13#` (`E = 30,030`: `W = 905`, `840` dead-zones `[59, 255, 453, 73]`; `E = 30,032`: `W = 225`, `225` dead-zones `[0, 28, 184, 13]`, max `151` odd slots; `E = 30,034`: `W = 224`, `224` dead-zones `[1, 27, 179, 17]`, max `164` odd slots).

### 1.4 `LucasLimiters` (`#045`) & `FibonacciGearTransitions` (`#044`) on First-Incidence Gaps (`≤ 2,000,000`)
Verified `F_{n+4}^2 - F_n^2 = 3 F_{n+2} L_{n+2}`, `L_{n+1} = F_n + F_{n+2}`, stride-`(6, 12)` recurrence `g_{j+2} = 322 g_{j+1} - g_j + 320`, and `48` `unconditional_four_step_lucas_escape` witnesses (`2 L_{n+2}`). Across all `20` first-incidence prime gaps up to `2,000,000` (`g = 1` at `2..3` through `g = 132` at `1,357,201..1,357,333`), every gap midpoint decomposes exactly as `M = F_{k+1} + s` (`0 ≤ s < F_k`), and the normalized gap/shell ratios `g / F_k` and `g / (2 L_{k+2})` decay monotonically from `1.0` / `0.090909` (`g = 2`, `k = 3`) to `0.000159` / `0.000014` (`g = 132`, `k = 30`, `F_31 = 1,346,269`, `2 L_32 = 9,741,694`).

---

## 2. Part (B) — Mod-12 Separate Twin Lanes (`R5 ↔ R7`, `R11 ↔ R1`), Fourier Cross-Correlation & Selberg `Ω`-Parity Controls

### 2.1 Explicit 4-Rail Prime Counts & Square-Immunity (`R1, R5, R7, R11`)
At `N = 2,000,000` (`148,933` primes via `A = 5040` Wave-0-to-Wave-`t` + `#016` `b_pulse_z`):
- `pi_R1 = 37,180` (`221` prime-square hits `p^2 ≤ 2M`), `pi_R5 = 37,236` (`0` square hits), `pi_R7 = 37,232` (`0` square hits), `pi_R11 = 37,283` (`0` square hits) (`+ 2` for `{2, 3}`).
- **Asserted `0` prime-square hits on `R5`, `R7`, and `R11` at every scale `N ∈ {120_000, 500_000, 1_000_000, 2_000_000}`.**

### 2.2 Strictly Separate Mod-12 Twin Lanes vs. Mod-12 Euler Factor (`∏_{p ≥ 5} p(p-2)/(p-1)^2 = 0.88021578`)

| Scale `N` | Lane | Cells `M` | `pi_-` | `pi_+` | Twins | `E_indep` | `Twins / E_indep` | Ratio / Euler (`0.880216`) | Pearson `rho(P_-, P_+)` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `120,000` | `R5 ↔ R7` (`12m+5,7`) | `10,000` | `2,832` | `2,841` | `702` | `804.5712` | `0.872514` | `0.991251` | `-0.050480` |
| `120,000` | `R11 ↔ R1` (`12m-1,+1`) | `9,999` | `2,833` | `2,793` | `721` | `791.3360` | `0.911117` | `1.035107` | `-0.034793` |
| `500,000` | `R5 ↔ R7` (`12m+5,7`) | `41,667` | `10,402` | `10,404` | `2,246` | `2,597.3170` | `0.864738` | `0.982416` | `-0.045008` |
| `500,000` | `R11 ↔ R1` (`12m-1,+1`) | `41,666` | `10,401` | `10,329` | `2,318` | `2,578.4076` | `0.899005` | `1.021346` | `-0.033443` |
| `1,000,000` | `R5 ↔ R7` (`12m+5,7`) | `83,333` | `19,611` | `19,667` | `4,046` | `4,628.2930` | `0.874188` | `0.993152` | `-0.038792` |
| `1,000,000` | `R11 ↔ R1` (`12m-1,+1`) | `83,333` | `19,654` | `19,564` | `4,122` | `4,614.1487` | `0.893339` | `1.014909` | `-0.032821` |
| `2,000,000` | `R5 ↔ R7` (`12m+5,7`) | `166,667` | `37,236` | `37,232` | `7,370` | `8,318.2079` | `0.886008` | `1.006581` | `-0.032792` |
| `2,000,000` | `R11 ↔ R1` (`12m-1,+1`) | `166,666` | `37,283` | `37,180` | `7,500` | `8,317.1249` | `0.901754` | `1.024469` | `-0.028260` |

### 2.3 Discrete Fourier Major-Arc (`M`, `q ≤ 29, r = 2`) vs. Minor-Arc (`m`) Cross-Correlation & Selberg `Ω`-Parity Controls
On the dyadic prefix `L_fft = 131,072` at `N = 2,000,000` (exact Parseval error `≤ 2.494e-9`):

| Signal (`N = 2M, L_fft = 131,072`) | `Pairs_L` | `E_indep_L` | `Ratio_L` | `int_Major_M` (`AC Sing.`) | `int_Minor_m` | `Minor L^2 Env.` | `|int_m| / Env.` | `Major / Pairs` |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| **`R5 ↔ R7` Primes (`Ω=1`)** | `6,003` | `6,794.0912` | `0.883562` | `6,025.2297` (`-768.8615`) | `-22.2297` | `14,789.8436` | `0.001503` | `1.003703` |
| **`R11 ↔ R1` Primes (`Ω=1`)** | `6,085` | `6,771.3187` | `0.898643` | `5,980.9688` (`-790.3499`) | `+104.0312` | `14,776.8629` | `0.007040` | `0.982904` |
| `Ctrl: R5 ↔ R7` (`Ω=2` bilat.) | `12,498` | `13,796.1615` | `0.905904` | `12,520.0328` (`-1276.1287`) | `-22.0328` | `18,225.7915` | `0.001209` | `1.001763` |
| `Ctrl: R5 ↔ R7` (`Chen 1+2`) | `8,786` | `9,684.3121` | `0.907240` | `8,772.2677` (`-912.0445`) | `+13.7323` | `15,338.7998` | `0.000895` | `0.998437` |
| **`Ctrl: R5 ↔ R7` (`Ω` even, `LPF>29`)** | `5,675` | `6,434.9188` | `0.881907` | `5,682.9673` (`-751.9515`) | `-7.9673` | `14,080.1899` | `0.000566` | `1.001404` |
| `Ctrl: R11 ↔ R1` (`Ω=2` bilat.) | `12,711` | `13,834.0950` | `0.918817` | `12,596.2210` (`-1237.8740`) | `+114.7790` | `18,244.7938` | `0.006291` | `0.990970` |

**Honest Structural Contrast (`R12-GUARD-TP1`):** `Ctrl: R5 ↔ R7 (Ω even, LPF > 29)` reproduces primes almost identically in density (`37,239 / 37,209` vs. `37,236 / 37,232`), twin-pair counts (`7,343` vs. `7,370` at `2M`), Euler ratio (`0.883237` vs. `0.886008`), Pearson correlation (`-0.033578` vs. `-0.032792`), and Fourier Major-Arc dominance (`100.14%`, minor cancellation `0.000566`). This directly confirms in Fourier space why Major/Minor decomposition alone does not separate `Ω = 1` from `Ω`-even rough composites (`OSP-01` / `R5-GUARD-T2`), requiring discrete EFT asymmetry (`OSP-02`–`OSP-06`, Mod-12 square immunity) rather than parity-blind harmonic weighting.

---

## 3. Part (C) — `R11-GUARD-T3` Graded Quadrature Resolution & Mod-12 / `R5 ↔ R7` Character-Phase Collar Test

### 3.1 Exact `R11-GUARD-T3` Graded `16`-pt Gauss–Legendre Convergence (`n_dec = 60` vs. `80`)
Using pure-stdlib `16`-pt Gauss–Legendre quadrature geometrically graded on `t = 1 - u_sig ∈ [0, 1]` (`ratio = 0.5`) plus fine `gam` panels on `[0, 0.05]` and `[0.05, 0.5]`, `n_dec = 60` and `n_dec = 80` achieve **`max_relative_diff = 0.0` (`< 1e-8`)** across all `11` benchmarks:

| Benchmark (`dh_boundary_42`, `eval_zd_mixture`) | `n_dec = 60` | `n_dec = 80` | Rel. Diff | `R11-GUARD-T3` Reference |
|---|---:|---:|---:|---|
| `(24, 1e-3, σ_v = 4.0)` `DH` (`A = 2.00`) | `282.66823318` | `282.66823318` | `0.0` | `282.6682` |
| `(24, 1e-3, σ_v = 4.0)` `GRH60b` (`A = 2.40`) | `283.11839285` | `283.11839285` | `0.0` | `283.1184` |
| `(12, 1e-4, σ_v = 1.0)` `GRH60b` (`vs_siegel = True`) | `531.56652473` | `531.56652473` | `0.0` | `531.5665` |
| `(12, 1e-4, σ_v = 1.0)` `GRH60b` (`vs_siegel = False`) | `1464.03860208` | `1464.03860208` | `0.0` | `1464.0386` |
| `(12, 1e-4, σ_v = 1.0)` `DH` (`True` / `False`) | `530.90966812` | `530.90966812` | `0.0` | (`1463.20018181` False) |
| `(24, 1e-3, σ_v = 64.0)` `DH` (clamped `500`) | `73.81705181` | `73.81705181` | `0.0` | `73.8171` |
| `(24, 1e-3, σ_v = 96.0)` `DH` (clamped `500`) | `60.81869748` | `60.81869748` | `0.0` | `60.8187` |
| `(24, 1e-3, σ_v = 96.0)` `GRH60b` (clamped `500`) | `61.25200461` | `61.25200461` | `0.0` | `61.2524` |
| Critical collar exponent `θ*` (`DH` / `GRH60b`) | `0.12266276` / `0.12464174` | `0.12266276` / `0.12464174` | `0.0` | `0.12266` / `0.12464` |

### 3.2 Un-Clamped `σ_v ≥ 64` Saddle-Wall Audit (`R12-GUARD-TP2`)
In `probe_r11_w2`'s `eval_zd_mixture`, `arg_re = 0.5 * σ_v^2 * (om^2 - gam^2)` is clamped at `500.0` *before* adding `zd_arg = (A log_qt - u_y) * om`. For `σ_v = 96.0`, `0.5 * 96^2 * 0.25 = 1152.0 > 500.0` near `om = 0.5`, artificially capping `|Φ_Gauss|` and dropping `k_req(96)` from the true saddle wall `k_deep = 4 + 96^2 / (2 · 24 ln 10) = 87.3845` to `60.8187`. Removing the pre-clamp (`clamp_phi_500 = False`) yields the true un-clamped values:
- `σ_v = 64.0`: `73.8171` (`DH`) / `74.2483` (`GRH60b`) (identical clamped vs. un-clamped)
- `σ_v = 80.0`: `66.3319` (`DH`) / `66.7640` (`GRH60b`) (minimum over tested grid; `k_deep = 61.9059`)
- `σ_v = 96.0`: `87.3865` (`DH`) / `88.2012` (`GRH60b`) (vs. `60.8187` / `61.2520` clamped)
- `σ_v = 128.0`: `151.9719` (`DH`) / `152.7874` (`GRH60b`) (vs. `77.4614` / `78.2746` clamped)

### 3.3 Mod-12 / `R5 ↔ R7` Character-Phase Averaging Collar Test (`N = 2,000,000`, `5 ≤ q ≤ 397`)

| `Q_max` | `#q` | Single-Mod `L^1` Discrep. (`R5`) | Mean `|rho_shift(R5↔R7)|` | `|Avg rho_shift|` | Mean `|chi_q(R5)|` | `|Avg chi_q(R5)|` | `|Avg chi_q(R5)·chi_q(R7)|` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `19` | `6` | `0.003760` | `0.445936` | `0.082855` | `0.001137` | `0.000761` | `1.103861e-06` |
| `47` | `13` | `0.007146` | `0.263722` | `0.066599` | `0.001202` | `0.000244` | `7.976806e-07` |
| `97` | `23` | `0.011323` | `0.206244` | `0.002183` | `0.001688` | `0.000320` | `8.472099e-07` |
| `199` | `44` | `0.018792` | `0.150249` | `0.011536` | `0.001646` | `0.000260` | `1.386077e-07` |
| `397` | `76` | `0.027992` | `0.103085` | `0.009044` | `0.002032` | `0.000176` | `1.388010e-07` |

- **Fitted empirical exponents (`Q^{-theta_emp}`):**
  - Unweighted single-modulus `L^1` discrepancy (`R5`): `theta_emp = -0.66315` (grows as `~Q^{0.66}`, zero collar saving without cross-moduli averaging).
  - Cross-moduli mean `|rho_shift(R5 ↔ R7)|`: `theta_emp = 0.46520`; signed avg `rho_shift`: `0.83616`; signed avg `chi_q(R5)`: `0.39058`; signed avg `chi_q(R5)·chi_q(R7)`: `0.77410` — all exceeding `θ* = 0.12266` (`DH`) / `0.12464` (`GRH60b`) in the finite `Q ≤ 397 ≪ √(2M)` regime (`R12-GUARD-TP3`: extending this empirical finite-`N` `Q ≪ √N` cancellation unconditionally to the uniform `Q ~ y^{1/6}` zero-density collar at `Q = 10^{24}` remains open).

---

## 4. New Run 12B Tags Summary (`R12-POS-*` / `R12-GUARD-*`, Disjoint from `223` Registry Rules)

- **`R12-POS-GB1`:** Exact `105/120/121` Class-3 Hybrid decomposition of `113..127` (`11/13` `5!`-core + `105+14` + `11^2`), `1,677` K-orial calculus identities (`L1`), 4-Class Gap Taxonomy across `6!`–`13#` waves/Goldbach dead-zones, and `#044`/`#045` Lucas–Fibonacci envelope bounds on all `20` first-incidence gaps `≤ 2M`.
- **`R12-POS-TP1`:** Strict separation of `R5 ↔ R7` (`7,370` twins at `2M`, `ratio = 0.886008`, `100%` bilateral square-immune) and `R11 ↔ R1` (`7,500` twins, `ratio = 0.901754`, `0` squares on `R11`) with exact Parseval major-arc dominance (`~100%`) and `O(10^{-3})` minor-arc cancellation.
- **`R12-GUARD-TP1`:** Selberg `Ω`-parity equivalence in Fourier space: `Ω`-even `LPF > 29` replicates prime density (`37,239/37,209`), twin-like pairs (`7,343` vs. `7,370`), Euler ratio (`0.883237`), and `0.000566` minor-arc cancellation, confirming `OSP-01` (`R5-GUARD-T2`).
- **`R12-POS-TP2`:** Pure-stdlib geometrically graded `16`-pt GL (`n_dec = 60` vs. `80`, `max_rel_diff = 0.0 < 1e-8`) resolves `R11-GUARD-T3`, confirming `282.6682`/`283.1184`, `531.5665`/`1464.0386`, and invariant `θ* = 0.12266`/`0.12464`.
- **`R12-GUARD-TP2`:** `eval_zd_mixture`'s `arg_re > 500` pre-clamp artificially suppresses `σ_v ≥ 96` (`60.8187` vs. true un-clamped `87.3865` DH / `88.2012` GRH60b saddle wall; true minimum shifts to `~66.33` at `σ_v = 80`), and `[0, 5]` `10`-panel `gam` slightly overstates `σ_v = 64` (`76.2752` vs. fine-`gam` `73.8171`).
- **`R12-GUARD-TP3`:** Mod-12 / `R5 ↔ R7` character-phase averaging yields `θ_emp ∈ [0.39058, 0.83616] > θ*` for `Q ≤ 397 ≪ √(2M)` while unweighted single-modulus `L^1` discrepancy gives `-0.66315`; proving the `Q^{-θ*}` collar saving uniformly at `Q = 10^{24}` remains open.
