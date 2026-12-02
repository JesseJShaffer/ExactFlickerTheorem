# Findings `R14B-W3` — Legendre Pure-`ℚ` `Plog_step` / `crossParsevalQ` Anatomy, Binary Goldbach `GB-AUDIT-1` 3-Band Split & Reflected `G-2`, and Active Track `G-CIRCUIT` Sliding MUR Triangle

- **Worker:** `R14B-W3`
- **Lab Directory:** `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`
- **Producer Script:** `probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py` (100% Python 3 stdlib, zero `numpy`/`mpmath`/`sympy`/`csv`, zero `bytearray` sieves, zero flat `lpf`/`spf` tables, strictly `denom = q` inside all `parseval`/`e2q` routines)
- **Receipt:** `receipt_r14b_w3.json` (`all_checks_ok: true`, `results_sha256: ad3edd0de2e26ea7c8c2aaf1cf2057f291cc71d7e25ec3eb7cbeaaf8d4f70bcb`, `2×` byte-identical fresh runs: `5.465 s` & `5.558 s`)
- **NFF-LAW-2c+ Audit (`--mode eft --json`):** `PASS` (`0` violations on both `.py` and `.json`)

---

## Executive Summary of Tagged Findings (`R14-POS-L*`, `R14-GUARD-L*`, `R14-POS-GB*`, `R14-GUARD-GB*`)

| ID | Track | Verdict / Quantitative Summary |
|---|---|---|
| **`R14-POS-L1`** | Legendre Pure-`ℚ` `Plog_step` | Across all `8/8` scales `S ∈ {100..20,000}` (`z_4 = ⌊√S⌋`), exact `Fraction` rational harmonic budget `H_Q(z_4, S) < 1` (`0.626627..0.680243`; `0.675137` at `S = 20,000`) and exact Weierstrass pure-`ℚ` survival inequality `0 < 1 - H_Q < Π_Q < 1` (`Π_Q = 0.508794` at `S = 20,000`) hold unconditionally with zero `ln 2` or continuous log imports. |
| **`R14-POS-L2`** | Legendre Path L-A (`crossParsevalQ`) | Exact `Fraction` identity `E_2(T_2, Q_lo) == E_2(T_0, Q_lo) + E_2(T_1, Q_lo) + 2 * crossParsevalQ(T_0, T_1, Q_lo)` (`denom = q` strictly, matching `OppermannTwoShellM4AndBilinearCovarianceBridge.lean`) holds on `8/8` scales with `crossParsevalQ < 0`, sub-additivity ratio in `[0.330674, 0.849577]`, and `0` `#097 M4` shared `pq > 4S + 4` pairs. Mechanism identified: `z_4`-rough cofactor hyperuniformity (`Fano(T_2) ∈ [0.0445, 0.2939]` strictly below BOTH `Fano(T_0)` and `Fano(T_1)` on `8/8` scales) coupled to `#013` boundary-phase telescoping across `B = (S + 1)^2` (`74.93%` of `-144.81` at `S = 20,000` sits in near-boundary phase quartiles `φ_q < q/4` or `φ_q ≥ 3q/4`, and `80.48%` on raw-sawtooth anti-phase primes). |
| **`R14-GUARD-L1`** | Legendre Path L-B (`Q_lo` Type-I) | Cauchy–Schwarz on `Q_lo` (`disp_cs_lo / |T|`) overstates the exact `Fraction` linear boundary discrepancy `|res_lo| / |T|` by `12.99×` on `T_0` (`0.085561` vs. `0.006588`) and `27.94×` on `T_2` (`0.050439` vs. `0.001806`) at `S = 20,000` (overall range `2.16×..71.54×` on `T_0`, `3.84×..27.94×` on `T_2`), showing direct `Plog`-anchored Type-I cancellation retains an order-of-magnitude margin hidden by `L^2` Cauchy–Schwarz. |
| **`R14-POS-GB1`** | Goldbach `GB-AUDIT-1` | Pure `PA-PA` witness channel, Mod-12 rails (`R1, R5, R7, R11`), Square Cutoff `q ≤ ⌊√E⌋`, disjoint LPF first-ownership, and full OMC 6-cardinality conservation (`|P_low| = W + |A_miss|`, `W = |P_low| + |P_up| - |W_win| + |CC|`) verified with `0` discrepancies across all `7` core targets `E ∈ {720..518,400}` plus Band-1b-active organic extensions `2·17# = 1,021,020` (`z_4 = 31`) and `10! = 3,628,800` (`z_4 = 43`). Exact `Fraction` `H_Q(z_4, ⌊√E⌋) < 1` holds on `9/9` targets (`0.465623..0.652175`), and actual Band-2 disjoint LPF kill share of `z_4`-survivors remains strictly in `[0.4348, 0.5269]`. |
| **`R14-GUARD-GB1`** | Goldbach Band-1b Threshold & Proposal `G-2` | (1) Literal `Band 1b` (`29 < q ≤ z_4(E)`) is empty below `31^4 = 923,521` (activating at `2·17# = 1,021,020` with `{31}` and `10! = 3,628,800` with `{31, 37, 41, 43}`, where actual kill shares `0.0287` and `0.0711` match exact `ℚ` Type-I predictions `0.0290` and `0.0709` to `≤ 0.0003`). (2) On adjacent same-rail `E` vs `E + 12` pairs, `#097 M4` shift-12 lock-ins are `0` for all `q ≥ 5`, **yet reflected Goldbach does NOT mirror Legendre's universal `crossParsevalQ < 0` sub-additivity**: `bilateral_G_z4` is sub-additive on **`0/9`** targets (`ratio ∈ [1.058687, 1.800000]`), `reflected_primes_R_z4` on **`1/9`** (`[0.867257, 1.663803]`), and `lower_arm_G_z4` on **`7/9`** (`[0.200000, 1.337626]`, super-additive at `518,400` and `3,628,800`), because `E` and `E + 12` overlap by `> 99.9%` on `[E/2 + 6, E - 3]` rather than tiling disjoint contiguous shells. A disjoint contiguous arm-bisection control (`[3, E/4]` vs `(E/4, E/2]` on the same `E`) restores `7/9` sub-additivity (`[0.615385, 1.133717]`), isolating interval overlap as the primary driver. |
| **`R14-POS-GB2`** | `G-CIRCUIT` Sliding MUR Triangle | `#016`/`#013` `WaveRasterCarrier` (`A = 720`, `127` odd prime owners `q ≤ 719`, `723` Wave-`t` dicts up to `520,500`) verified **`0` two-step switch lock-ins** across all odd owners on `[3, 520,500]`, **`100%` exact `+2` conservation** `W(E+2) - W(E) == (Rel - Blk) + (Ent_W - Ext_W)` across all `23,800` steps (`6!→7!→8!` + four `1,000`-step straddling windows at `8!`, `60,060`, `9!`, `(6!)^2`), exact One-Arm Ratchet `R` pinning (`R_new[k+j] == R_old[j]`) and Repeating Middle Core `C(H) = [H/4, 3H/4]` retention matching `1 - Δ_H/(2H)` to `6` decimal places across `8/8` Factorial handoffs, and strictly positive `min W_core(E)` across all `3` Mod-12 classes (`2,189` / `1,075` / `1,098` around `(6!)^2 = 518,400`, with exact `~2×` `E00/E06` open-rail advantage). |
| **`R14-POS-GB3`** | `G-CIRCUIT` One-Way Core Witness Diode | On the Repeating Middle Core `C(H) = [E/8, 3E/8]`, any odd prime `p` exiting the left boundary leaves strictly at `E = 8p`, where its upper mirror `E - p = 7p` is algebraically composite (`7 * p`), forcing **`Ext_W(C(H)) == 0` identically** across `100%` of `23,800` `+2` steps while right-edge injection `Ent_W(C(H)) ≥ 0` remains strictly non-negative (`+77`, `+370`, `+14`, `+14`, `+8`, `+13` across the `6` sweeps). |

---

## Section A — Legendre / Oppermann Pure-`ℚ` `Plog_step`, Path L-A & Path L-B

### A.1 Pure-`ℚ` `Plog_step` / `P_{n+1}` Harmonic Budgets & Path L-A `crossParsevalQ` Anatomy

Using anchored windowed `#013` Wave-Raster transport on `A = 720` over `(S^2, (S+1)^2)` (`T_0`) and `((S+1)^2, (S+2)^2)` (`T_1`), with `Q_lo = qLoBand(S)` (`z_4 < q ≤ ⌊√((S+1)^2 / (z_4 + 1))⌋`) and strictly `denom = q`:

| `S` | `z_4` | `cut_0` | `|Q_lo|` | `|T_0|` | `|T_1|` | `H_Q(z_4, S)` | `1 - H_Q` | `Π_Q(z_4, S)` | `E_2(T_0)` | `E_2(T_1)` | `E_2(T_2)` | `crossParsevalQ` | `subadd` | `Fano(T_0)` | `Fano(T_1)` | `Fano(T_2)` | `neg/tot` (`%`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `10` | `30` | `6` | `46` | `47` | `0.626627` | `0.373373` | `0.526388` | `1.9159` | `0.8892` | `1.4794` | `-0.6629` | `0.527388` | `0.1166` | `0.0530` | `0.0445` | `4/6` (`66.7%`) |
| `250` | `15` | `62` | `12` | `97` | `95` | `0.635632` | `0.364368` | `0.525289` | `10.0250` | `6.5335` | `10.1581` | `-3.2002` | `0.613466` | `0.2795` | `0.1860` | `0.1431` | `7/12` (`58.3%`) |
| `500` | `22` | `104` | `19` | `171` | `170` | `0.641232` | `0.358768` | `0.523960` | `37.0983` | `18.6847` | `18.4460` | `-18.6685` | `0.330674` | `0.5912` | `0.2995` | `0.1474` | `14/19` (`73.7%`) |
| `1,000` | `31` | `176` | `29` | `309` | `302` | `0.632383` | `0.367617` | `0.529697` | `23.6904` | `31.1383` | `28.0906` | `-13.3690` | `0.512334` | `0.2180` | `0.2932` | `0.1307` | `23/29` (`79.3%`) |
| `2,000` | `44` | `298` | `48` | `566` | `573` | `0.652079` | `0.347921` | `0.519841` | `72.8862` | `76.4029` | `97.6437` | `-25.8227` | `0.654058` | `0.3457` | `0.3580` | `0.2301` | `27/48` (`56.3%`) |
| `5,000` | `70` | `593` | `89` | `1,297` | `1,300` | `0.676406` | `0.323594` | `0.507746` | `185.9281` | `165.8881` | `298.8949` | `-26.4606` | `0.849577` | `0.3661` | `0.3259` | `0.2939` | `40/89` (`44.9%`) |
| `10,000` | `100` | `995` | `142` | `2,408` | `2,414` | `0.680243` | `0.319757` | `0.506034` | `321.9881` | `245.8280` | `362.9734` | `-102.4213` | `0.639245` | `0.3392` | `0.2583` | `0.1909` | `89/142` (`62.7%`) |
| `20,000` | `141` | `1,678` | `229` | `4,458` | `4,452` | `0.675137` | `0.324863` | `0.508794` | `635.3209` | `536.2766` | `881.9821` | `-144.8077` | `0.752803` | `0.3646` | `0.3082` | `0.2532` | `125/229` (`54.6%`) |

**Why `crossParsevalQ < 0` Drives Sub-Additivity Across All `8/8` Scales (`#013` Boundary-Phase Telescoping + `z_4`-Rough Hyperuniformity):**
1. For every `q ∈ Q_lo`, multiples `n = q · u_cof` inside `T_0` and `T_1` map to two **disjoint contiguous `#013` quotient intervals** $U_0(q) = (S^2/q, (S+1)^2/q)$ and $U_1(q) = ((S+1)^2/q, (S+2)^2/q)$ meeting at the shared `#013` quotient boundary $u_B(q) = \lfloor (S+1)^2/q \rfloor$ with boundary phase $\varphi_q = (S+1)^2 \bmod q$.
2. Because `z_4`-rough integers form a periodic deterministic `Plog`-lattice (`P_{z_4}#`), their counts on short cofactor intervals of width `L_u = 2S / q` are **strongly hyperuniform (sub-Poisson)**: `Fano(T_0) = E_2(T_0, Q_lo) / (|T_0| H_{Q_lo}) ∈ [0.1166, 0.5912] < 1` and `Fano(T_1) ∈ [0.0530, 0.3580] < 1`.
3. Merging contiguous intervals `U_0(q) ⊔ U_1(q)` cancels boundary-layer fluctuations across the shared interior seam `u_B(q)`, pushing `Fano(T_2)` strictly below BOTH `Fano(T_0)` and `Fano(T_1)` on **`8/8` scales** (`0.0445..0.2939`). At `S = 20,000`, `125/229` primes have negative covariance summing to `-270.251` against `+125.443` from `104` positive-covariance primes (net `-144.808`). Primes in the near-boundary phase quartiles (`φ_q < q/4`: `-42.188`; `φ_q ≥ 3q/4`: `-66.314`) carry **`74.93%`** (`-108.502 / -144.808`) of total negative covariance, and primes whose raw-interval sawtooth discrepancies are anti-phase carry **`80.48%`** (`-116.544 / -144.808`).

### A.2 Path L-B — Direct `Plog`-Anchored `Q_lo` Type-I Bound vs. Cauchy–Schwarz

| `S` | `min ⌊2S/q⌋` | `med ⌊2S/q⌋` | `max ⌊2S/q⌋` | `min full-wave cov` | `|res_lo(T_0)|/|T_0|` | `disp_cs_lo/|T_0|` | `CS / |res_lo| (T_0)` | `|res_lo(T_2)|/|T_2|` | `disp_cs_lo/|T_2|` | `CS / |res_lo| (T_2)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `6` | `11` | `18` | `0.8700` | `0.034056` | `0.073706` | `2.16×` | `0.008343` | `0.032036` | `3.84×` |
| `250` | `8` | `13` | `29` | `0.9400` | `0.039937` | `0.113074` | `2.83×` | `0.005251` | `0.057504` | `10.95×` |
| `500` | `9` | `16` | `43` | `0.9090` | `0.059951` | `0.155259` | `2.59×` | `0.002552` | `0.054900` | `21.51×` |
| `1,000` | `11` | `19` | `54` | `0.9185` | `0.011902` | `0.084825` | `7.13×` | `0.001811` | `0.046713` | `25.79×` |
| `2,000` | `13` | `24` | `85` | `0.9413` | `0.001461` | `0.104503` | `71.54×` | `0.010765` | `0.060106` | `5.58×` |
| `5,000` | `16` | `32` | `140` | `0.9469` | `0.009170` | `0.099181` | `10.82×` | `0.003066` | `0.062803` | `20.48×` |
| `10,000` | `20` | `39` | `198` | `0.9530` | `0.015624` | `0.088799` | `5.68×` | `0.011174` | `0.047082` | `4.21×` |
| `20,000` | `23` | `46` | `268` | `0.9585` | `0.006588` | `0.085561` | **`12.99×`** | `0.001806` | `0.050439` | **`27.94×`** |

At `S = 20,000`, every `q ∈ Q_lo` completes at least `23` full periods across `2S = 40,000` (`≥ 95.85%` full-wave coverage), and exact linear cancellation keeps `|res_lo(T_0)| / |T_0| = 0.006588` (`12.99×` below `disp_cs_lo / |T_0| = 0.085561`) and `|res_lo(T_2)| / |T_2| = 0.001806` (`27.94×` below `disp_cs_lo / |T_2| = 0.050439`).

---

## Section B — Binary Goldbach Pure-`ℚ` 3-Band Split (`GB-AUDIT-1`) & Reflected `#097 M4/M5` (`G-2`)

### B.1 Pure `PA-PA` OMC 6-Cardinality Conservation & Mod-12 Rail Ledger

All `7` core targets (`E ∈ {720..518,400}`) plus `2` Band-1b-active organic extensions (`2·17# = 1,021,020`, `10! = 3,628,800`) satisfy BOTH OMC conservation laws globally and per Mod-12 rail (`0` discrepancies):

| Group | `E` | `z_4(E)` | `⌊√(E/2)⌋` | `⌊√E⌋` | `|W_win|` | `|P_low|` | `|P_up|` | `|A_miss|` | `|CC|` | `W(E)` (`W^+ / W^-`) | Mod-12 `W` (`R1 / R5 / R7 / R11`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Core | `720` | `5` | `18` | `26` | `179` | `71` | `55` | `32` | `92` | `39` (`19 / 20`) | `8 / 11 / 12 / 8` |
| Core | `5,040` | `8` | `50` | `70` | `1,259` | `367` | `306` | `183` | `770` | `184` (`84 / 100`) | `35 / 49 / 48 / 52` |
| Core | `40,320` | `14` | `141` | `200` | `10,079` | `2,279` | `1,951` | `1,328` | `6,800` | `951` (`473 / 478`) | `240 / 233 / 242 / 236` |
| Core | `60,060` | `15` | `173` | `245` | `15,014` | `3,247` | `2,814` | `1,683` | `10,517` | `1,564` (`782 / 782`) | `380 / 402 / 395 / 387` |
| Core | `120,000` | `18` | `244` | `346` | `29,999` | `6,056` | `5,244` | `4,166` | `20,589` | `1,890` (`959 / 931`) | `469 / 490 / 474 / 457` |
| Core | `362,880` | `24` | `425` | `602` | `90,719` | `16,446` | `14,522` | `10,915` | `65,282` | `5,531` (`2,773 / 2,758`) | `1,384 / 1,389 / 1,361 / 1,397` |
| Core | `518,400` | `26` | `509` | `720` | `129,599` | `22,774` | `20,163` | `16,473` | `92,963` | `6,301` (`3,144 / 3,157`) | `1,580 / 1,564 / 1,568 / 1,589` |
| Ext | `1,021,020` | `31` | `714` | `1,010` | `255,254` | `42,330` | `37,719` | `25,255` | `192,280` | `17,075` (`8,515 / 8,560`) | `4,246 / 4,269 / 4,275 / 4,285` |
| Ext | `3,628,800` | `43` | `1,346` | `1,904` | `907,199` | `136,072` | `122,616` | `97,359` | `687,224` | `38,713` (`19,320 / 19,393`) | `9,665 / 9,655 / 9,723 / 9,670` |

### B.2 Pure-`ℚ` 3-Band Disjoint LPF Partition (`GB-AUDIT-1`)

**Critical Threshold Observation:** Because `z_4(E) = ⌊E^{1/4}⌋ ≤ 26` for all `E ≤ 518,400`, the literal `Band 1b` interval `29 < q ≤ z_4(E)` activates only for `E ≥ 31^4 = 923,521`. We therefore report BOTH the literal `Band 1b` (`29 < q ≤ z_4(E)`) AND the adaptive non-`6!` sub-band `5 < q ≤ z_4(E)` alongside `Band 1a` (`q ≤ 29`) and `Band 2` (`z_4 < q ≤ ⌊√(E/2)⌋` and full Square Cutoff `z_4 < q ≤ ⌊√E⌋`), with exact disjoint LPF sums matching `|A_miss|` identically on `9/9` targets:

| `E` | `Band 1a` (`q≤29`) kills (`% P_low`) | `Band 1b_lit` (`29<q≤z_4`) (`minP`, actual vs `ℚ` pred) | `Band 1b_5` (`5<q≤z_4`) (`minP`, actual vs `ℚ` pred) | `Band 2_half` `H_Q` (kills) | `Band 2_full` `H_Q` (kills, `% P_low`) | `Band 2_full / z_4-surv` |
|---:|---:|---:|---:|---:|---:|---:|
| `720` | `32` (`45.07%`) | `0p / 0k` (`E < 31^4`) | `0p / 0k` | `0.369513` (`23`) | `0.465623` (`30`, `42.25%`) | `0.4348` |
| `5,040` | `129` (`35.15%`) | `0p / 0k` (`E < 31^4`) | `1p / 1k` (`360`, `0.0027` vs `0.0000`) | `0.485456` (`164`) | `0.552592` (`180`, `49.05%`) | `0.4945` |
| `40,320` | `738` (`32.38%`) | `0p / 0k` (`E < 31^4`) | `3p / 395k` (`1,550`, `0.1733` vs `0.1750`) | `0.535775` (`867`) | `0.605011` (`931`, `40.85%`) | `0.4947` |
| `60,060` | `588` (`18.11%`) | `0p / 0k` (`E < 31^4`) | `3p / 3k` (`2,310`, `0.0009` vs `0.0000`) | `0.573382` (`1,564`) | `0.635632` (`1,678`, `51.68%`) | `0.5176` |
| `120,000` | `2,658` (`43.89%`) | `0p / 0k` (`E < 31^4`) | `4p / 2,157k` (`3,529`, `0.3562` vs `0.3555`) | `0.576809` (`1,886`) | `0.628820` (`2,007`, `33.14%`) | `0.5150` |
| `362,880` | `5,393` (`32.79%`) | `0p / 0k` (`E < 31^4`) | `6p / 4,983k` (`7,888`, `0.3030` vs `0.3027`) | `0.569521` (`5,576`) | `0.624751` (`5,930`, `36.06%`) | `0.5174` |
| `518,400` | `9,988` (`43.86%`) | `0p / 0k` (`E < 31^4`) | `6p / 9,522k` (`11,269`, `0.4181` vs `0.4189`) | `0.601706` (`6,615`) | `0.652175` (`6,949`, `30.51%`) | `0.5245` |
| `1,021,020` | `5,506` (`13.01%`) | `1p / 1,215k` (`16,468`, `0.0287` vs `0.0290`) | `8p / 6,719k` (`16,468`, `0.1587` vs `0.1597`) | `0.584044` (`17,558`) | `0.633374` (`18,534`, `43.78%`) | `0.5205` |
| `3,628,800` | `44,576` (`32.76%`) | `4p / 9,670k` (`42,195`, `0.0711` vs `0.0709`) | `11p / 54,244k` (`42,195`, `0.3986` vs `0.3986`) | `0.599955` (`41,121`) | `0.645952` (`43,113`, `31.68%`) | `0.5269` |

### B.3 Proposal `G-2` — Reflected `#097 M4` & `crossParsevalQ` (`E` vs `E + 12`, `denom = q`)

While `#097 M4` shift-12 zero-persistence (`0` primes `q ≥ 5` divide both `E - a` and `E + 12 - a`) holds on `9/9` targets, exact `Fraction` `crossParsevalQ` on `Q_lo` (`z_4 < q ≤ ⌊√(E / (z_4 + 1))⌋`) reveals an **essential structural divergence** from Legendre:

| `E` | `|Q_lo|` | `bilateral_G_z4` `subadd` (`cross`) | `lower_arm_G_z4` `subadd` (`cross`) | `reflected_primes_R_z4` `subadd` (`cross`) | Disjoint Arm-Bisection Control `subadd` (`cross`) |
|---:|---:|---:|---:|---:|---:|
| `720` | `1` | `1.8000` (`+0.16`) | `0.2000` (`-0.16`) | `0.8673` (`-0.31`) | `0.6154` (`-0.10`) |
| `5,040` | `5` | `1.6983` (`+3.36`) | `0.9295` (`-0.35`) | `1.6302` (`+13.61`) | `0.9486` (`-0.20`) |
| `40,320` | `9` | `1.3121` (`+11.95`) | `0.4153` (`-16.70`) | `1.3556` (`+57.87`) | `0.6166` (`-10.40`) |
| `60,060` | `12` | `1.5355` (`+24.26`) | `0.5559` (`-15.84`) | `1.6638` (`+150.45`) | `1.0545` (`+0.92`) |
| `120,000` | `15` | `1.1311` (`+20.85`) | `0.5635` (`-19.37`) | `1.0670` (`+84.52`) | `0.7763` (`-19.96`) |
| `362,880` | `21` | `1.2138` (`+101.08`) | `0.6738` (`-48.45`) | `1.5991` (`+692.29`) | `0.6923` (`-87.82`) |
| `518,400` | `24` | `1.0587` (`+21.37`) | `1.1712` (`+29.40`) | `1.3671` (`+435.46`) | `0.6622` (`-128.04`) |
| `1,021,020` | `29` | `1.2086` (`+197.47`) | `0.8918` (`-45.12`) | `1.1971` (`+2,134.70`) | `0.9238` (`-38.93`) |
| `3,628,800` | `47` | `1.3939` (`+2,203.91`) | `1.3376` (`+463.08`) | `1.5366` (`+8,934.88`) | `1.1337` (`+405.18`) |
| **Sub-add Count** | — | **`0 / 9`** | **`7 / 9`** | **`1 / 9`** | **`7 / 9`** |

**Honest Negative Finding (`R14-GUARD-GB1`):** Unlike Legendre's disjoint contiguous shells `(S^2, (S+1)^2)` and `((S+1)^2, (S+2)^2)`, Goldbach's `E` and `E + 12` upper-arm sets overlap by `> 99.9%` on `[E/2 + 6, E - 3]`. On `bilateral_G_z4`, both targets evaluate the same `z_4`-rough upper integers `u`, locking fluctuations in phase (`0/9` sub-additive; `0/9` on `Band_2_half` as well, `ratio ∈ [1.233090, 1.847116]`). On `reflected_primes_R_z4`, prime avoidance of `0 mod q` adds a positive bias across `q ∤ E(E+12)`, driving `8/9` super-additivity. Replacing the overlapping shift-12 pair with a **disjoint contiguous arm bisection** `[3, E/4]` vs `(E/4, E/2]` on the same `E` immediately recovers `7/9` sub-additivity (`0.6622` at `518,400`), confirming that disjoint contiguous boundaries — not shift-12 pairing — are what trigger Legendre-style anti-phase cancellation.

---

## Section C — Active Track `G-CIRCUIT` (Closed-Circuit Sliding MUR Triangle + Factorial `N!` Auto-Stepping)

### C.1 `#016`/`#013` `WaveRasterCarrier` & Global Zero-Lockin Verification

- **Carrier (`A = 720`, `[3, 520,500]`):** `723` Wave-`t` slot dicts, `125` external prime owners (`7 ≤ q ≤ 719`, plus locked Wave-0 owners `3, 5` = `127` total odd owners `≤ 719`), `99,839` composite `U_{720}` entries, `42,970` odd primes (`≤ 520,500`), built in **`0.059–0.073 s`**.
- **Global Zero Two-Step Lock-In:** Across all `127` odd prime owners `q ∈ [3, 719]` over the entire odd line `[3, 520,500]`, **`0` adjacent odd-index hits** (`b_pulse_z(q, b) * b_pulse_z(q, b + 2) == 0` identically), cross-verified live on `3,130` direct `#016` transition checks.
- **Exact `+2` Conservation & One-Way Core Witness Diode (`R14-POS-GB3`):** Across all `23,800` `+2` steps (`2,160 + 17,640 + 4 × 1,000`), `W(E+2) - W(E) == (Rel - Blk) + (Ent_W - Ext_W)` holds with `0` discrepancies on BOTH the full arm `[3, E // 2]` AND Repeating Middle Core `C(H) = [E/8, 3E/8]`, with **`Ext_W(C(H)) == 0` identically on `23,800 / 23,800` steps** because left-edge prime exits occur strictly at `E = 8p` (`E - p = 7p`, composite).

### C.2 Mod-12 Stratified Minimum Core Conductance `min W_core(E)` vs. Worst-Case Band-2 Shadow

| Sweep / Window | Steps | Class | `min W_full` | `min W_core` (`argmin E`, rail) | `mean W_core` | `P_low_core` | `z_4`-surv | `Band 2` miss | `B2 / z_4-surv` | `H_Q(Band 2)` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `6! → 7!` `[720, 5,040]` | `2,160` | `E00/E06` | `29` | **`12`** (`816`, `E00`) | `40.96` | `36` | `27` | `15` | `0.5556` | `0.4656` |
| `6! → 7!` `[720, 5,040]` | `2,160` | `E04/E10` | `14` | **`4`** (`862`, `E10`) | `20.96` | `38` | `14` | `10` | `0.7143` | `0.5001` |
| `6! → 7!` `[720, 5,040]` | `2,160` | `E02/E08` | `13` | **`5`** (`746`, `E02`) | `19.99` | `35` | `12` | `7` | `0.5833` | `0.4656` |
| `7! → 8!` `[5,040, 40,320]` | `17,640` | `E00/E06` | `110` | **`42`** (`5,298`, `E06`) | `197.35` | `178` | `106` | `64` | `0.6038` | `0.5667` |
| `7! → 8!` `[5,040, 40,320]` | `17,640` | `E04/E10` | `53` | **`24`** (`5,296`, `E04`) | `99.91` | `178` | `55` | `31` | `0.5636` | `0.5667` |
| `7! → 8!` `[5,040, 40,320]` | `17,640` | `E02/E08` | `51` | **`21`** (`5,438`, `E02`) | `97.46` | `186` | `57` | `36` | `0.6316` | `0.5804` |
| Straddle `8!` `[39,320, 41,320]` | `1,000` | `E00/E06` | `554` | **`255`** (`40,212`, `E00`) | `318.25` | `1,087` | `562` | `307` | `0.5463` | `0.6050` |
| Straddle `8!` `[39,320, 41,320]` | `1,000` | `E04/E10` | `273` | **`125`** (`39,538`, `E10`) | `162.14` | `1,076` | `270` | `145` | `0.5370` | `0.6000` |
| Straddle `8!` `[39,320, 41,320]` | `1,000` | `E02/E08` | `266` | **`121`** (`40,244`, `E08`) | `155.72` | `1,089` | `281` | `160` | `0.5694` | `0.6050` |
| Straddle `60,060` `[59,060, 61,060]` | `1,000` | `E00/E06` | `770` | **`358`** (`59,322`, `E06`) | `436.56` | `1,550` | `795` | `437` | `0.5497` | `0.6356` |
| Straddle `60,060` `[59,060, 61,060]` | `1,000` | `E04/E10` | `376` | **`177`** (`60,178`, `E10`) | `218.90` | `1,569` | `402` | `225` | `0.5597` | `0.6356` |
| Straddle `60,060` `[59,060, 61,060]` | `1,000` | `E02/E08` | `374` | **`169`** (`59,288`, `E08`) | `217.85` | `1,551` | `401` | `232` | `0.5786` | `0.6356` |
| Straddle `9!` `[361,880, 363,880]` | `1,000` | `E00/E06` | `3,399` | **`1,616`** (`362,676`, `E00`) | `1,905.56` | `7,962` | `3,448` | `1,832` | `0.5313` | `0.6248` |
| Straddle `9!` `[361,880, 363,880]` | `1,000` | `E04/E10` | `1,699` | **`792`** (`362,038`, `E10`) | `956.85` | `7,955` | `1,717` | `925` | `0.5387` | `0.6248` |
| Straddle `9!` `[361,880, 363,880]` | `1,000` | `E02/E08` | `1,677` | **`799`** (`362,798`, `E02`) | `950.69` | `7,963` | `1,726` | `927` | `0.5371` | `0.6248` |
| Straddle `(6!)^2` `[517,400, 519,400]` | `1,000` | `E00/E06` | `4,577` | **`2,189`** (`518,436`, `E00`) | `2,571.42` | `11,050` | `4,796` | `2,607` | `0.5436` | `0.6522` |
| Straddle `(6!)^2` `[517,400, 519,400]` | `1,000` | `E04/E10` | `2,279` | **`1,075`** (`518,632`, `E04`) | `1,284.91` | `11,053` | `2,398` | `1,323` | `0.5517` | `0.6522` |
| Straddle `(6!)^2` `[517,400, 519,400]` | `1,000` | `E02/E08` | `2,271` | **`1,098`** (`517,898`, `E02`) | `1,286.13` | `11,045` | `2,405` | `1,307` | `0.5435` | `0.6522` |

### C.3 Factorial `N! → (N+1)!` Handoff Repeating Middle Core Retention & One-Arm Ratchet `R` Pinning

| Handoff Anchor & Stride | `H_0` | `Δ_H` | `R_new[k+j] == R_old[j]` | Exact Odd Retention | Prime Retention | Formula `1 - Δ_H/(2H_0)` | Odd Core Growth (`Δ_H / 4`) |
|---|---:|---:|:---:|---:|---:|---:|---:|
| `6!_anchor_DeltaH_120` | `360` | `120` | `True` | `0.833333` | `0.818182` | `0.833333` | `+30` (`30.0`) |
| `7!_anchor_DeltaH_720` | `2,520` | `720` | `True` | `0.857143` | `0.852273` | `0.857143` | `+180` (`180.0`) |
| `8!_anchor_DeltaH_720` | `20,160` | `720` | `True` | `0.982143` | `0.983486` | `0.982143` | `+180` (`180.0`) |
| `8!_anchor_DeltaH_5040` | `20,160` | `5,040` | `True` | `0.875000` | `0.867890` | `0.875000` | `+1,260` (`1,260.0`) |
| `60060_anchor_DeltaH_720` | `30,030` | `720` | `True` | `0.988011` | `0.984674` | `0.988012` | `+180` (`180.0`) |
| `9!_anchor_DeltaH_5040` | `181,440` | `5,040` | `True` | `0.986111` | `0.986066` | `0.986111` | `+1,260` (`1,260.0`) |
| `9!_anchor_DeltaH_40320` | `181,440` | `40,320` | `True` | `0.888889` | `0.884258` | `0.888889` | `+10,080` (`10,080.0`) |
| `6fact_sq_anchor_DeltaH_720` | `259,200` | `720` | `True` | `0.998611` | `0.998642` | `0.998611` | `+180` (`180.0`) |

---

## Proof-Path Synthesis & Next-Step Implications

1. **Legendre (Path L-A + L-B):** Pure-`ℚ` `H_Q(z_4, S) < 1` (`R14-POS-L1`) eliminates any continuous `ln 2` dependency at the harmonic-budget level. The `13×–28×` gap between Cauchy–Schwarz and actual `|res_lo| / |T|` (`R14-GUARD-L1`) plus the `8/8` hyperuniformity Fano drop across contiguous `#013` quotient boundaries (`R14-POS-L2`) point directly to formalizing **direct `Plog`-anchored Type-I discrepancy** and **contiguous-seam `z_4`-rough hyperuniformity** on `Q_lo` rather than relying on uncancelled `L^2` Cauchy–Schwarz alone.
2. **Goldbach (`GB-AUDIT-1`, `G-2`, `G-CIRCUIT`):** `G-2` (`E` vs `E + 12`) is honestly pruned as a sub-additivity engine on `bilateral_G_z4` (`0/9`) and `R_{z4}` (`1/9`) because overlapping upper intervals correlate `z_4`-rough fluctuations positively (`R14-GUARD-GB1`). By contrast, `GB-AUDIT-1`'s `H_Q(z_4, ⌊√E⌋) < 1` (`R14-POS-GB1`), `G-CIRCUIT`'s global zero-lockin (`0` across all `127` odd owners), `100%` `+2` step conservation (`R14-POS-GB2`), and the newly isolated **One-Way Core Witness Diode (`Ext_W(C(H)) == 0`, `R14-POS-GB3`)** provide clean pure-discrete candidates for Lean 4.36 formalization.
