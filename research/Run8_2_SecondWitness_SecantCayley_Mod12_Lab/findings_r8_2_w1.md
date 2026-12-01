# Run 8.2 Findings — Worker 1 (`R8.2-W1`): Second-Witness Formulations for the Second Composite (`CC` Bilateral `bothComposite` & `R_3` Multi-Factor Nested Return)

**Run ID:** `Run8.2-SecondWitness-SecantCayley-Mod12-Lab-R8.2-W1`  
**Script:** `probe_r8_2_w1_second_composite_witness.py` (`9.7263 s` internal runtime `< 300 s`, `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)  
**Live RASTER Carrier (`A = 6! = 720`, `[0, 518410]`):** `128` Square-Cutoff primes `<= 720`, `360` odd Wave-0 slots, `192` coprime Wave-0 slots, `216,267` populated composite wave-slot records (`(d_lpf, u_cof, rem)`).  
**Verified `native_operator_receipts` (All Strictly `> 0`):**
- `wave_shear_live_carrier_checks`: **`1,139,983`**
- `omc_offdiag_census_checks`: **`60`**
- `bilateral_cc_second_composite_checks`: **`414,309`**
- `nested_r3_second_composite_return_checks`: **`34,829`**
- `odd_factor_wave_sum_checks`: **`923,716`**
- `disjoint_lpf_gpf_cc_checks`: **`414,309`**

---

## 1. `CayleyShieldCensus.offDiagonalCensus`, `fullCensus` & Bilateral `CC = bothComposite M` Decomposition

Across all `12` even targets (`2 * 13# = 60,060 + {0,2,4,6,8,10}` and `(6!)^2 = 518,400 + {0,2,4,6,8,10}`):
- **`offDiagonalCensus` (`W_off(2M) + |primitiveRows(M)| + omega(2M) == pi(2M - 2) + |bothComposite(M)|`):** **`12/12` exact (`0` exceptions)**, alongside `fullCensus` (catching `M = 259,201` prime at `E = 518,402` with `W_full = 2,331 = W_off + 1`) and OMC 6-cardinality conservation on `primitiveRows`, full odd `[3, M - 1]`, and `subHalf` `[M//2 + 1, M - 1]` (`60/60` checks).
- **Disjoint Prime-Support & `#067`/`#068` Ownership on Every `CC` Row (`414,309` Rows Total):**
  - Prime support disjointness `supp(a) ∩ supp(2M - a) == ∅` (`q_lo != q_hi` for all LPF, GPF, and prime divisors, verified purely via RASTER prime supports with zero Euclidean divisor loops) holds on **`414,309 / 414,309` (`100%`)** of `bothComposite(M)` rows.
  - Both `#067` LPF pairs `(d_1, d_2)` and `#068` GPF quotient-shear pairs `(m_1, m_2)` partition `CC` with zero slack (`sum |CC_{d1,d2}| == sum |CC_{m1,m2}| == |CC|` on `12/12` targets), with **`88.20%–93.21%`** of `CC` rows carrying `GPF > isqrt(E)` on at least one composite arm.
- **Simultaneous `SemiprimeWitnessPacking.odd_factor_coordinates` + Wave-Sum `#2`/`#9` (`923,716` Checks, `0` Exceptions):**
  - Every composite arm of every `CC` row (`c_-^2 - d_-^2 = M - r = 2 S(d_-, c_-) - (d_- + c_-)` and `c_+^2 - d_+^2 = M + r = 2 S(d_+, c_+) - (d_+ + c_+)`) matches `signedWave` and `odd_factor_coordinates` identically (`0` mismatches), with `F_- = d_1 + u_1 < M - r < M` and `F_+ = d_2 + u_2 <= M` everywhere.

### 1.1 `CayleyShieldCensus` Overlap Deficit & `CC` `(Omega_lo, Omega_hi)` Decomposition Table

| `E` | Rail | `W_off` | `\|primRows\|` | `omega(2M)` | `pi(2M-2)` | `\|CC\|` (`bothComp`) | `Deficit` (`prim+w-pi`) | `Deficit / \|CC\|` | `(2,2)` | `(2,>=3)` | `(>=3,2)` | `(>=3,>=3)` | `GPF>sqrt(E)` Either | `F_-` or `F_+` Returns `W_off` | `(2,2)` Direct Factor Hit |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `60060` | `E00` | `1564` | `5759` | `6` | `6062` | `1267` | **`-297`** | **`-0.234412`** | `1083` | `124` | `56` | `4` | `93.21%` | `100.00%` (`1267`) | `91.69%` (`993`) |
| `60062` | `E02` | `387` | `14731` | `3` | `6062` | `9059` | `8672` | `0.957280` | `1947` | `2684` | `2396` | `2032` | `88.97%` | `91.78%` (`8314`) | `20.03%` (`390`) |
| `60064` | `E04` | `394` | `15007` | `2` | `6062` | `9341` | `8947` | `0.957820` | `1938` | `2826` | `2486` | `2091` | `88.20%` | `91.63%` (`8559`) | `31.63%` (`613`) |
| `60066` | `E06` | `846` | `9659` | `4` | `6062` | `4447` | `3601` | `0.809759` | `1912` | `1148` | `969` | `418` | `90.80%` | `100.00%` (`4447`) | `55.65%` (`1064`) |
| `60068` | `E08` | `400` | `15015` | `2` | `6062` | `9355` | `8955` | `0.957242` | `1971` | `2829` | `2457` | `2098` | `88.35%` | `93.13%` (`8712`) | `27.19%` (`536`) |
| `60070` | `E10` | `537` | `12011` | `3` | `6062` | `6489` | `5952` | `0.917245` | `1896` | `1980` | `1704` | `909` | `90.26%` | `90.23%` (`5855`) | `44.78%` (`849`) |
| `518400` | `E00` | `6301` | `69119` | `3` | `42938` | `32485` | `26184` | `0.806034` | `14667` | `8172` | `6753` | `2893` | `91.14%` | `100.00%` (`32485`) | `74.04%` (`10860`) |
| `518402` | `E02` | `2330` | `129599` | `2` | `42938` | `88993` | `86663` | `0.973818` | `14277` | `25587` | `23021` | `26108` | `89.06%` | `92.56%` (`82371`) | `30.44%` (`4346`) |
| `518404` | `E04` | `2533` | `120959` | `4` | `42938` | `80558` | `78025` | `0.968557` | `14035` | `23443` | `21168` | `21912` | `90.52%` | `91.05%` (`73344`) | `29.48%` (`4138`) |
| `518406` | `E06` | `5630` | `74051` | `4` | `42938` | `36747` | `31117` | `0.846790` | `14813` | `9722` | `8209` | `4003` | `91.16%` | `100.00%` (`36747`) | `62.03%` (`9188`) |
| `518408` | `E08` | `2640` | `114239` | `4` | `42938` | `73945` | `71305` | `0.964298` | `13913` | `21818` | `19718` | `18496` | `90.80%` | `94.12%` (`69596`) | `32.53%` (`4526`) |
| `518410` | `E10` | `3174` | `101383` | `4` | `42938` | `61623` | `58449` | `0.948493` | `14330` | `18368` | `16443` | `12482` | `90.70%` | `88.65%` (`54627`) | `38.03%` (`5449`) |

---

## 2. Nested Second-Composite Extension of `SemiprimeWitnessReturn` (`R_3`, `34,829` Rows)

On every Role-A upper composite `M + r = d * u_cof` (`p = M - r` prime, `r in subHalfLowerPrimeRadii M`):
- **`R_2` (`25,440` total rows):** Standard center `F_1 = d + u_cof` satisfies `2 F_1 <= E`, `3 F_1 <= E + 6`, `E - F_1 == p + (d - 1)(u_cof - 1) - 1`, and `d, u_cof in donors(F_1)` with `0` exceptions.
- **`R_3` (`34,829` total rows = `17,876` with `Omega(u_cof) = 2` + `16,953` with `Omega(u_cof) >= 3`):**
  - Outer split `(d, u_cof)` (`F_1_outer`), balanced split `(d * v_1, v_2)` and square-procession `(sq_y, sq_z)` (`F_sq <= F_bal <= M`), inner second-composite center `F_2 = v_1 + v_2` (`u_cof = v_1 * v_2`, `v_1 = LPF(u_cof)`), and recursive peel for `Omega(u_cof) >= 3` all verify `0` exceptions.
  - **Exact Identities `#10`, `#11`, `#12`:** Verified on all `17,876` `Omega(M + r) = 3` (`Omega(u_cof) = 2`) rows and `17,864` consecutive pairs (`0` exceptions).
  - **Refined `F_2` Bound Observation (`0` Exceptions vs. `2*sqrt(E/d)`):**
    - Universally across all `34,829` `R_3` rows (`0` exceptions), `F_2 = v_1 + v_2` satisfies `2 * F_2 <= u_cof + 3`, `3 * F_2 <= u_cof + 9`, `d * F_2 <= u_cof + d^2`, and `F_2 <= (u_cof + 9)/3 <= 0.166761 * (E/2) << E/2`!
    - By AM-GM, `v_1 + v_2 >= 2 * sqrt(u_cof)` is a *lower* bound, so `F_2 <= 2 * sqrt(E / d)` holds only when `v_1` is balanced near `sqrt(u_cof)` (`53/70` on `60060 E00`, `99/857` on `60062 E02`, `540/6561` on `518402 E02`), while skewed `v_1 = 3` (`u_cof = 3 * p`) reaches `F_2 / (2 * sqrt(E / d)) = 51.96x` at `518.4k` yet **still** stays `< 0.1667 * (E/2) << E/2` (`0` exceptions).

### 2.1 Donor-Bank Growth & Return-Winner Capture Table (`SemiprimeWitnessReturn`)

| `E` | Rail | `W_off` (`W_sub`) | Ambient `W_off / \|P_low\|` | `R_2` Only Bank (`\|B\|`, `W_off` Capt., Hit Rate) | `R_2 + R_3(F_2)` Bank (`\|B\|`, `W_off` Capt.) | `R_2 + R_3(All)` Bank (`\|B\|`, `W_off` Capt.) | `CC` Dual Only (`\|B\|`, `W_off` Capt., `W_sub` Capt., Hit Rate) | `R_2+R_3+CC` Combined (`\|B\| / \|P_low\|`, `W_off` Capt., Hit Rate) |
|---:|---|---:|---:|---|---|---|---|---|
| `60060` | `E00` | `1564` (`727`) | `0.481675` | `384` (`11.51%`, `0.4688`) | `384` (`11.51%`) | `384` (`11.51%`) | `487` (`14.71%`, `0.00%`, `0.4723`) | `487` (`15.00%`, `14.71%`, `0.4723`) |
| `60062` | `E02` | `387` (`179`) | `0.119187` | `1740` (`53.49%`, `0.1190`) | `1740` (`53.49%`) | `1754` (`53.75%`) | `2261` (`68.73%`, `32.40%`, `0.1176`) | `2261` (`69.63%`, `68.73%`, `0.1176`) |
| `60064` | `E04` | `394` (`183`) | `0.121343` | `1748` (`53.30%`, `0.1201`) | `1748` (`53.30%`) | `1753` (`53.55%`) | `2262` (`68.02%`, `31.15%`, `0.1185`) | `2262` (`69.66%`, `68.02%`, `0.1185`) |
| `60066` | `E06` | `846` (`389`) | `0.260548` | `1117` (`33.92%`, `0.2569`) | `1117` (`33.92%`) | `1118` (`34.04%`) | `1437` (`43.38%`, `0.00%`, `0.2554`) | `1437` (`44.26%`, `43.38%`, `0.2554`) |
| `60068` | `E08` | `400` (`180`) | `0.123191` | `1750` (`55.00%`, `0.1257`) | `1750` (`55.00%`) | `1753` (`55.00%`) | `2262` (`71.00%`, `35.56%`, `0.1256`) | `2262` (`69.66%`, `71.00%`, `0.1256`) |
| `60070` | `E10` | `537` (`242`) | `0.165383` | `1751` (`54.56%`, `0.1673`) | `1751` (`54.56%`) | `1754` (`54.75%`) | `2261` (`70.39%`, `34.30%`, `0.1672`) | `2261` (`69.63%`, `70.39%`, `0.1672`) |
| `518400` | `E00` | `6301` (`2957`) | `0.276675` | `5625` (`24.65%`, `0.2761`) | `5625` (`24.65%`) | `5630` (`24.65%`) | `7303` (`31.99%`, `0.00%`, `0.2761`) | `7303` (`32.07%`, `31.99%`, `0.2761`) |
| `518402` | `E02` | `2330` (`1103`) | `0.102310` | `12110` (`52.62%`, `0.1012`) | `12110` (`52.62%`) | `12129` (`52.66%`) | `15736` (`68.41%`, `33.27%`, `0.1013`) | `15736` (`69.10%`, `68.41%`, `0.1013`) |
| `518404` | `E04` | `2533` (`1172`) | `0.111218` | `12119` (`53.65%`, `0.1121`) | `12119` (`53.65%`) | `12129` (`53.73%`) | `15735` (`69.60%`, `34.30%`, `0.1120`) | `15735` (`69.09%`, `69.60%`, `0.1120`) |
| `518406` | `E06` | `5630` (`2703`) | `0.247201` | `7639` (`32.79%`, `0.2417`) | `7639` (`32.79%`) | `7642` (`32.79%`) | `9904` (`42.50%`, `0.00%`, `0.2416`) | `9904` (`43.49%`, `42.50%`, `0.2416`) |
| `518408` | `E08` | `2640` (`1241`) | `0.115917` | `12129` (`52.99%`, `0.1153`) | `12129` (`52.99%`) | `12130` (`52.99%`) | `15736` (`68.90%`, `33.84%`, `0.1156`) | `15736` (`69.09%`, `68.90%`, `0.1156`) |
| `518410` | `E10` | `3174` (`1479`) | `0.139363` | `12128` (`53.40%`, `0.1398`) | `12128` (`53.40%`) | `12130` (`53.40%`) | `15736` (`68.56%`, `32.52%`, `0.1383`) | `15736` (`69.09%`, `68.56%`, `0.1383`) |

---

## 3. Honest Guardrail **`R8.2-GUARD-SW1`** (Credit Margin vs. Run 8.1 `W2`)

1. **Exact Ceiling Discrepancy on `F_2 <= 2*sqrt(E/d)` vs. Universal `F_2 <= (u_cof + 9)/3`:**
   Because `F_2 = v_1 + v_2 >= 2 * sqrt(u_cof)` by AM-GM, `F_2 <= 2 * sqrt(E / d)` holds only on balanced `R_3` cofactors (`13.8%` at `518.4k` `E02..E10`, `75.7%` at `60060 E00`), whereas skewed `v_1 = 3` reaches `51.96x` that threshold. Instead, the true zero-exception universal ceiling is **`2 * F_2 <= u_cof + 3`**, **`3 * F_2 <= u_cof + 9`**, and **`d * F_2 <= u_cof + d^2`** (`0` exceptions across all `34,829` `R_3` rows, keeping `F_2 <= 0.166761 * (E/2) << E/2`).
2. **Why `R_3` Inner `F_2` Adds `0` Net Bank Growth Over `R_2` (`M/2` Dominance):**
   On `subHalfLowerPrimeRadii M`, every `R_2` and `R_3` center obeys `F <= M/2 + 3` (since `d >= 3` gives `d + (M + r)/d <= M/2 + 3`), so **both `R_2` and `R_3` banks return `0` primes into `subHalf` `W_sub(E)`**, and `R_2`'s `~405–3,782` dense centers up to `M/2 + 3` already saturate the prime donors of `R_3`'s smaller `F_2 <= M/6` centers (`+0` donors from `R_3(F_2)`, `+0..+19` donors and `+0..+2` winners from all `R_3` splits).
3. **`CC` Dual Centers Expand Bank Reach Into `W_sub(E)`, But Carry Zero Return-Rate Enrichment:**
   On non-Threevens (`E02/E04/E08/E10`), `CC` upper centers `F_+ = 3 + (2M - 3)/3 = 2M/3 + 2` reach beyond `M/2`, expanding `|bank|` from `~53.5%` to **`~69.1%–69.7%` of `P_low_full`** and capturing **`31.15%–35.56%` of `W_sub(E)`** (`68.02%–71.00%` of `W_off(E)`). However, `|bank ∩ W_off(E)| / |bank|` matches the ambient prime-pair density `W_off(E) / |P_low_full|` to within `~0.005` on all `12` targets (`0.1013` vs `0.1023` at `518,402`, `0.2761` vs `0.2767` at `518,400`), so `SemiprimeWitnessReturn.return_product_budget` on `bank` does not outperform Run 8.1 `W2`'s full `#067` `|A_miss|` partition (`0.513..0.896 < 1` unfiltered).
4. **`CayleyShieldCensus.winnerOfPlacedOverlap` Margin:**
   On `2*13# = 60,060 E00`, `|primitiveRows| + omega(2M) < pi(2M - 2)` (`deficit = -297 < 0`), certifying `W_off(60060) >= 297` with zero `CC` credit needed. On `(6!)^2 = 518,400 + {0..10}`, `deficit / |CC| = 0.8060..0.9738` requires certifying `80.6%–97.4%` of `CC` (including `(2,>=3)`, `(>=3,2)`, and `(>=3,>=3)` rows, since `(2,2)` alone covers only `16.5%–56.0%` of `deficit`), confirming that disjoint `#067`/`#068` `CC` decomposition is exact post-hoc but still requires an *a priori* lower bound on `CC` overlap for asymptotic closure.
