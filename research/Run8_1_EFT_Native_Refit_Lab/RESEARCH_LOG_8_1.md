# Run 8.1 EFT-Native Accounting Refit Log (`R8.1-W1`–`R8.1-W3` & `R4` Consolidation)

> **Strict Isolation, Read-Only Lean & `NFF-LAW-2c` Hygiene Receipt:**
> All Run 8.1 probes and this consolidation log executed strictly inside `ExactFlickerTheorem/research/Run8_1_EFT_Native_Refit_Lab/` with **`0` edits to `.lean`, `lakefile.toml`, `Tracking/**`, canonical `#001`–`#152`, or `Run8_WaveSum_RSC_Migration_Lab/`**, **`0` `lake`/`lean` invocations**, **`0` `git commit`/`git push` calls**, **`0` comma-separated tabular export files**, **`0` AST or regex hits** (`total_forbidden_hits = 0` across all `13` lab files including this log), strictly **`> 0`** on every assigned `native_operator_receipts` counter, and **`all_checks_ok: true`** across all three workers in **`< 4.2 s` wall-clock** per script.

---

## 1. Run 8.1 Overview & Native Operator Verification Matrix

- **Verified Python Runtime:** `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B` (`Python 3.12.3`; scientific stack `mpmath == 1.3.0`, `numpy == 2.5.4`, `scipy == 1.18.1`, `sympy == 1.14.0`, with zero use of symbolic number-theory shortcuts).
- **Pre-Run vs. Post-Run `git status` Isolation:** Baseline `git status --short` held `38` dirty/untracked entries; after independent re-runs and consolidation, `git status --short` holds only those `38` baseline entries plus `?? research/Run8_1_EFT_Native_Refit_Lab/` (`0` new edits outside `Run8_1_EFT_Native_Refit_Lab/`).
- **`NFF-LAW-2c` Operational Refit Discipline:**
  - All primes and composite obstructions are derived strictly via `#016` integer-division pulses (`b_pulse(q, x) = x // q - (x - 1) // q`), `#020` `tdmEndpointPulse` / `tdmSquareOnsetFactor`, Square Cutoff `q <= isqrt(U)` only, and live Wave-0 $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ RASTER propagation on `A = 6! = 720, W = 30` (zero flat `[0..max_n]` LPF lookup tables, zero slice-step sieves, zero Euclidean divisor helpers, zero 3-argument modular exponentiation, zero shifted-denominator `#125` expectations, and zero raw-strike harmonic union sums).
  - Run 8 raw-strike baseline figures are ingested **read-only** from `ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/RESEARCH_LOG.md` and `receipt_r8_t*.json` for direct Before-vs-After comparison.

### 1.1 Independent Re-Run & Native Operator Receipt Matrix

| Worker | Script & Manifest | Receipt & Findings | Wall / Internal Time (`< 300 s`) | Status & `NFF-LAW-2c` Audit | Verified `native_operator_receipts` (All `> 0`) |
|---|---|---|---|---|---|
| **`R8.1-W1`** (Legendre `T_{z4}` Disjoint LPF/GPF, `#043`, `#028`, `#125` + Direct Type-I `Q_hi`) | `probe_r8_1_w1_legendre_eft_type1.py`, `MANIFEST_R8_1_W1.md` | `receipt_r8_1_w1.json`, `findings_r8_1_w1.md` | **`0.66 s`** / `0.4095 s` | `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0` | `disjoint_lpf_gpf_owner_checks: 3,603`, `exact_flicker_rep1_eq_rep2_checks: 2,657`, `modelB_neg1_checks: 3,920`, `worthz_type1_checks: 3,577`, `wave_shear_live_carrier_checks: 5,503`, `b_pulse_and_tdm_checks: 929,928`, `exact_species14_checks: 4,488`, `exact_flicker_7quota_cert_checks: 818` |
| **`R8.1-W2`** (Goldbach OMC 6-Card, Disjoint `#067`/`#068`, `F37`, Ratchet, `F_{P_E}^{OMC}`, `Phi_E^{Sh}`, `#025`) | `probe_r8_1_w2_goldbach_omc_f37_ratchet.py`, `MANIFEST_R8_1_W2.md` | `receipt_r8_1_w2.json`, `findings_r8_1_w2.md` | **`3.96 s`** / `3.6664 s` | `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0` | `omc_6card_conservation_checks: 24`, `disjoint_lpf_gpf_owner_checks: 12`, `f37_phase_shift_checks: 55,474`, `ratchet_middle_retention_checks: 10,295`, `formula_set1_exact_species_checks: 73,730`, `wave_shear_live_carrier_checks: 941,412` |
| **`R8.1-W3`** (`#043` `ExactFlicker`, `#025` Formula Set I, `K_{sigma,tau}` Turnover & 1D/2D `Model-B r = -1` on `R11`) | `probe_r8_1_w3_exact_flicker_turnover_r11.py`, `MANIFEST_R8_1_W3.md` | `receipt_r8_1_w3.json`, `findings_r8_1_w3.md` | **`4.19 s`** / `4.0 s` | `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0` | `exact_flicker_rep1_eq_rep2_checks: 23,092`, `formula_set1_exact_species_checks: 69`, `turnover_k_sigma_tau_checks: 6,012`, `modelB_neg1_checks: 120`, `wave_shear_live_carrier_checks: 15,898`, `tdm_endpoint_pulse_calls: 45,255`, `b_pulse_z_calls: 846,769`, `b_pulse_2d_calls: 26` |

---

## 2. Verbatim Quantitative Comparison: Before (Run 8 Raw-Strike) vs. After (Run 8.1 True EFT)

### 2.1 Legendre `T_{z4}(S)` on `[S^2 + 1, S^2 + 2S]` (`W1` vs. `R8-T1` / `R8-T2`)

Across $S \in \{50, 100, 316, 1000, 3162, 5000\}$ ($\sum |T_{z4}| = 2,657$), live Wave-0 $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ propagation (`A = 720`, `W = 30`) and `#013` `(t_wave, r_slot, u_cof, rem)` carriers verified **`5,503`** live checks ($\ge 2,657$, `0` mismatches) across **`929,928`** `#016`/`#020` pulse calls.

#### 2.1.1 Full-Scale Budget Comparison (`ratio = C_asym / (A_supply + C_credit)`)

| `S` | `z_4` | `cut` (`h=1`) | `\|T_{z4}\|` | `pi_shell` | `sum_{Q_band} 1/q` | R8.1 `#067` LPF (`\|A_miss\|/\|T\|`) | R8.1 Exact `O_actual` Ratio | R8 All-Band CS (`Q_lo \| Q_hi`) | R8.1 Hybrid `Q_lo` CS + `[S/2, S]` Only | R8.1 Hybrid `Q_lo` CS + `Q_hi` Band-Abs | R8.1 Hybrid `Q_lo` CS + `Q_hi` Abs | R8.1 Hybrid `Q_lo` CS + `Q_hi` Signed |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `50` | `7` | `18` | `24` | `11` | `0.485456` | **`0.541667`** | **`0.541667`** | `0.804683` | `0.677182` | `0.596594` | **`0.588641`** | **`0.571041`** |
| `100` | `10` | `30` | `46` | `23` | `0.626627` | **`0.500000`** | **`0.568750`** | `0.764572` | `0.698294` | `0.686607` | **`0.615448`** | **`0.615448`** |
| `316` | `17` | `74` | `114` | `51` | `0.619677` | **`0.552632`** | **`0.586486`** | `0.863850` | `0.739639` | `0.678419` | **`0.670444`** | **`0.649052`** |
| `1000` | `31` | `176` | `309` | `152` | `0.632383` | **`0.508091`** | **`0.546269`** | `0.876336` | `0.792218` | `0.695059` | **`0.684616`** | **`0.638474`** |
| `3162` | `56` | `418` | `867` | `384` | `0.668755` | **`0.557093`** | **`0.605344`** | `0.922610` | `0.818131` | `0.690203` | **`0.677113`** | **`0.677113`** |
| `5000` | `70` | `593` | `1297` | `613` | `0.676406` | **`0.527371`** | **`0.577144`** | **`0.930942`** | `0.827547` | **`0.712813`** | **`0.712813`** | **`0.675004`** |

#### 2.1.2 Why `Q_hi` Full Linear Summation Collapses the Run 8 Cauchy–Schwarz Drift

- **Run 8 All-Band Cauchy–Schwarz (`0.930942` at `S = 5000`):** Exact `Fraction` `#125` `parsevalE2Q` (`denom = q` strictly, `worthz_type1_checks = 3,577`) yields `E_2(Q_lo) = 185.928111` (`|Q_lo| = 89`) and `E_2(Q_hi) = 210.471623` (`|Q_hi| = 561`), reproducing Run 8's `0.930942` identically. On `Q_hi = (593, 5000]`, `disp_cs_hi = 343.6198 = 0.264934 * |T_{z4}|` is $\Theta(|T_{z4}|)$ because $|Q_{\mathrm{hi}}| \sim S/\log S$ matches $|T_{z4}|$ in order.
- **`[S/2, S]`-Only Bypass (`0.827547` at `S = 5000`):** Replacing Cauchy–Schwarz on `[S/2, S]` alone (`disp_cs_k2 = 147.1152` vs. `res_k2_signed = -4.1237`) still leaves `259` intermediate primes in `(593, 2500)`, so `ratio_hybrid_k2_only` keeps climbing (`0.677182 -> 0.827547`).
- **Full `Q_hi` Direct Type-I Linear Summation (`0.712813` abs / `0.675004` signed at `S = 5000`):** Evaluating $\sum_{q \in Q_{\mathrm{hi}}} (h_q - |T|/q)$ linearly collapses `Q_hi` dispersion from `343.6198` (`0.264934 |T|`) to **`27.4051` (`0.021130 |T|`)** (`12.5×` smaller), while `Q_lo` Parseval Cauchy–Schwarz contributes only `disp_cs_lo = 128.6375` (`0.099181 |T| = O(S^{7/8}/\log S) = o(|T|)`).
- **Exact EFT Structural Locks (`0` Exceptions Everywhere):**
  - `#067` / `#068` Disjoint Partition (`3,603` checks): $\sum_{q \in (z_4, S]} |H_q^{\mathrm{LPF}}(T_{z4})| = \sum_m |\mathrm{QS}_m(T_{z4})| = |T_{z4}| - \pi_{\mathrm{shell}}$ (`0.500000..0.557093 |T|`; `684` composites at `S=5000` across `330` distinct LPF owners and `409` `QS_m` fibers).
  - `#043` `ExactFlicker` (`2,657 / 2,657` monomials across `P_A, P_B, P_SQ`, `0` mismatches) + `ExactFlickerCertificate` 7-quota conservation (`818` checks = `746` masked active slots + `72` full affine progressions) + `#043` TDM offsets (`0` violations).
  - `#028` `Model-B r = -1` (`3,920` checks): isolates `13, 18, 57, 142, 428, 605` `EvenOmega-PB` elements (`0` `SQ_A`) on `EvenOmega` $T_{z4}$ and `24, 44, 112, 306, 864, 1293` squarefree elements (`P_A + P_B`) on full $T_{z4}$ (`0` exceptions).
  - `#097` `M1` (`614` rough cofactors, `105` hits, `0` violations at `S=5000`) and Identity `#7` (`k = 2, 3, 4`: `0` multiplicity or cofactor-gap violations).

---

### 2.2 Goldbach `E00..E10` on `60,060+{0..10}` & `518,400+{0..10}` (`W2` vs. `R8-T3`)

Live Wave-0 $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ RASTER propagation (`A = 720`, `[0, 518,410]`, `128` Square-Cutoff primes `<= 720`, `360` odd Wave-0 slots, `216,267` composite slot entries) verified **`941,412`** live `#013` `(t_wave, r_slot, u_cof, rem)` carrier checks with `0` discrepancies.

#### 2.2.1 Before (Run 8 Raw-Strike) vs. After (Run 8.1 Disjoint `#067`/`#068` LPF/GPF) on `subHalfLowerPrimeRadii M`

| `E` | Rail | `\|W_win\|` | `\|P_low\|` | `\|P_up\|` | `\|CC\|` | `W(E)` | `\|A_miss\|` | `W_1 - W_3` ($\chi_4$) | R8 Raw `S_1 / \|P_low\|` | R8.1 Exact `\|A_miss\| / \|P_low\|` | `q \le 13` Share of `\|P_low\|` | `q > 13` Share of `\|P_low\|` | `GPF > isqrt(E)` (`QS_m`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `60060` | `E00` | `7507` | `1493` | `1429` | `5312` | `727` | `766` | `+19` | `0.62620` | **`0.513061`** | `0.000000` (`0`) | `0.513061` (`766`) | `625 / 766` (`81.59%`) |
| `60062` | `E02` | `7507` | `1493` | `1429` | `4764` | `179` | `1314` | `-27` | **`1.70896`** | **`0.880107`** | `0.747488` (`1116`) | `0.132619` (`198`) | `885 / 1314` (`67.35%`) |
| `60064` | `E04` | `7508` | `1493` | `1429` | `4769` | `183` | `1310` | `-3` | **`1.72620`** | **`0.877428`** | `0.748828` (`1118`) | `0.128600` (`192`) | `865 / 1310` (`66.03%`) |
| `60066` | `E06` | `7508` | `1493` | `1429` | `4975` | `389` | `1104` | `+23` | **`1.19018`** | **`0.739451`** | `0.492967` (`736`) | `0.246484` (`368`) | `797 / 1104` (`72.19%`) |
| `60068` | `E08` | `7508` | `1492` | `1429` | `4767` | `180` | `1312` | `-8` | **`1.72620`** | **`0.879357`** | `0.745308` (`1112`) | `0.134048` (`200`) | `878 / 1312` (`66.92%`) |
| `60070` | `E10` | `7508` | `1492` | `1429` | `4829` | `242` | `1250` | `+2` | **`1.47620`** | **`0.837802`** | `0.659517` (`984`) | `0.178284` (`266`) | `894 / 1250` (`71.52%`) |
| `518400` | `E00` | `64800` | `10644` | `10193` | `46920` | `2957` | `7687` | `-23` | **`1.15316`** | **`0.722191`** | `0.312195` (`3323`) | `0.409996` (`4364`) | `5657 / 7687` (`73.59%`) |
| `518402` | `E02` | `64800` | `10644` | `10192` | `45067` | `1103` | `9541` | `-7` | **`1.90316`** | **`0.896374`** | `0.740041` (`7877`) | `0.156332` (`1664`) | `6491 / 9541` (`68.03%`) |
| `518404` | `E04` | `64800` | `10645` | `10192` | `45135` | `1172` | `9473` | `+40` | **`1.83319`** | **`0.889901`** | `0.741475` (`7893`) | `0.148426` (`1580`) | `6615 / 9473` (`69.83%`) |
| `518406` | `E06` | `64800` | `10645` | `10192` | `46666` | `2703` | `7942` | `-45` | **`1.23650`** | **`0.746078`** | `0.378863` (`4033`) | `0.367215` (`3909`) | `5789 / 7942` (`72.89%`) |
| `518408` | `E08` | `64801` | `10645` | `10192` | `45205` | `1241` | `9404` | `-23` | **`1.77200`** | **`0.883419`** | `0.714984` (`7611`) | `0.168436` (`1793`) | `6604 / 9404` (`70.23%`) |
| `518410` | `E10` | `64801` | `10645` | `10192` | `45443` | `1479` | `9166` | `+31` | **`1.63143`** | **`0.861062`** | `0.655049` (`6973`) | `0.206012` (`2193`) | `6538 / 9166` (`71.33%`) |

*(Baseline Run 8 `S_full_m0` / `S_rough13_m0` ratios: `0.69389..1.95170` vs. `0.69389..0.91447`. On the full odd carrier `[3, M - 1]`: `60k` gives `|P_low| = 3,247`, `W(E) = 1,564 / 387 / 394 / 846 / 400 / 537`, `|A_miss| / |P_low| = 0.518325..0.880813`; `518.4k` gives `|P_low| = 22,774..22,775`, `W(E) = 6,301 / 2,330 / 2,533 / 5,630 / 2,640 / 3,174`, `|A_miss| / |P_low| = 0.723325..0.897690`.)*

#### 2.2.2 Additional EFT-Native Goldbach Verifications (`W2`)

1. **6-Cardinality Conservation & `#067`/`#068`/`#107` Mapping (`24` + `12` Checks, `0` Exceptions):**
   - Both $|\mathcal{P}_{\mathrm{low}}| = W(E) + |A_{\mathrm{miss}}|$ and $W(E) = |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|$ hold identically across all `12` sub-half and `12` full carriers (`24/24`).
   - Exact zero-slack `#067`/`#068` identity $\sum_q |H_q^{\mathrm{LPF}}(E)| = \sum_m |\mathrm{QS}_m(E)| = |A_{\mathrm{miss}}|$ (`12/12`), with `66.03%–81.59%` of `A_miss` lying in single-hit `#097 M1` `GPF > isqrt(E)` fibers and `#107` `R_2_SQ_A = 0` on all `4` `E04/E10` targets (`60,064`, `60,070`, `518,404`, `518,410`).
   - **Disjoint LPF Owner Decay Curve (`518,402 E02`):** `q = 3` claims `50.0376%` (`5,326 / 10,644`: `816` `R_2` + `4,510` `R_3`), `q = 5` claims `12.4577%` (`1,326`), `q = 7` claims `6.1161%` (`651`), `q = 11` claims `3.0346%` (`323`), `q = 13` claims `2.3581%` (`251`) — `74.00%` (`7,877`) in `q <= 13` — leaving only `15.63%` (`1,664`) across all `96` remaining active owners `q > 13`. On `60,060 = 2·13#` (`E00`), `q <= 13` takes `0.000000` (`0` hits).
2. **`F37` Phase-Shift Verification (`55,474` Checks, `0` Discrepancies):**
   - Across `26` prime powers (`7^1..73^1`, `7^2..19^2`, `2^5, 3^3, 5^2`) and all `12` targets (`A = 720`): `53,818` `upperWavePhaseInverted == clockPhaseNat(720, p^e, r_slot - E)` checks, `2,618` `p^e | E` collapse (`beta^+ == beta^-`) checks, `1,656` `waveClockHitCountNat` checks, and `288` `ReflectedWaveAddress` borrow checks (`0` discrepancies).
3. **One-Arm Ratchet `middleIndices` (`10,295` Checks, `0` Bit Mismatches):**
   - Across all `125` consecutive prime resets `5 -> 7 -> ... -> 719` (`max_gap = 18`), `middleIndices(P) = [P//8, 3*P//8]` retained **`10,291 / 10,291` (`100.00%`)** bitmap bits (`retention = 0.666667` at `5 -> 7` up to `0.994382` at `709 -> 719`, vs. `1 - Delta/(2H) = 0.992948`).
   - Anchored factorial resets `H in {720, 1440, 2880, 5040}` (`Delta = 120`) confirmed exact overlap `H/2 - 30` (`330, 690, 1410, 2490`), exact retention `1 - Delta/(2H)` (`0.916667 -> 0.988095`), and `+60` core growth.
   - Across all `12` targets, Repeating Middle `[M//2 + 1, M - 1]` supplies **`45.00%–48.01%`** (`179..2,957`) of full `[3, M - 1]` witnesses while Extremis `[3, M//2]` supplies **`51.99%–55.00%`** (`208..3,344`); static Wave-0 `[3, 720)` keeps `8..58` witnesses and `7!` square-immune `[420, 4620)` keeps `55..271` witnesses across all `12` targets.
4. **Mirrored OMC Void Polynomial `F_{P_E}^{OMC}`, Combined Shadow Band `Phi_E^{Sh}` & `#025` Formula Set I:**
   - `F_{P_E}^{OMC}(u, x, y; eta)` matched `[u^0] == W(E)` (`12/12`), all `49,499` `A_miss` complements mapped strictly into gap interiors `(p_i, p_{i+1})`, and `#128` square-shell linear collapse (`m_E^+(p) in {0, 1}`, `W_shell + sum hits == |T_{E,S}|`) passed `12/12` (`518,400`: `27 + 16 = 43`; `518,402`: `7 + 7 = 14`).
   - `Phi_E^{Sh}(u_-, u_+; z; eta)` matched all `4` quadrants (`12/12`), and across all `10` consecutive `+2` steps (`60,060->60,070`, `518,400->518,410`), **`361,515 / 361,515` (`100.00%`)** shared slots satisfied `Supp_E^+(a)` disjoint from `Supp_{E+2}^+(a)` and `Delta W == (Rel - Blk) + (Ent_W - Ext_W)` (`0` exceptions).
   - `#025` / `#027` Formula Set I + `ExactSpecies14` on `E - p`: **`73,730`** checks (`1 + D_PA + ... + D_PSQC == H_PQC`), `0` discrepancies.

---

### 2.3 `#043` `ExactFlicker`, `#025` Formula Set I, `K_{sigma,tau}` Turnover & 1D/2D `Model-B r = -1` on `R11` (`W3` vs. `R8-T1` / `R8-T4`)

#### 2.3.1 `#043` Dual-Form Equality, `#025` Formula Set I & `K_{sigma,tau}(720, 30, t)` Mod-12 Split

- **`#043` `pulseGridFlickerPoly == quotientZoneFlickerPoly` (`23,092` Checks, `0` Mismatches):** Verified coefficient-for-coefficient across all `14` `ExactSpecies14` classes (`A = 720, W = 30`, `192` coprime slots/wave) at `U = 7,200` (`1,919` monomials/mode) and `U = 36,000` (`9,599` monomials/mode) for both `w(n) = 1` and `w(n) = chi_4(n)` (`UNIT` vanishes identically; `chi_4(720 t + r) == chi_4(r)` holds `100%`).
- **`#025` Formula Set I (`69` Exact Rational Checks, `0` Discrepancies):** Exact `Fraction` inclusion-exclusion across `4` `S`-smooth boxes (`{7,11,13}`, `E_max=7` under `w=1` and `w = chi_4(n)/n^2`; `{7,11,13,17}` and `{2,3,5,7}`, `E_max=5`) plus `C_p = P_p Q_p => H_PQC == H_P * H_Q` decoupling.
- **Genealogical TDM Offsets & Live `#013` Carriers (`15,898` Checks):** Verified `offsetFromGPF` (`5,778` composites), `offsetFromLPF >= 42` (`q_next = 7`), and `powerStepOffset` (`51` prime powers `e >= 2`).

| Range & Mod-12 Rail | Transitions (`48 * #waves`) | Diagonal Stay | Switching `Turn` | Switching Rate | `SQ_A + SQ_B + SQ_SQ` | `P_A` | `P_B` | `P_SQ` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `U <= 36,000` (`t=1..48`) `R1` | `2,304` | `1,044` | `1,260` | `0.546875` | **`43`** (`33+3+7`) | `887` | `1,288` | `79` |
| `U <= 36,000` (`t=1..48`) `R5` | `2,304` | `1,066` | `1,238` | `0.537326` | **`0`** | `917` | `1,281` | `96` |
| `U <= 36,000` (`t=1..48`) `R7` | `2,304` | `1,017` | `1,287` | `0.558594` | **`0`** | `915` | `1,272` | `107` |
| `U <= 36,000` (`t=1..48`) `R11` | `2,304` | `1,035` | `1,269` | `0.550781` | **`0`** | `911` | `1,285` | `97` |
| Shells `P_n <= 1,000` (`t=1..1413`) `R1` | `67,824` | `34,676` | `33,148` | `0.488736` | **`262`** (`159+9+94`) | `19,870` | `44,521` | `2,888` |
| Shells `P_n <= 1,000` (`t=1..1413`) `R5` | `67,824` | `34,751` | `33,073` | `0.487630` | **`0`** | `19,925` | `44,527` | `3,080` |
| Shells `P_n <= 1,000` (`t=1..1413`) `R7` | `67,824` | `34,797` | `33,027` | `0.486952` | **`0`** | `19,954` | `44,460` | `3,126` |
| Shells `P_n <= 1,000` (`t=1..1413`) `R11` | `67,824` | `34,722` | `33,102` | `0.488057` | **`0`** | `19,953` | `44,495` | `3,088` |

- Across all `168` prime-square shells `[P_n^2, P_{n+1}^2)` (`P_1=2 .. P_168=997 -> P_169=1009`, upper limit `1,018,081`), `R11` (`67,866` elements: `19,986 P_A + 44,509 P_B + 3,089 P_SQ + 272 P_C + 6 C_A + 6 SQ_C + 3 P_SQ_C + 1 SQ_A_C_A`) has **`0` `SQ_A/SQ_B/SQ_SQ` entries**, while `R1` holds all `268` pure squares (`165 SQ_A + 9 SQ_B + 94 SQ_SQ`).
- On `R11` (`t = 1..1413`), `P_A -> P_A = 5,551`, `P_A -> P_B = 13,286`, `P_B -> P_A = 13,307`, `P_B -> P_B = 29,058`, giving `P(next = P_A | curr = P_A) = 0.278204` (`27.82%`) vs. `P(next = P_A | curr = P_B) = 0.299067` (`29.91%`) — tracking ambient `R11` `P_A` density (`29.42%`) with no `Q_band`-free separation.

#### 2.3.2 1D (`Z`) vs. 2D (`Z[i]`, `Z[omega]`) `#028` `Model-B r = -1` & `#068` `QS_m` on `T_{z4} \cap R11`

| `S` | `z_4` | `\|T_{z4} \cap R11\|` | `P_A` | `R11` Semiprimes (`P_B`) | Sqf Triprimes | Powered (`P_SQ`) | 1D `EvenOmega-PB` (`2 S_sqf`) | 2D `Z[i]` & `Z[omega]` `EvenOmega` on `R11` | 2D Full `T_{z4} \cap R11` `S^{MB}(-1)+S=2 S_sqf` | Full `T_{z4}` 2D `EvenOmega-PB` (`Z[i]` / `Z[omega]`) | `#068` `QS_m` (`m in Q_band`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|
| `50` | `7` | `7` | `4` | `3` | `0` | `0` | `3` (`3+3=2*3`) | **`0` (`100%` odd-`Omega`)** | `7 + 7 = 2*7` | `11` / `12` (`0` err) | `3 / 3` (`3` fibers) |
| `100` | `10` | `12` | `8` | `2` | `1` | `1` | `2` (`2+2=2*2`) | **`0` (`100%` odd-`Omega`)** | `10 + 12 = 2*11` | `24` / `21` (`0` err) | `2 / 2` (`4` fibers) |
| `316` | `17` | `29` | `11` | `17` | `1` | `0` | `17` (`17+17=2*17`) | **`0` (`100%` odd-`Omega`)** | `29 + 29 = 2*29` | `56` / `54` (`0` err) | `17 / 17` (`16` fibers) |
| `1000` | `31` | `77` | `40` | `32` | `5` | `0` | `32` (`32+32=2*32`) | **`0` (`100%` odd-`Omega`)** | `77 + 77 = 2*77` | `155` / `150` (`0` err) | `32 / 32` (`34` fibers) |
| `3162` | `56` | `218` | `102` | `101` | `14` | `1` | `101` (`101+101=2*101`) | **`0` (`100%` odd-`Omega`)** | `216 + 218 = 2*217` | `433` / `435` (`0` err) | `101 / 101` (`106` fibers) |

- **1D vs. 2D Parity Flip (`120` Checks, `0` Exceptions):** In 1D (`Z`), `n == 11 == 3 (mod 4)` prevents squares, so `R11` semiprimes are `100%` `EvenOmega-PB` (`101/101` at `S = 3162`). In **both** `Z[i]` and `Z[omega]`, `n == 3 (mod 4)` and `n == 2 (mod 3)` force an odd count of inert prime factors while split primes contribute `+2` (even), so **`100%` of `T_{z4} \cap R11` has odd `Omega_{2D}`** (`R11` semiprimes migrate to squarefree `PureP(3)` with `Omega_{2D} = 3`, leaving `EvenOmega-PB = 0` on `T_{z4} \cap R11` in 2D!). Non-vacuous 2D `EvenOmega-PB` isolation still operates on full `T_{z4}` (`433` in `Z[i]` on `R1 u R5`; `435` in `Z[omega]` on `R1 u R7` at `S = 3162`).
- **Non-Circularity Confirmation (`QS_m`):** Across all `5` scales, `100%` of `R11` semiprimes (`3/3, 2/2, 17/17, 32/32, 101/101`) satisfy `m = p_1 in Q_band` (at `S = 3162`: `30` `R11_sm*R1_lg`, `26` `R1_sm*R11_lg`, `23` `R5_sm*R7_lg`, `22` `R7_sm*R5_lg`). On full `T_{z4} \cap R11`, `Model-B r = -1` cancels `P_SQ` and `C_A` but assigns `+1` identically to `P_A`, `P_B` semiprimes, and `P_B` triprimes, confirming `K_{sigma,tau}`, `Model-B r = -1`, and `QS_m` yield an exact zero-slack structural ledger without `Q_band`-free prime-vs-semiprime separation.

---

## 3. Revised EFT-Authentic Guardrails (Superseding `R8-GUARD-L2`, `R8-GUARD-GB2`, `R8-GUARD-MIG1`)

*(Note: `R8-GUARD-T5` from Run 8 `R8-T4` remains unchanged for the Stage 10 `C^∞` Gaussian-Mellin `sigma_v` saddle-wall track.)*

1. **`R8.1-GUARD-L2` (Superseding `R8-GUARD-L2` — Disjoint `#067`/`#068` + `Q_lo` `#125` Parseval + Full `Q_hi` Direct Type-I Linear Summation):**
   On $T_{z4}(S)$, exact `#067` disjoint LPF ownership satisfies $\sum_{q \in (z_4, S]} |H_q^{\mathrm{LPF}}(T_{z4})| = |T_{z4}| - \pi_{\mathrm{shell}}$ (`0.527371 |T|` at $S = 5000$), identically matching `OSP-06` $O_{\mathrm{actual}} = 3 \sum |H_q^{\mathrm{LPF}}| + C_{\mathrm{credit}}$ (`ratio_exact = 0.577144`). When upper-bounding $3 S_1$ via `#125` `wOrthZ`/`parsevalE2Q` (`denom = q` strictly), `L^2` Cauchy–Schwarz is asymptotically admissible **only** on $Q_{\mathrm{lo}} = (z_4, \mathrm{mixedTriprimeCap}(S, 1)]$ where $|Q_{\mathrm{lo}}| = O(S^{3/4}/\log S) = o(|T_{z4}|)$ yields `disp_cs_lo = O(S^{7/8}/\log S) = o(|T_{z4}|)`. Applying `L^2` Cauchy–Schwarz anywhere in $Q_{\mathrm{hi}} = (\mathrm{cut}, S]$—even after isolating $[S/2, S]$—leaves $|Q_{\mathrm{hi}} \setminus [S/2, S]| = \Theta(S/\log S) = \Theta(|T_{z4}|)$ primes whose Bernoulli `0/1` hit variance inflates `disp_cs_hi` to $\Theta(|T_{z4}|)$ (`343.62 = 0.2649 |T|` at $S = 5000$, driving Run 8's `0.930942` climb and `0.827547` for `[S/2, S]`-only). Asymptotic closure of `LEG-GUARD-04`/`OSP-06` requires pairing `#125` `parsevalE2Q` on $Q_{\mathrm{lo}}$ with **direct Type-I linear summation across all of $Q_{\mathrm{hi}} = (\mathrm{cut}, S]$** (`#097` `M1` Fubini transpose + Identity `#7` banded multiplicity), collapsing `Q_hi` error to `0.0211 |T|` and anchoring `ratio_hybrid` at `0.7128` (`0.6750` signed) near the Mertens $\ln 2 \approx 0.6931 < 1$ asymptote.

2. **`R8.1-GUARD-GB2` (Superseding `R8-GUARD-GB2` — Disjoint `#067`/`#068` LPF/GPF Conservation & Non-Circular Asymptotic Frontier):**
   Run 8's raw-strike union bound exceeded `1` on `11/12` unfiltered targets (`1.15316..1.90316`) solely because unclipped raw-strike counting double-counts multi-hit composites and omits `#067` LPF first-ownership. Under exact EFT 6-cardinality conservation (`|A_miss| = sum_{q <= isqrt(E)} |H_q^{LPF}(E)| = sum_m |QS_m(E)|`), the true composite miss fraction `|A_miss| / |P_low| = 1 - W(E) / |P_low|` is **strictly `< 1` (`0.513061..0.896374`) across all `12/12` unfiltered targets even without `W_13` filtering** (`0` exceptions). On non-divisible `518,402 E02`, `q <= 13` owners absorb `74.00%` of `P_low` (`82.56%` of `A_miss`), confining all `96` external LPF owners `q > 13` to `15.63%`, while `66.03%–81.59%` of `A_miss` sits in single-hit `#097 M1` `GPF > isqrt(E)` `QS_m` fibers. `F37` phase shifts (`0` discrepancies), One-Arm Ratchet `middleIndices` (`1 - Delta/(2H) -> 1`, `0` bit mismatches), `E -> E + 2` zero-persistence (`100%` disjoint handoffs), and `#128` square-shell linear collapse (`m_E^+(p) in {0, 1}`) provide lossless discrete transport; however, discharging `FactorialCosetSteppingSurvivalGate` (`W(E) >= 1` for all `E >= (7!)^2`) *a priori* without reading `W(E)` post-hoc still requires an *a priori* non-circular bound on the `#067` residual $\sum_{q > N} |H_q^{\mathrm{LPF}}(E)|$ coupled with growing `StepOMC` anchors `N(E)!` and minor-arc / Type-II bilinear control for `Renewal Lemma(H)`.

3. **`R8.1-GUARD-MIG1` (Superseding `R8-GUARD-MIG1` — `ExactSpecies14` `R11` Square Exclusion, 2D Odd-`Omega` Migration & `Q_band` Non-Circularity):**
   On `R11`, `ExactSpecies14` excludes `100%` of `SQ_A, SQ_B, SQ_SQ` across `U <= 36,000`, all `168` prime-square shells `P_n <= 1,000`, and all `T_{z4} \cap R11` scales (`0` exceptions). In 1D (`Z`), `R11` semiprimes are `100%` squarefree `P_B` (`EvenOmega-PB`), isolated by `#028` `Model-B r = -1` on `2 | Omega_Z`; in **both** 2D rings (`Z[i]` and `Z[omega]`), however, `100%` of `T_{z4} \cap R11` has **odd** `Omega_{Z[i]}` and `Omega_{Z[ω]}` (`in {1, 3, 5}`), migrating `R11` semiprimes to `PureP(3)` (`EvenOmega-PB = 0` on `T_{z4} \cap R11` in 2D). Combining `#043` `K_{sigma, tau}(720, 30, t)`, `#028` `Model-B r = -1`, and `#068` `QS_m` (`100%` of `R11` semiprimes having `m = p_1 in Q_band`) provides an exact zero-slack structural decomposition (`P_A \sqcup P_B` after `P_SQ/C_A` cancellation), but remains **strictly circular without `Q_band` divisibility** for separating `P_A` primes from `R11` semiprimes `P_B`.

---

## 4. Cleaned Run 8 Part I Lean 4.36 Module Plan (`LAW-4` & `152/152` Canonical Freeze Compliant)

All modules below strictly obey `LAW-1`–`LAW-5` (`< 900` lines each, `0` `sorry`, `0` `admit`, `0` `omega`, `0` `decide`, `0` `native_decide`, `0` `bv_decide`, `0` custom `axiom`, `0` `maxRecDepth`/`maxHeartbeats` overrides, `--wfail`, `#print axioms` subset `{propext, Classical.choice, Quot.sound}`).

- **Namespace Relocation & Freeze Compliance (`ORIGINAL_REQUEST.md` Requirement `R4`):**
  - Run 8 drafted Modules 1 and 2 inside canonical Stage 2/3 folders (`PrimePulseGenerator/` and `ExactSpecies/`). To preserve the **`152/152` canonical freeze**, **ALL** pure-discrete `LAW-4` (`0 R/C`, `0 Classical`) foundation modules are relocated strictly under **`Goldbach/Research/PairedContinuation/`** (`117` files currently, `0` `>= 900`L).
  - Canonical `PrimePulseGenerator/`, `ExactSpecies/`, and `LegendreClosure/` remain **100% untouched**.
  - Analytic `R/C` bridges reside strictly under **`RiemannHypothesis/Research/`**, with **`RiemannHypothesis/Research/ExternalMathStage10CrossWiringBridge.lean` explicitly frozen at `841` lines**.

### 4.1 Part I-A: Pure-Discrete `LAW-4` Core (`Goldbach/Research/PairedContinuation/`, `0 R/C`, `0 Classical`, `< 900`L)

| # | Cleaned Target Module (`Goldbach.Research.PairedContinuation`) | Budget | Canonical / Research Dependencies (Read-Only) | EFT-Native Definitions & Theorems (Run 8 + Run 8.1 Refits) |
|---|---|---|---|---|
| **1** | `Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalk.lean` *(relocated out of `PrimePulseGenerator/`)* | `~380`L | `#131` `SquareOnsetWaveSumBridge`, `SignedWaveSum`, `#013` `WaveShearQuotientWitness` | Operational `endpointSumFromTo` forms (`#1–#12`, `#7` `[S/2, S]` & Polignac `(S/k, S/(k-1)]`, `#8` corner-hop, `#13` 3-ch RSC telescoping), `#14` generic `[CommRing alpha]` `T_hat(z) = z(z+1)` & `S_hat(a,b) = (b-a+1)(a+b)` (ready for `Z`, `Z[i]`, `Z[omega]`), `#15` Method 2 `W(X)`/`I(a,b)` walk identities. |
| **2** | `Goldbach/Research/PairedContinuation/OddChannelInvarianceAndSquierCone.lean` *(relocated out of `ExactSpecies/`)* | `~440`L | `#027` `ExactSpecies_canonicalDefinitions` (`#025` Formula Set I), `#043` `ExactFlicker`, `RSC_canonicalDefinitions`, Module `1` | `B = sum sqExp` `Omega`-conservation, `#025` Formula Set I (`H_P..H_PQC -> D_PA..D_PSQC`) + `H_P * H_Q` decoupling, **Odd-Integer Channel Invariance** (`2 \nmid N` in `Z[i]`, `3 \nmid N` in `Z[omega]`) proving strictly the `6` intra-channel transitions, `Q1`/`S6` gauge crosswalks, 2D Gaussian 3-ch RSC along `ColumnLatticeClock`, and `S_hat`/`T_hat` Squier cone equivalence `b^4 + a^4 > 6 a^2 b^2`. |
| **3** | `Goldbach/Research/PairedContinuation/LegendreR11DualRingExclusionBridge.lean` | `~360`L | `FourRailPrimeSpecies`, `NativeOmegaV4_QuarterTurnRotor`, `#043` `ExactFlicker`, `#028` `PseudoRSC`, `#068` `QuotientWaveShearCRT`, Module `2` | **`R8.1-GUARD-MIG1` & `R8-T1` / `R8.1-W3`:** `Delta_joint` on `R11`, Jacobi/rotor lock `DeltaOmega_{Z[i]} == DeltaOmega_{Z[omega]} == Omega - 1 (mod 2)`, `r11_zero_jump_excludes_semiprimes`, `R11` `SQ_A/SQ_B/SQ_SQ = 0` across `K_{sigma,tau}(720, 30, t)` & prime-square shells, `#028` `Model-B r = -1` 1D `EvenOmega-PB` vs. 2D odd-`Omega` (`PureP(3)`) migration on `T_{z4} \cap R11`, and `#068` `QS_m` (`m in Q_band`) non-circularity scope. |
| **4** | `Goldbach/Research/PairedContinuation/TwinPolignacCofactorAndCrossOrderingBridge.lean` | `~460`L | `LegendreFourthRootShadowFloorAndRegime3`, `Batch24LegendreTriprimeCeilingAndZeroLossRigidity`, `#043` `ExactFlicker`, Module `1` | **`R8-T2` + `R8.1-W1`:** `S >= 4` parity lock (`all_odd T_{z4}`), `#7` `[S/2, S]` multiplicity `<= 2` & Twin/rough cofactor lock (`S=5` `(9,11)` witness), `(S/k, S/(k-1)]` Polignac gap `<= 2(k-1)`, `#8` hyperbola cross-ordering (`S >= 1` odd, `S >= 4` all, `S=3` `(10,15)` sharpness), `#10`/`#12` on `T_{z4}` triprimes vs. `G2.63`, and `#043` `pulseGridFlickerPoly == quotientZoneFlickerPoly` + 7-quota `ExactFlickerCertificate` on `T_{z4}`. |
| **5** | `Goldbach/Research/PairedContinuation/NativeOSPFtdmParsevalTypeIBridge.lean` | `~560`L | `#067` `OMC5iBER_Definition`, `#068` `QuotientWaveShearCRT`, `#125` `KorialFTDMFilterBank`, `#097` `OvercomingSelbergParity`, `#028` `Model-B`, Module `4` | **`R8.1-GUARD-L2` (`W1` Refit):** Exact `#067`/`#068` disjoint LPF/GPF zero-slack partition (`sum |H_q^{LPF}| == sum |QS_m| == |T_{z4}| - pi_shell`) equated to `OSP-06` `O_actual`, `#125` `wOrthZ` (`denom = q` strictly) + filter-bank `parsevalE2Q` (`Q_lo` CS `o(|T_{z4}|)`), and **direct Type-I linear summation across all of `Q_hi = (cut, S]`** via `#097` `M1` transpose + Identity `#7` (replacing Run 8's inflated `Q_hi` Cauchy–Schwarz). |
| **6** | `Goldbach/Research/PairedContinuation/SemiprimeWitnessRSCMod12LockBridge.lean` | `~540`L | `#107` `SemiprimeWitness`, `SemiprimeDifference`, `Mod12SquareImmunityAndF37`, `#025`/`#027`, Modules `1`, `2` | **`R8-T3` Part 1 + `R8-T4` Part 2A + `R8.1-W2` `F37`:** Identity `#9` on `UpperCompositeFactorWitness`, `2r = tR + tS + tC` 3-ch RSC reflection, `E04/E10` `SQ_A = 0` + `8/8` Mod-30 immunity + `no_cube_on_one_mod_three`, Identity `#2 -> #8` collapse, `F37` `upperWavePhase_eq_lower_add_targetShift` + `waveClockHitCountNat` + `ReflectedWaveAddress` borrow law, and `Z[i] x Z[omega]` Mod-12 rank lock (`R_1` vs. `R_2 u R_3` disjointness on `E04/E10`). |
| **7** | `Goldbach/Research/PairedContinuation/BilateralPrimorialOSPGoldbachBridge.lean` | `~580`L | `#067` `OMC5iBER_Definition`, `#068` `QuotientWaveShearCRT`, `FactorialCosetOMCRatchet`, `SemiprimeWitnessLock`, `GoldbachReflectedFourthRootShadowBridge`, Module `6` | **`R8.1-GUARD-GB2` (`W2` Refit):** Full pure `PA-PA` OMC 6-cardinality conservation + `#067`/`#068` disjoint `H_q^{LPF}`/`QS_m` zero-slack partition (`|A_miss| / |P_low| < 1` unfiltered), `#107` `(R_1, R_2, R_3)` decomposition, `FactorialCosetOMCRatchet` `middleIndices` / `1 - Delta/(2H)` core retention & Extremis vs. Middle split, `A.9` `F_{P_E}^{OMC}` (`[u^0] == W(E)`, gap-interior lock, `#128` linear collapse `m_E^+(p) in {0, 1}`), and `A.10` `Phi_E^{Sh}` + `E -> E + 2` zero-persistence (`Supp_E^+(a)` disjoint `Supp_{E+2}^+(a)`). |

### 4.2 Part I-B: Analytic `R`/`C` Bridges (`RiemannHypothesis/Research/`, `< 900`L Each; `ExternalMathStage10CrossWiringBridge.lean` Frozen at `841`L)

| # | Target Module (`RiemannHypothesis.Research`) | Budget | Upstream Dependencies | Analytic Definitions & Theorems Formalized |
|---|---|---|---|---|
| **8** | `RiemannHypothesis/Research/SmoothMellinHuxleyCollarG4ABridge.lean` | `~580`L | `DistinctCharDeuringHeilbronnTightEngine`, `BohrLandauPrimeExMollifierZeroDensityEngine`, `GRH61aTwinGate4EnvelopeAndGuardT4Bridge` | `C^infty` Gaussian-Mellin `shiftedGaussianConv` kernel + `GRH61a` `1/42` + `GRH60b` `Q^{A(1-sigma)}` collar interface (`A in [2.0, 2.40]`), proving the exact `sigma_v` saddle-wall lower bound (`k_deep >= 2A + sigma_v^2/(2 log Q)`) and formalizing `R8-GUARD-T5`. |
| **9** | `RiemannHypothesis/Research/Matched2DThetaWaxmanBeyondOneBridge.lean` | `~560`L | `ComplexSmoothFlickerAndPseudoAbsorberBridge`, `UnifiedColumnLatticeFPSKClockBridge`, `Eisenstein6KAndSmoothHannPoissonBridge`, `EvenOmegaSquareAndPBExactFlicker`, Module `2` | Scale-matched `e^{-pi |z|^2 / X_alpha}` 2D Hecke-theta family (`Z[i]` `4k` & `Z[omega]` `6k`) against `H_{pi,e}` bandpass, `Var(S_split) = Diag + OffDiag` band decomposition, 2D `#028` `Model-B r = -1` `S^{Model B}(-1) + S = 2 S_{EvenOmega-PB}` smooth isolation, and 2D Gaussian scan-line `tR_g -> tS_g + tC_g` energy transfer. |
| **—** | `RiemannHypothesis/Research/ExternalMathStage10CrossWiringBridge.lean` | **`841`L (FROZEN)** | Existing Stage 10 analytic hub | **Frozen at `841` lines** (`wc -l` verified) — zero new edits permitted under Run 8 Part I. |
