# Run 8.1 Worker 2 (`R8.1-W2`) Findings — Goldbach Pure `PA-PA` OMC 6-Cardinality Conservation, Disjoint `#067`/`#068`, `F37`, One-Arm Ratchet & `#025` Exact Flicker

> **Execution, Isolation & `NFF-LAW-2c` Compliance Receipt:**
> - **Manifest (Written First):** `MANIFEST_R8_1_W2.md`
> - **Probe Script:** `probe_r8_1_w2_goldbach_omc_f37_ratchet.py`
> - **JSON Receipt:** `receipt_r8_1_w2.json` (`run_id: "Run8.1-EFT-Native-Refit-Lab-R8.1-W2"`, `all_checks_ok: true`, `total_forbidden_hits: 0`)
> - **Mandatory `native_operator_receipts` (All Strictly `> 0`):**
>   - `omc_6card_conservation_checks`: **`24`** (`12` subhalf + `12` full `[3, M - 1]` carriers)
>   - `disjoint_lpf_gpf_owner_checks`: **`12`** (`#067` `H_q^{LPF}` + `#068` `QS_m` zero-slack partitions)
>   - `f37_phase_shift_checks`: **`55,474`** (`F37` `beta^+ == (beta^- + Delta) mod T`, `p^e | E` collapse, `waveClockHitCountNat`)
>   - `ratchet_middle_retention_checks`: **`10,295`** (`ForwardBitmapStepping` `replayed_middle` bits + `FactorialCosetOMCRatchet` resets)
>   - `formula_set1_exact_species_checks`: **`73,730`** (`#025`/`#027` `ExactSpecies14` + Formula Set I `H_P..H_PQC -> D_PA..D_PSQC`)
>   - `wave_shear_live_carrier_checks`: **`941,412`** (`#013` `(t_wave, r_slot, u_cof, rem)` live checks across Wave-0 $\to$ Wave-$t$ RASTER + every composite carrier obstruction)

---

## 1. Wave-0 $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ RASTER Construction (`A = 720`, `[0, 518,410]`)

- Built purely from `#020` integer-division pulses `b_pulse(q, x) = x // q - (x - 1) // q` and `tdmEndpointPulse` (`128` Square-Cutoff primes `<= 720`), propagating `360` odd Wave-0 slots (`192` coprime-to-`720` slots + `3`/`5` multiples) across `t_wave = 0..720` via `F37` `lowerWavePhase(720, q, 1, r_slot)`.
- Populated **`216,267`** composite `(t_wave, r_slot)` slot records `(d_lpf, u_cof, rem = 0)` inside per-wave dictionaries (zero flat `[0..max_n]` lookup arrays), verifying live `#013` `720 * t_wave + r_slot == d * u_cof + rem` across **`941,412`** total checks (`0` discrepancies).

---

## 2. OMC 6-Cardinality Conservation & Disjoint `#067`/`#068` vs. Run 8 Inflated Raw-Strike Ratios (`12` Targets)

Across both coset ladders `2 * 13# = 60,060 + {0,2,4,6,8,10}` (`M = 30,030..30,035`) and `(6!)^2 = 518,400 + {0,2,4,6,8,10}` (`M = 259,200..259,205`), both `subHalfLowerPrimeRadii M` (`[M//2 + 1, M - 1]`) and the full odd carrier `[3, M - 1]` satisfy **both** OMC 6-cardinality conservation laws with **`0` exceptions**:
$$|\mathcal{P}_{\mathrm{low}}| = W(E) + |A_{\mathrm{miss}}| = W(E) + \sum_{q \le \sqrt{E}} |H_q^{\mathrm{LPF}}(E)| = W(E) + \sum_m |\mathrm{QS}_m(E)|,$$
$$W(E) = |\mathcal{P}_{\mathrm{low}}| + |\mathcal{P}_{\mathrm{up}}| - |W_{\mathrm{win}}| + |\mathrm{CC}|.$$

### 2.1 Before (Run 8 Raw-Strike) vs. After (Run 8.1 Disjoint `#067`/`#068` LPF/GPF) on `subHalfLowerPrimeRadii M`

| `E` | Rail | `|W_win|` | `|P_low|` | `|P_up|` | `|CC|` | `W(E)` | `|A_miss|` | `W_1 - W_3` ($\chi_4$) | R8 Raw `S_1 / |P_low|` | R8.1 Exact `|A_miss| / |P_low|` | `q <= 13` Share of `|P_low|` | `q > 13` Share of `|P_low|` | `GPF > isqrt(E)` (`QS_m`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `60060` | `E00` | `7507` | `1493` | `1429` | `5312` | `727` | `766` | `+19` | `0.62620` | **`0.513061`** | `0.000000` (`0`) | `0.513061` (`766`) | `625 / 766` (`81.59%`) |
| `60062` | `E02` | `7507` | `1493` | `1429` | `4764` | `179` | `1314` | `-27` | `1.70896` | **`0.880107`** | `0.747488` (`1116`) | `0.132619` (`198`) | `885 / 1314` (`67.35%`) |
| `60064` | `E04` | `7508` | `1493` | `1429` | `4769` | `183` | `1310` | `-3` | `1.72620` | **`0.877428`** | `0.748828` (`1118`) | `0.128600` (`192`) | `865 / 1310` (`66.03%`) |
| `60066` | `E06` | `7508` | `1493` | `1429` | `4975` | `389` | `1104` | `+23` | `1.19018` | **`0.739451`** | `0.492967` (`736`) | `0.246484` (`368`) | `797 / 1104` (`72.19%`) |
| `60068` | `E08` | `7508` | `1492` | `1429` | `4767` | `180` | `1312` | `-8` | `1.72620` | **`0.879357`** | `0.745308` (`1112`) | `0.134048` (`200`) | `878 / 1312` (`66.92%`) |
| `60070` | `E10` | `7508` | `1492` | `1429` | `4829` | `242` | `1250` | `+2` | `1.47620` | **`0.837802`** | `0.659517` (`984`) | `0.178284` (`266`) | `894 / 1250` (`71.52%`) |
| `518400` | `E00` | `64800` | `10644` | `10193` | `46920` | `2957` | `7687` | `-23` | `1.15316` | **`0.722191`** | `0.312195` (`3323`) | `0.409996` (`4364`) | `5657 / 7687` (`73.59%`) |
| `518402` | `E02` | `64800` | `10644` | `10192` | `45067` | `1103` | `9541` | `-7` | `1.90316` | **`0.896374`** | `0.740041` (`7877`) | `0.156332` (`1664`) | `6491 / 9541` (`68.03%`) |
| `518404` | `E04` | `64800` | `10645` | `10192` | `45135` | `1172` | `9473` | `+40` | `1.83319` | **`0.889901`** | `0.741475` (`7893`) | `0.148426` (`1580`) | `6615 / 9473` (`69.83%`) |
| `518406` | `E06` | `64800` | `10645` | `10192` | `46666` | `2703` | `7942` | `-45` | `1.23650` | **`0.746078`** | `0.378863` (`4033`) | `0.367215` (`3909`) | `5789 / 7942` (`72.89%`) |
| `518408` | `E08` | `64801` | `10645` | `10192` | `45205` | `1241` | `9404` | `-23` | `1.77200` | **`0.883419`** | `0.714984` (`7611`) | `0.168436` (`1793`) | `6604 / 9404` (`70.23%`) |
| `518410` | `E10` | `64801` | `10645` | `10192` | `45443` | `1479` | `9166` | `+31` | `1.63143` | **`0.861062`** | `0.655049` (`6973`) | `0.206012` (`2193`) | `6538 / 9166` (`71.33%`) |

### 2.2 Full Odd Carrier `[3, M - 1]` Conservation & Disjoint Owner Decay Curve (`#107` Mapping)

- **Full `[3, M - 1]` Carrier (`0` exceptions):** At `60,060..60,070`, `|W_win| = 15,014..15,016`, `|P_low| = 3,247`, `W(E) = 1,564 / 387 / 394 / 846 / 400 / 537`, `|A_miss| / |P_low| = 0.518325..0.880813`. At `518,400..518,410`, `|W_win| = 129,599..129,601`, `|P_low| = 22,774..22,775`, `W(E) = 6,301 / 2,330 / 2,533 / 5,630 / 2,640 / 3,174`, `|A_miss| / |P_low| = 0.723325..0.897690`.
- **Disjoint LPF Owner Decay Curve (`518,402 E02` illustrative non-divisible rail):** `q = 3` owns `50.0376%` (`5,326 / 10,644`: `816` `R_2` + `4,510` `R_3`), `q = 5` owns `12.4577%` (`1,326`: `355` `R_2` + `971` `R_3`), `q = 7` owns `6.1161%` (`651`: `224` `R_2` + `427` `R_3`), `q = 11` owns `3.0346%` (`323`: `124` `R_2` + `199` `R_3`), `q = 13` owns `2.3581%` (`251`: `121` `R_2` + `130` `R_3`), while all `96` remaining active owners `q > 13` together take only `15.6332%` (`1,664`) because `q = 3..13` already claimed the earlier composites under `#067` first-ownership!
- **On `60,060` (`2 * 13#`, `E00`):** `q <= 13` takes **`0.000000`** (`0` obstructions) because `q | 60060` forces `q | (E - p) <=> q | p`, impossible on `W_win`.
- **`#068` `QS_m(E)` & `#107` Mapping:** Across all `12` targets, `sum_m |QS_m(E)| == |A_miss|` (`0` slack), `66.03%–81.59%` of `A_miss` sits in single-hit `#097 M1` `GPF > isqrt(E)` fibers, and `#107` `R_2_SQ_A = 0` on all `4` `E04/E10` targets (`0` exceptions).

---

## 3. `F37` Phase-Shift & One-Arm Ratchet Repeating Middle Verification

- **`F37` (`55,474` Checks, `0` Discrepancies):** Across `26` prime powers (`7^1..73^1`, `7^2..19^2`, and divisor powers `2^5, 3^3, 5^2`) and all `12` targets (`A = 720`):
  - `53,818` phase-inversion checks `upperWavePhaseInverted == clockPhaseNat(720, p^e, r_slot - E)` (`0` mismatches).
  - `2,618` `p^e | E` collapse checks confirming `beta^+ == beta^-` (`0` mismatches).
  - `1,656` `waveClockHitCountNat` checks matching direct upper-arm `p^e | (E - (720*t + r_slot))` counts (`0` mismatches).
  - `288` `ReflectedWaveAddress` borrow checks (`tL + tU + borrow == E // 720`, `0` mismatches).
- **One-Arm Ratchet Repeating Middle (`10,295` Checks, `0` Bit Mismatches):**
  - Across all `125` consecutive prime resets `5 -> 7 -> ... -> 719` (`max_gap = 18`), `middleIndices(P) = [P//8, 3*P//8]` retained **`10,291 / 10,291` (`100.00%`)** verbatim bitmap bits (`0` mismatches), with retention rising from `0.666667` (`P = 5 -> 7`) to `0.994382` (`P = 709 -> 719`, vs. `1 - Delta/(2H) = 0.992948`).
  - Anchored factorial resets `H in {720, 1440, 2880, 5040}` with `Delta = 120` verified exact overlap `H/2 - 30` (`330, 690, 1410, 2490`), exact retention `1 - Delta/(2H)` (`0.916667 -> 0.988095`), and exact `+60` core growth.
  - **Repeating Middle vs. Extremis Witness Split:** Across all `12` targets, Repeating Middle `[M//2 + 1, M - 1]` captures **`45.00%–48.01%`** (`179..2,957`) of full `[3, M - 1]` `PA-PA` witnesses, while Extremis `[3, M//2]` captures **`51.99%–55.00%`** (`208..3,344`); even tiny static Extremis banks `[3, 720)` (`8..58` hits) and `7!` square-immune `[420, 4620)` (`55..271` hits) maintain `>= 8` witnesses across every rail.

---

## 4. Mirrored OMC Void Polynomial `F_{P_E}^{OMC}`, Combined Shadow Band `Phi_E^{Sh}` & `#025` Formula Set I

- **`A.9` `F_{P_E}^{OMC}(u, x, y; eta)`:** `[u^0] == W(E)` (`0` exceptions) and `sum_{d >= 1} [u^d] == |A_miss|` (`0` exceptions) across all `12` targets; all `49,499` `A_miss` complements across the `12` targets were verified to sit strictly inside composite prime-gap interiors `(p_i, p_{i+1})`. On `#128` reflected square shells (`J_180, z=32` at 60k; `J_520, z=64` at 518.4k), `m_E^+(p) in {0, 1}` and `W_shell + sum hits == |T_{E,S}|` held on `12/12` targets (`0` collisions, e.g., `518,400`: `27 + 16 = 43`; `518,402`: `7 + 7 = 14`).
- **`A.10` `Phi_E^{Sh}` & `E -> E + 2` Zero-Persistence Stepping:** All `4` quadrants (`[u_-^0 u_+^0] = W(E)`, `[u_-^0 u_+^{>=1}] = |A_miss|`, `[u_-^{>=1} u_+^0] = |B_miss|`, `[u_-^{>=1} u_+^{>=1}] = |CC|`) matched `100%` across `12/12` targets. Across all `10` consecutive `+2` steps (`60,060->60,070`, `518,400->518,410`), **`361,515 / 361,515` (`100.00%`)** shared slots satisfied `Supp_E^+(a) disjoint Supp_{E+2}^+(a)` (`0` overlapping prime owners) and `Delta W == (Rel - Blk) + (Ent_W - Ext_W)` (`0` exceptions; e.g., `518,400 -> 518,402`: `816 - 2,670 = -1,854`; `518,404 -> 518,406`: `2,447 - 916 = +1,531`).
- **`#025`/`#027` Exact Species & Formula Set I (`73,730` Checks, `0` Discrepancies):** Evaluated `ExactSpecies14` (`B = sum sqExp`) on every `E - p` (`p in P_low`, `72,824` elements) and verified exact `Fraction` `mkGlobalExactSpeciesFormulas` (`1 + D_PA + ... + D_PSQC == H_PQC`) across all `12` low-prime shells (`q <= isqrt(E)`) plus `894` individual `A_miss` factor-supports.

---

## 5. Formulated Guardrail: `R8.1-GUARD-GB2` (Superseding `R8-GUARD-GB2`)

> **`R8.1-GUARD-GB2` (Disjoint `#067`/`#068` LPF/GPF Conservation Supersedes Raw-Strike Union Bounds; Non-Circular Asymptotic Closure Frontier):**
> 1. **Finite-Scale Elimination of Raw-Strike Inflation:** Run 8's raw-strike ratio exceeded `1` on `11/12` unfiltered targets (`1.15316..1.90316`) solely because unclipped raw-strike counting double-counts multi-hit composites and ignores `#067` LPF first-ownership. Under exact EFT accounting (`|A_miss| = sum_{q <= isqrt(E)} |H_q^{LPF}| = sum_m |QS_m|`), the true composite miss ratio `|A_miss| / |P_low| = 1 - W(E)/|P_low|` is **strictly `< 1` (`0.513061..0.896374`) across all `12/12` targets even without `W_13` filtering** (`0` exceptions). On non-divisible `518,402 E02`, `q <= 13` owners absorb `74.00%` of `P_low` (`82.56%` of `A_miss`), confining all `96` external LPF owners `q > 13` to `15.63%`, while `66.03%–81.59%` of `A_miss` sits in single-hit `#097 M1` `GPF > isqrt(E)` `QS_m` fibers.
> 2. **Exact Deterministic Transport vs. Non-Circular Asymptotic Frontier:** `F37` phase shifts (`0` discrepancies), One-Arm Ratchet `middleIndices` (`1 - Delta/(2H) -> 1`, `0` bit mismatches), `E -> E + 2` zero-persistence (`100%` disjoint handoffs), and `#128` square-shell linear collapse (`m_E^+(p) in {0, 1}`) provide lossless discrete transport. However, discharging `FactorialCosetSteppingSurvivalGate` (`W(E) >= 1` for all `E >= (7!)^2`) *a priori* without reading `W(E)` post-hoc still requires an *a priori* non-circular upper bound on the `#067` residual `sum_{q > N} |H_q^{LPF}(E)|` (coupled with growing `StepOMC` anchors `N(E)!` and minor-arc / Type-II bilinear control for `Renewal Lemma(H)`).
