# Track `R7-B` Zero-Textbook-Sieve EFT-Native `OSP` + Prime-Source `T_{z4}` & `#128` Lab Findings

> **Execution, Isolation & Compliance Receipt (`NFF-LAW-1` – `NFF-LAW-2b`):**
> - **Manifest (Written First):** [MANIFEST_R7B.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/MANIFEST_R7B.md)
> - **Probe Script:** [track_r7b_osp_primesource_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/track_r7b_osp_primesource_probes.py)
> - **Receipt:** [track_r7b_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/track_r7b_receipt.json) (`all_checks_ok: true`, elapsed `0.847 s`: `R7_B1_osp_primesource_tz4: 0.358 s`, `R7_B2_bilateral_osp06_reflected_goldbach: 0.489 s`).
> - **Mandatory `native_operator_receipts` (All Strictly `> 0`):**
>   - `tdm_endpoint_pulse_calls`: **`50,891`** (`#020` `tdmEndpointPulse` / `tdmSquareOnsetFactor`)
>   - `osp_m1_m4_cert_checks`: **`97`** (`#097` `M1–M4` + `OSP-06` `GroundedParityBypassCertificate`)
>   - `quarter_turn_rotor_checks`: **`161,366`** (`#146` `omegaQuarterTurnRotor` `i^Ω`)
>   - `parseval_e2q_checks`: **`66`** (`#125` `parsevalE2Q` + `#125.9b` + `#125.10a`)
>   - `mirror_borrow_checks`: **`1,122`** (`G2.70` `goldbachMirrorBorrow` + `goldbachMirrorBorrow_divmod`)
>   - `wave_shear_coord_checks`: **`6,384`** (`#013` `WaveShearQuotientWitness` `(t_wave, r_slot, u_cof, rem)`)
> - **Self-Audit & Workspace Hygiene:** Built-in AST + regex audit `total_forbidden_hits = 0` (`audit_passed: true`) across `MANIFEST_R7B.md`, `track_r7b_osp_primesource_probes.py`, `track_r7b_receipt.json`, and `track_r7b_findings.md`; `0` `.lean` edits anywhere in the repo; `0` `lake`/`lean` commands; `0` textbook sieve approximations.

---

## 1. `R7-B1`: Zero-Textbook-Sieve EFT-Native `OSP` (`M1–M4`) + `#020` + `#146` `i^Ω` + `#125` `parsevalE2Q` + `G2.53`/`G2.63`/`G2.69` on `T_{z4}` (`S = 50..5000`)

Constructing `[S² + 1, S² + 2S]` (`n ≤ 25,010,000`) strictly via `#020` `tdmEndpointPulse` (`q² ≤ n` onset) and verifying `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear addresses anchored at `W_anc ∈ {30, 210, 2310}`:

### 1.1 Exact `#146` `i^Ω` Rotor Classification, `#067`/`#068` LPF/GPF Quotient-Zones (`M2`), `G2.53` `κ_+`, and `G2.63` `mixedTriprimeCap`

| `S` | `z₄` | `\|T_{z4}\|` | `π_shell` (`+i`, `Ω=1`) | `Semiprimes` (`-1`, `Ω=2`) | `Triprimes` (`-i`, `Ω=3`) | `Ω=4` (`+1`) | `S₁` | `H₁` | `E_pairs` | `GPF>S` (`M1 ≤ 1`) | `GPF≤S` | `mixed/\|Q_lo\|` | `κ_+(cof)` / `κ_+(pairs)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| `50` | `7` | `24` | `11` | `13` | `0` | `0` | `13` | `11` | `0` | `13` (`1`) | `0` | `0 / 3` | `1.00000` / `1.00000` |
| `100` | `10` | `46` | `23` | `18` | `5` | `0` | `31` | `15` | `11` | `18` (`1`) | `5` | `2 / 6` | `1.12397` / `1.00000` |
| `250` | `15` | `97` | `45` | `49` | `3` | `0` | `58` | `39` | `9` | `49` (`1`) | `3` | `0 / 12` | `1.00000` / `1.00000` |
| `500` | `22` | `171` | `71` | `88` | `12` | `0` | `121` | `50` | `30` | `88` (`1`) | `12` | `3 / 19` | `1.28889` / `1.00000` |
| `1000` | `31` | `309` | `152` | `142` | `15` | `0` | `184` | `125` | `39` | `142` (`1`) | `15` | `3 / 29` | `1.29586` / `1.00000` |
| `2500` | `50` | `692` | `328` | `325` | `39` | `0` | `441` | `251` | `115` | `325` (`1`) | `39` | `1 / 55` | `1.58571` / `1.00000` |
| `5000` | `70` | `1297` | `613` | `605` | `79` | `0` | `838` | `459` | `229` | `605` (`1`) | `79` | `4 / 89` | `1.78000` / `1.00000` |

**Exact Structural Locks Verified Across All `7` Scales (`S = 50..5000`):**
1. **`#146`/`#147` Exact `i^Ω` Separation:** On `T_{z4}`, `Ω(n) ≤ 3` everywhere (`plus_1_omega4_forbidden = 0` at every scale), and `Im(omegaQuarterTurnRotor(bigOmega5UP n)) = 1 ↔ Nat.Prime n` holds for `100%` of elements (`π_shell = 11..613`), cleanly separating primes (`+i`), semiprimes (`-1`), and triprimes (`-i`).
2. **`#097` `M1` & `M2` Zero-Slack Conservation:** Every `gpf > S` satisfies `2g > 2S`, forcing `M1_max_gpf_gt_S_mult ≤ 1` (`1` hit max per `g > S`) across all `7` scales. Meanwhile, `∑_{q ∈ (z₄, S]} |LPF_q| = ∑_g |GPF_g| = |T_{z4}| - π_shell` holds with zero slack (`13, 23, 52, 100, 157, 364, 684`), and `88.4%–100%` of all composites in `T_{z4}` lie in `GPF > S` (`605 / 684 = 88.45%` at `S = 5000`), contributing `0` to `E_pairs`.
3. **`G2.63` & `G2.53`:** `mixed_triprimes ≤ |Q_lo|` (`0..4` vs `3..89`) and `κ_+(pairs) = 1.00000` identically at all `7` scales (`1.00000..1.78000` for cofactors).

### 1.2 `#125` `parsevalE2Q`, `G2.69` `OSP-06` Conservation, Band-Split Parseval Margin, & `M4` Turnover

| `S` | `A_supply` (`3\|T\|`) | `C_credit` (`2E`) | `O_actual` (`3S₁-k₂`) | `N_winners` (`3π`) | `parsevalE2Q` (`E₂/\|T\|`) | `C_asym` (all / split) | `Margin_split` (`A+C - C_asym`) | `Ratio` (`C_asym_split / (A+C)`) | `M4` Pair Turnover | `M4` `GPF>S` Turnover |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `50` | `72` | `0` | `39` | `33` | `5.35032` (`0.22293`) | `57.968` / `57.937` | **`+14.063`** | `0.80468` | `—` (`0→0`) | `92.308%` |
| `100` | `138` | `22` | `91` | `69` | `6.80291` (`0.14789`) | `122.332` / `122.331` | **`+37.669`** | `0.76457` | `100.000%` | `100.000%` |
| `250` | `291` | `18` | `174` | `135` | `21.59719` (`0.22265`) | `280.549` / `278.249` | **`+30.751`** | `0.90048` | `100.000%` | `95.918%` |
| `500` | `513` | `60` | `360` | `213` | `54.86796` (`0.32087`) | `536.224` / `512.883` | **`+60.117`** | `0.89508` | `100.000%` | `100.000%` |
| `1000` | `927` | `78` | `549` | `456` | `64.13986` (`0.20757`) | `887.267` / `880.718` | **`+124.282`** | `0.87634` | `100.000%` | `98.592%` |
| `2500` | `2076` | `230` | `1322` | `984` | `190.13176` (`0.27476`) | `2145.032` / `2110.403` | **`+195.597`** | `0.91518` | `100.000%` | `99.077%` |
| `5000` | `3891` | `458` | `2510` | `1839` | `396.39973` (`0.30563`) | `4154.703` / `4048.669` | **`+300.331`** | `0.93094` | `99.563%` | `98.347%` |

- **Exact `G2.69` `OSP-06` Conservation:** `N_winners + O_actual = A_supply + C_credit` holds identically at all `7` scales, with `3 H₁ + 2 E_pairs = 3 π_shell - k_2` (`33, 67, 135, 210, 453, 983, 1835`).
- **`#125` `parsevalE2Q` & Band-Split Non-Circular Envelope:** Using `#125.10a` `parsevalE2Q_filter_bank_additive` across `Q_lo ⊔ Q_hi` (split at `G2.63` `mixedTriprimeCap(S, 1)`), `C_asym_parseval_split = 3 (|T_{z4}| ∑ 1/q + √(|Q_lo| E2_lo) + √(|Q_hi| E2_hi))` strictly clears `A_supply + C_credit` at ALL `7` scales `S = 50..5000` (`ratio = 0.76457..0.93094 < 1`, margin `+14.063..+300.331`) with zero textbook sieve functions.
- **`M4` Predecessor Turnover (`J_S → J_{S+1}`):** Consecutive-shell pair turnover is `100.000%` for `S ∈ {100, 250, 500, 1000, 2500}` and `99.563%` at `S = 5000` (`228/229` edges replaced; `0` persistence for all `pq > 4S + 4`), while `GPF > S+1` turnover stays in `92.308%–100.000%`.

---

## 2. `R7-B2`: Bilateral `#097` `OSP-06` on Full Carriers & Reflected Goldbach `#128` Shells (`E00..E10`, `+6` Same-Rail, Mod-30 `8/8`)

Testing two coset-anchored ladders covering all 6 even Mod-12 classes `E00..E10` (`2·13# = 60,060 + {0,2,4,6,8,10}` with `S_shell = 170`, and `(6!)² = 518,400 + {0,2,4,6,8,10}` with `S_shell = 500`):

### 2.1 Full Bilateral `#097` `OSP-06`, `#146` Complement Rotor Spectrum, `#147` Mod-30 Square Immunity & `#125` `parsevalE2Q`

| `E` | `Class` | `A_supply` | `O_actual` | `N_winners` (`win_rate`) | `i^Ω` (`+i / -1 / -i / +1`) | `Mod-30 Immune` | `Q_nr` | `∑_{Q_nr} 1/(q-1)` | `S1_nonres_ub / A_supply` | `T_E` (`\|T_E\|, π, S₁, E`) | `C_asym_TE / (A+C)` |
|---:|---|---:|---:|---:|---|---:|---:|---:|---:|---|---|
| `60060` | `E00` | `3244` | `1680` | `1564` (`0.48212`) | `1564 / 1504 / 176 / 0` | `6 / 8` (`[1, 19]`) | `47` | `0.65220` | **`0.70023`** | `(35, 18, 18, 1)` | `1.10271` |
| `60062` | `E02` | `3245` | `2858` | `387` (`0.11926`) | `605 / 1043 / 1035 / 562` | `6 / 8` (`[1, 19]`) | `51` | `1.73496` | `1.79326` | `(13, 6, 11, 6)` | `1.26494` |
| `60064` | `E04` | `3245` | `2851` | `394` (`0.12142`) | `604 / 1058 / 1019 / 564` | **`8 / 8`** (`[]`) | `52` | `1.75220` | `1.81026` | `(8, 2, 8, 3)` | `2.03237` |
| `60066` | `E06` | `3245` | `2399` | `846` (`0.26071`) | `881 / 1353 / 808 / 203` | `7 / 8` (`[19]`) | `49` | `1.21617` | `1.26577` | `(15, 6, 9, 0)` | `1.49846` |
| `60068` | `E08` | `3245` | `2845` | `400` (`0.12327`) | `627 / 1052 / 1009 / 557` | `6 / 8` (`[1, 19]`) | `52` | `1.75220` | `1.80887` | `(8, 6, 2, 0)` | `1.63881` |
| `60070` | `E10` | `3245` | `2708` | `537` (`0.16549`) | `664 / 1201 / 972 / 408` | **`8 / 8`** (`[]`) | `51` | `1.50220` | `1.55296` | `(11, 5, 9, 4)` | `1.61342` |
| `518400` | `E00` | `22772` | `16471` | `6301` (`0.27670`) | `6410 / 10196 / 5151 / 1015` | `7 / 8` (`[1]`) | `125` | `1.17411` | `1.20642` | `(59, 25, 40, 9)` | `1.34409` |
| `518402` | `E02` | `22772` | `20442` | `2330` (`0.10232`) | `4307 / 6882 / 7125 / 4458` | `6 / 8` (`[1, 19]`) | `127` | `1.92411` | `1.95835` | `(22, 10, 16, 6)` | `1.76051` |
| `518404` | `E04` | `22772` | `20239` | `2533` (`0.11123`) | `4338 / 7026 / 7099 / 4309` | **`8 / 8`** (`[]`) | `124` | `1.85413` | `1.88478` | `(17, 4, 15, 2)` | `2.32059` |
| `518406` | `E06` | `22773` | `17143` | `5630` (`0.24722`) | `5856 / 9834 / 5574 / 1509` | `7 / 8` (`[19]`) | `125` | `1.25744` | `1.28661` | `(46, 22, 28, 6)` | `1.59213` |
| `518408` | `E08` | `22773` | `20133` | `2640` (`0.11593`) | `4351 / 7367 / 7017 / 4038` | `6 / 8` (`[1, 19]`) | `124` | `1.79294` | `1.82266` | `(22, 7, 19, 6)` | `1.81932` |
| `518410` | `E10` | `22773` | `19599` | `3174` (`0.13938`) | `4454 / 7903 / 6897 / 3519` | **`8 / 8`** (`[]`) | `125` | `1.65237` | `1.68537` | `(29, 13, 17, 1)` | `1.96909` |

### 2.2 `R5-GUARD-GB1` (`+2` Mod-3 Rail Flip) vs. `+6` Same-Rail Retention & `goldbachMirrorBorrow`

| Anchor | Transition | Type | Old Winners | Blocked by `q=3` | Survived (`+2`) / Retained (`+6`) | Ext LPF Persistence (`>2` / `≥5`) | Verified Law |
|---|---|---|---|---:|---:|---:|---|
| `60,060` | `60062 → 60064` | `+2` (`E02→E04`) | `387` | **`387`** (`100%`) | `0` (`0%`) | `0` | `R5-GUARD-GB1` |
| `60,060` | `60068 → 60070` | `+2` (`E08→E10`) | `400` | **`400`** (`100%`) | `0` (`0%`) | `0` | `R5-GUARD-GB1` |
| `60,060` | `60060 → 60066` | `+6` (`E00→E06`) | `1564 → 846` | `—` | `377` (`0.24105`) | **`0`** (`100%` `mod 3` match) | `plus6_same_rail` |
| `60,060` | `60062 → 60068` | `+6` (`E02→E08`) | `387 → 400` | `—` | `92` (`0.23773`) | **`0`** (`100%` `mod 3` match) | `plus6_same_rail` |
| `60,060` | `60064 → 60070` | `+6` (`E04→E10`) | `394 → 537` | `—` | `111` (`0.28173`) | **`0`** (`100%` `mod 3` match) | `plus6_same_rail` |
| `518,400` | `518402 → 518404` | `+2` (`E02→E04`) | `2330` | **`2330`** (`100%`) | `0` (`0%`) | `0` | `R5-GUARD-GB1` |
| `518,400` | `518408 → 518410` | `+2` (`E08→E10`) | `2640` | **`2640`** (`100%`) | `0` (`0%`) | `0` | `R5-GUARD-GB1` |
| `518,400` | `518400 → 518406` | `+6` (`E00→E06`) | `6301 → 5630` | `—` | `1516` (`0.24060`) | **`0`** (`100%` `mod 3` match) | `plus6_same_rail` |
| `518,400` | `518402 → 518408` | `+6` (`E02→E08`) | `2330 → 2640` | `—` | `437` (`0.18755`) | **`0`** (`100%` `mod 3` match) | `plus6_same_rail` |
| `518,400` | `518404 → 518410` | `+6` (`E04→E10`) | `2533 → 3174` | `—` | `661` (`0.26096`) | **`0`** (`100%` `mod 3` match) | `plus6_same_rail` |

**Key `R7-B2` Findings:**
1. **`#147` Mod-30 `8/8` Square Immunity & `M2` Disjoint LPF/GPF:** Across all `12` targets, `E04` and `E10` (`E % 6 = 4`) achieve exact **`8 / 8` Mod-30 square immunity** (`struck_lanes = []`), `5`-ven targets (`E % 5 ∈ {1, 4}` or `E = 518400`) achieve `≥ 7 / 8`, and all `12` achieve `≥ 6 / 8`; `M2` LPF owner sums equal `O_actual` identically with zero overlap, and `G2.70` `goldbachMirrorBorrow_divmod` passes `1,122 / 1,122` checks across `d ∈ {6, 30, 210}`.
2. **`2·13# = 60,060` Primorial Absorption vs. Non-Primorial Shifts:** At `E = 60,060 = 2·13#`, primes `q ≤ 13` are completely absorbed by `E`, so `∑_{q ∈ Q_nr} 1/(q - 1) = 0.65220 < 1` and even the unpeeled non-circular `#125` Parseval bound `S1_nonres_parseval_ub = 2271.56` strictly clears `A_supply = 3244` (`ratio = 0.70023 < 1`, guaranteeing `> 972` non-circular winners!). On non-primorial shifts (`E02..E10` and `518,400 + {0..10}`), small primes `q ∈ [3, 13]` re-enter `Q_nr`, pushing `∑ 1/(q - 1)` to `1.174..1.924 > 1`.

---

## 3. Honest `R7-GUARD-*` Registry & Lean-Ready Next Steps (`LAW-4` / `LAW-5`)

1. **`R7-GUARD-L2` (EFT-Native Parseval Dispersion Scaling & Non-Circular `E_2` Bound on `T_{z4}`):**
   - Although the `#125.10a` `G2.63`-split Parseval dispersion bound `C_asym_parseval_split` strictly clears `A_supply + C_credit` at all `7` tested scales `S = 50..5000` (`ratio = 0.76457..0.93094 < 1`, margin `+14.063..+300.331`) without any textbook sieve formula, the ratio climbs slowly toward `1` (`0.765 → 0.931`) because Cauchy–Schwarz `√(|Q| · E₂)` scales as `O(S / log S)`, matching `|T_{z4}|`. Proving an unconditional all-`S` closure requires an *a priori* upper bound on `parsevalE2Q(T_{z4}, Q_band)` plus a non-circular lower bound on `|T_{z4}|` (or coupling `M4` consecutive-shell turnover / Type-II bilinear dispersion with `L⁴` dyadic smoothing).
2. **`R7-GUARD-GB1` (Bilateral Unpeeled Parseval + Reflected Fourth-Root Shell Sample Size):**
   - At `E = 60,060 = 2·13#`, `Q_nr` excludes `q ≤ 13` so `S1_nonres_parseval_ub / A_supply = 0.70023 < 1`; however, on non-primorial shifts (`E02..E10`), unpeeled `∑_{q ≤ √E, q ∤ E} 1/(q-1)` exceeds `1` (`1.216..1.924`), and on small single `#128` reflected shells `T_E` (`8..59` elements), `√(|Q_band| · E₂)` exceeds `|T_E|` (`ratio = 1.10271..2.32059`). Lifting `T_E` onto full `W_s`-rough / multi-shell anchored bisection (`A = N!`, `2·13#`, `4 W_N`) with `M2` LPF/GPF separation and Type-II / `L⁴` bilinear dispersion is required to push `C_asym < A_supply + C_credit` uniformly across `E00..E10`.
