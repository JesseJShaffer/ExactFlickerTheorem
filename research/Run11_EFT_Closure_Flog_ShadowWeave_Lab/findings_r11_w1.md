# Findings `R11-W1` — `Flog` / `Plog` Causal Shadow Weave, Pre-Primality Closure-Words, Newtonian `Δ^k` Invariants & Zero-Oracle Local Prime Builder

- **Run ID:** `Run11-EFT-Closure-Flog-ShadowWeave-Lab-R11-W1`
- **Route & Isolation:** Jesse's Protected Route `J1` + `MUR` (`0` `J-ESC` mixing, `0` Mertens patches, `0` Band-2 seam splits)
- **Script:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w1_flog_causal_shadow_weave_prime_builder.py` (pure Python 3 stdlib + direct import from `probe_r11_w4_pn1_braid_b3_b4_lkb_engine.py`)
- **Runtime (`OPENBLAS_NUM_THREADS=1 python3 -B`):** `8.2046 s` (Run 1) / `8.5648 s` (Run 2), strictly `< 180 s`
- **Receipt:** `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w1.json` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)
- **Compact Canonical `"results"` SHA-256 (`2×` Byte-Identical):** `86b3aec30413d388eac37c035c03d99b171c5a3afda7017c46bda7f680c0a4ab`
- **`NFF-LAW-2c+` Audit (`--mode eft`):** `PASS` (`0` violations on script, receipt, and lab directory)

---

## 0. Native EFT Operator Receipts (`#016` / `#020` Pulses & `#013` Wave-Shear)

All `9` counters in `native_operator_receipts` are strictly positive non-boolean integers totaling `29,594,229`:
- `division_difference_pulses`: `26,192,377`
- `wave_shear_witness_checks`: `2,944,316`
- `tdm_endpoint_pulse_checks`: `419,527`
- `closure_word_mur_checks`: `34,640`
- `causal_horizon_tier_checks`: `2,224`
- `transport_interface_calls`: `1,118` (`W4` braid-phase transport interface)
- `newtonian_delta_energy_checks`: `11`
- `zero_shear_prefix_checks`: `8`
- `local_prime_builder_promotions`: `8`

---

## 1. Part A.1 — Zero-Shear Pure-Existence Prefix Builder & `Batch11 T4` / `Batch12 T3` Checks

### 1.1 `Flog` (`3!..7!`) and `Plog` (`5#..11#`) Zero-Shear Prefix Ladder

Using `#016` `b_pulse_z` + `#013` `WaveShearQuotientWitness` (`0` flat `lpf`/`spf` tables, `0` `gcd`), `zeroShearPrefix(W)` and `zeroShearNonUnitCandidates(W)` construct `p_{n+1}` unconditionally across all `8` ladder stages, verifying `W_prim | A`, `U_A = {j W_prim + u}`, `p_{n+1} > N`, `p_{n+1} in zeroShearPrefix(W)`, and `chi4` Wave-1 lock vs. flip:

| Ladder | `N` / `p_max` | `A_factorial` | `W_primorial` | `phi(W_prim)` | `phi(A)` | Constructive `p_{n+1}` | `chi4` Wave-1 Behavior |
|---|---:|---:|---:|---:|---:|---:|---|
| `Flog_3!` | `3` | `6` | `6` | `2` | `2` | `5` | `0 / 2` preserved (`4 ∤ 6`) |
| `Flog_4!` | `4` | `24` | `6` | `2` | `8` | `5` | `8 / 8` locked (`chi4_lock_exact: true`) |
| `Flog_5!` | `5` | `120` | `30` | `8` | `32` | `7` | `32 / 32` locked |
| `Flog_6!` | `6` | `720` | `30` | `8` | `192` | `7` | `192 / 192` locked |
| `Flog_7!` | `7` | `5,040` | `210` | `48` | `1,152` | `11` | `1,152 / 1,152` locked |
| `Plog_5#` | `5` | — | `30` | `8` | — | `7` | `8 / 8` flipped (`chi4_flip_exact: true`) |
| `Plog_7#` | `7` | — | `210` | `48` | — | `11` | `48 / 48` flipped |
| `Plog_11#` | `11` | — | `2,310` | `480` | — | `13` | `480 / 480` flipped |

### 1.2 `Batch11 T4` & `Batch12 T3` Aligned Full-Wave Cross-Checks

- **Single-arm `[W, W^2)` exhaustive (`W <= 840`) & `36`-wave representative (`W = 2310, 5040`) scans (`0` empty tiles inside `[W, W^2)`):**
  - `W = 6` (`5` tiles): min `1` at `lo = 24`; first empty aligned tile `90` (`90/W^2 = 5/2`, `2` distinct LPFs, `2` distinct GPFs).
  - `W = 24` (`23` tiles): min `2` at `lo = 528`; first empty aligned tile `5,352` (`5352/W^2 = 223/24`, `7` LPFs, `8` GPFs).
  - `W = 30` (`29` tiles): min `2` at `lo = 510`; first empty aligned tile `10,800` (`10800/W^2 = 12`, `7` LPFs, `8` GPFs).
  - `W = 120` (`119` tiles): min `8` at `lo = 14,160`.
  - `W = 210` (`209` tiles): min `15` at `lo = 43,050`.
  - `W = 720` (`719` tiles): min `43` at `lo = 413,280`.
  - `W = 840` (`839` tiles): min `45` at `lo = 561,120`.
  - `W = 2,310` (`36` representative tiles in `[2310, 5336100)`): `0` empty tiles, sample min `136 >= 127` (`Batch12 T3` full `[W, W^2)` min).
  - `W = 5,040` (`36` representative tiles in `[5040, 25401600)`): `0` empty tiles, sample min `275 >= 265` (`Batch12 T3` full `[W, W^2)` min).
- **Bilateral `middle` `both`-aligned first empty `E` (`Batch11 T4`):** Verified `W = 24 -> 528`, `W = 30 -> 810`, `W = 120 -> 15,480`.

---

## 2. Part A.2 — 3-Tier Causal Wave-Horizon Audit & `N! -> (N+1)!` Promotion Spectrum

Matching Part I's Lean theorems (`wave_causal_raw_mul_horizon`, `wave_causal_conditionalBitmap_horizon`, `wave_causal_exactFlicker_lpf_horizon`, `wave0_causal_lpf_closure_below_sq`), every audited ladder records `0` violations:

| Ladder | `W` | `p_next` | Tier 1 (`×m >= 2t`) | Tier 2 (`U_W × p_next >= p_next*t`) | Tier 3 (`LPF >= t^2 W`) | Wave-0 Closure `< W^2` (Composites Checked / Viol.) |
|---|---:|---:|---:|---:|---:|---|
| `Flog_3!` | `6` | `5` | `24` | `8` | `2` | `exhaustive_W2`: `23 / 0` |
| `Flog_4!` | `24` | `5` | `96` | `32` | `2` | `exhaustive_W2`: `469 / 0` |
| `Flog_5!` | `120` | `7` | `288` | `96` | `2` | `exhaustive_W2`: `12,712 / 0` |
| `Flog_6!` | `720` | `7` | `288` | `96` | `2` | `sampled_3_slices_in_W2`: `817 / 0` |
| `Flog_7!` | `5,040` | `11` | `288` | `96` | `2` | `sampled_3_slices_in_W2`: `835 / 0` |
| `Plog_5#` | `30` | `7` | `96` | `32` | `2` | `exhaustive_W2`: `744 / 0` |
| `Plog_7#` | `210` | `11` | `288` | `96` | `2` | `exhaustive_W2`: `39,509 / 0` |
| `Plog_11#` | `2,310` | `13` | `288` | `96` | `2` | `sampled_3_slices_in_W2`: `821 / 0` |

### `N! -> (N+1)!` Promotion Wake-Up Spectrum

| `N` | `A = N!` | `A^2` Causal Horizon | `Q_1 = isqrt(2A-1)` | `L_p(N)` Lock (`%` of `(p, r)` channels) | Promotion `N! -> (N+1)!` | Newly Absorbed Prime / Depth `Delta L_p` |
|---:|---:|---:|---:|---:|---|---|
| `3` | `6` | `36` | `3` | `{2:1, 3:1}` (`70.0%`) | `3! -> 4!` (`4` waves, `16×` horizon) | `[]`, `Delta={2:+2, 3:0}` |
| `4` | `24` | `576` | `6` | `{2:3, 3:1}` (`80.435%`) | `4! -> 5!` (`5` waves, `25×` horizon) | `[5]`, `Delta={2:0, 3:0, 5:+1}` |
| `5` | `120` | `14,400` | `15` | `{2:3, 3:1, 5:1}` (`78.711%`) | `5! -> 6!` (`6` waves, `36×` horizon) | `[]`, `Delta={2:+1, 3:+1, 5:0}` |
| `6` | `720` | `518,400` | `37` | `{2:4, 3:2, 5:1}` (`87.668%`) | `6! -> 7!` (`7` waves, `49×` horizon) | `[7]`, `Delta={2:0, 3:0, 5:0, 7:+1}` |
| `7` | `5,040` | `25,401,600` | `100` | `{2:4, 3:2, 5:1, 7:1}` (`87.106%`) | — | — |

---

## 3. Part A.3 — Pre-Primality Shadow Closure-Words (`5UP v2.3`, Single-Arm & Bilateral `E00..E10` MUR)

### 3.1 Canonical `5UP v2.3` `W = 210` Gap Corridors
- `(1327, g=34)`: `V_7 = 6`, `D_11 = 1`, `D_13 = 1`, `shallow_h2 = 2`, `late_closures = 4`, `final = 0`, `last_owner = 31`, `chi4(V_7) = 0`.
- `(1033, g=34)` vs. `(1039, g=34)`: both `V_7 = 6`, distinguishing `D_11 = 0` (`shallow_h2 = 0`) vs. `D_11 = 1` (`shallow_h2 = 1`).
- `(31397, g=72)`: `V_7 = 15`, `D_11 = 1`, `D_13 = 2`, `shallow_h2 = 3`, `late_closures = 12`, `final = 0`, `last_owner = 163`, `chi4(V_7) = -1`.

### 3.2 Aligned Single-Arm Pre-Primality Closure-Words (`U_W`, `q^k`, Multi-Hit vs. Single-Hit)

| Label | Window `[lo, hi)` | `U_W` | Absorbed (`Locked` / `Carry`) | Multi-Hit `q <= W/2` (`Closures`) | Single-Hit `W/2 < q <= W` (`Closures`) | `q^k (k>=2)` Slots (`U_W` Share) | Unresolved `> W` | Unique Closure Words |
|---|---|---:|---|---:|---:|---:|---:|---:|
| `Flog_4!_t1` | `[24, 48)` | `8` | `16` (`9` / `10`) | `3` (`2`) | `4` (`0`) | `1` (`0.125`) | `6` | `3` |
| `Flog_5!_t1` | `[120, 240)` | `32` | `88` (`45` / `64`) | `14` (`10`) | `13` (`0`) | `2` (`0.0625`) | `22` | `11` |
| `Flog_6!_t1` | `[720, 1440)` | `192` | `528` (`405` / `240`) | `69` (`92`) | `56` (`0`) | `10` (`0.052083`) | `100` | `93` |
| `Flog_7!_t1` | `[5040, 10080)` | `1,152` | `3,888` (`2835` / `2160`) | `364` (`590`) | `307` (`0`) | `35` (`0.030382`) | `562` | `588` |
| `Flog_7!_t500` | `[2520000, 2525040)` | `1,152` | `3,888` (`2835` / `2160`) | `364` (`793`) | `307` (`0`) | `34` (`0.029514`) | `359` | `426` |
| `Plog_5#_t1` | `[30, 60)` | `8` | `22` (`11` / `16`) | `3` (`1`) | `4` (`0`) | `1` (`0.125`) | `7` | `2` |
| `Plog_7#_t1` | `[210, 420)` | `48` | `162` (`119` / `89`) | `23` (`13`) | `19` (`0`) | `2` (`0.041667`) | `35` | `14` |
| `Plog_11#_t1` | `[2310, 4620)` | `480` | `1,830` (`1647` / `610`) | `186` (`200`) | `152` (`0`) | `8` (`0.016667`) | `280` | `200` |

*Structural finding (`R11-POS-GB2`):* Because any single-arm coordinate `< W^2/4` has `LPF(x) <= W/2`, single-hit primes `W/2 < q <= W` produce `0` single-arm first-owner closures inside `[W, W^2/4)`, whereas on bilateral MUR `180°` upper arms exceeding `W^2/4` (`14,400+` at `W=120` and `518,400+` at `W=720`), single-hit external Wave-0 closures activate immediately (`188`, `93`, `82` across the 3 Mod-12 groups).

### 3.3 Bilateral MUR `180°` Closure-Words Across the `E00..E10` 3-Pair Mod-12 Split (`24` Targets: `720+`, `14,400+`, `60,060+`, `518,400+`)

| Mod-12 3-Pair Group | Targets | `owner3 > 3` Hits | `U_W` Bilateral Survivors | Multi-Hit Closures | Single-Hit Closures | `q^k (k>=2)` Any Arm | `q^k` on `R1` Rail | `q^k` on `R5/R11` Rail |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `3fac_anchor_E00_E06` | `8` | **`0`** | `3,907` | `2,861` | `188` | `319` | `195` | `129` |
| `extremis_E04_E10` | `8` | `4,995` | `1,947` | `1,423` | `93` | `139` | **`0`** | `139` |
| `square_group_E02_E08` | `8` | `5,801` | `1,741` | `1,321` | `82` | `204` | `203` | `1` |

Exact `#067` / `#069` 6-cardinality conservation (`|P_low| = W(E) + |A_miss|` and `W(E) = |P_low| + |P_up| - |W_win| + |CC|`) passed on all `12/12` full targets (`720..730` and `14400..14410`, e.g. `14400`: `W_win=1919, P_low=916, P_up=767, A_miss=572, CC=580, W_E=344`).

---

## 4. Part A.4 — Exact Discrete Newtonian `Δ^k` & Energy Invariants (`2 -> floor(sqrt(E))`, `0` Mertens / Band-2 Splits)

| Frame | `E` | `sqrt(E)` | `q`-Steps | `V_0` | `W(E)` | `E_diff1` (`∑(Δ^1)^2`) | `E_diff2` | `CS_dep` (`Fraction` / float) | `Δ^2 [min, max]` (`neg / pos`) | `Δ^3_0` / `Δ^4_0` |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|
| `full_720` | `720` | `26` | `9` | `179` | `39` | `5,072` | `5,147` | `2853/1225` (`2.32898`) | `[-60, 36]` (`2 / 6`) | `96` / `-134` |
| `full_722` | `722` | `26` | `9` | `179` | `14` | `14,877` | `23,421` | `14877/3025` (`4.918017`) | `[-119, 95]` (`2 / 5`) | `214` / `-295` |
| `full_724` | `724` | `26` | `9` | `180` | `15` | `14,849` | `23,575` | `14849/3025` (`4.90876`) | `[-119, 96]` (`1 / 5`) | `215` / `-299` |
| `full_14400` | `14,400` | `120` | `30` | `3,599` | `344` | `2,095,345` | `2,062,936` | `119734/20181` (`5.933006`) | `[-1200, 720]` (`2 / 21`) | `1920` / `-2707` |
| `full_14402` | `14,402` | `120` | `30` | `3,599` | `129` | `6,045,422` | `9,527,466` | `9068133/602045` (`15.062218`) | `[-2399, 1919]` (`4 / 20`) | `4318` / `-5964` |
| `full_14404` | `14,404` | `120` | `30` | `3,600` | `137` | `6,042,583` | `9,532,935` | `181277490/11992369` (`15.11607`) | `[-2399, 1920]` (`7 / 17`) | `4319` / `-5966` |
| `local_60060` | `60,060` | `245` | `53` | `360` | `47` | `18,603` | `20,300` | `985959/97969` (`10.06399`) | `[-120, 72]` (`14 / 22`) | `192` / `-244` |
| `local_60062` | `60,062` | `245` | `53` | `360` | `11` | `60,607` | `95,340` | `3212171/121801` (`26.372288`) | `[-240, 192]` (`9 / 13`) | `432` / `-598` |
| `local_60064` | `60,064` | `245` | `53` | `360` | `13` | `60,481` | `95,422` | `3205493/120409` (`26.621706`) | `[-240, 192]` (`8 / 15`) | `432` / `-596` |

- **Reset-Block Bilateral Additive Energy:**
  - `H = 720, Δ = 120` (`E in [722, 840]`, `60` targets): `min W = 14`, `max W = 51`, `∑ W = 1,385` (`mean = 23.0833`), `∑ W^2 = 36,701`, `L2 Δ^1 energy = 12,323`, `CS ratio = 1.147968`, `max |Δ^1| = 35`.
  - `H = 5040, Δ = 720` (`E in [5042, 5760]`, `360` targets): `min W = 40`, `max W = 178`, `∑ W = 27,995` (`mean = 77.7639`), `∑ W^2 = 2,520,831`, `L2 Δ^1 energy = 958,801`, `CS ratio = 1.157938`, `max |Δ^1| = 131`.
- **Guardrail `R11-GUARD-GB1`:** Newton–Gregory binomial reconstruction holds identically (`0` errors), while `Delta^2 V_j` changes sign in `9/9` unsplit `2 -> sqrt(E)` frames due to `q | E` (`nu_q = 1` vs `2`) and local prime-gap transitions.

---

## 5. Part B — Local Shadow Weave (`W4` Braid Transport) → Zero-Oracle Local Prime Builder

### 5.1 Scale-Sharpening Across `3! -> 7!`, `5# -> 11#` & High-Wave `[W, W^2)` Slices

Bootstrapped purely with `0` external prime oracle (`675` internal Wave-0 primes `< 5,040`), every slice achieves **`precision = 1.0`, `recall = 1.0`, `after_full_weave_composite_leakage = 0`**, and `max_squier_residual = 0.0` (`W4` `B4_SQUIER`):

| Ladder | `t_wave` | Interval | `U_W` Slots | Leak Before (`U_W` / `h=2`) | `q^k` Share (`U_W` / `h=2`) | Certified Primes (Post-Leak) | Short-Circuit / Full Pulses per Prime | Density / `(1/ln N)` | `W4 B4_SQUIER` Cum. `||λ|-1|` (`Max Terms`) |
|---|---:|---|---:|---|---|---|---|---|---|
| `Flog_3!` | `1` | `[6, 12)` | `2` | `0.000` / `0.000` | `0.000` / `0` | `2` (`0`) | `1.0` / `1.0` | `0.333333 / 0.45512` (`0.7324`) | `4.44e-16` (`10`) |
| `Flog_3!` | `5` | `[30, 36)` | `2` | `0.500` / `0.000` | `0.000` / `0` | `1` (`0`) | `2.0` / `2.0` | `0.166667 / 0.286` (`0.5828`) | `1.33e-08` (`10`) |
| `Flog_4!` | `1` | `[24, 48)` | `8` | `0.250` / `0.000` | `0.125` / `0` | `6` (`0`) | `1.3333` / `1.3333` | `0.25 / 0.279055` (`0.8959`) | `4.44e-16` (`10`) |
| `Flog_4!` | `22` | `[528, 552)` | `8` | `0.750` / `0.600` | `0.250` / `1` | `2` (`0`) | `17.5` / `28.0` | `0.083333 / 0.158943` (`0.5243`) | `1.11e-16` (`10`) |
| `Flog_5!` | `1` | `[120, 240)` | `32` | `0.3125` / `0.083333` | `0.0625` / `1` | `22` (`0`) | `3.8182` / `4.3636` | `0.183333 / 0.192569` (`0.9520`) | `1.22e-15` (`11`) |
| `Flog_5!` | `118` | `[14160, 14280)` | `32` | `0.750` / `0.666667` | `0.03125` / `0` | `8` (`0`) | `46.25` / `108.0` | `0.066667 / 0.104576` (`0.6375`) | `1.55e-15` (`11`) |
| `Flog_6!` | `1` | `[720, 1440)` | `192` | `0.479167` / `0.333333` | `0.052083` / `3` | `100` (`0`) | `12.05` / `17.28` | `0.138889 / 0.14317` (`0.9701`) | `3.00e-15` (`11`) |
| `Flog_6!` | `718` | `[516960, 517680)` | `192` | `0.661458` / `0.563758` | `0.057292` / `5` | `65` (`0`) | `158.0308` / `369.2308` | `0.090278 / 0.076009` (`1.1877`) | `2.66e-15` (`11`) |
| `Flog_7!` | `1` | `[5040, 10080)` | `1,152` | `0.512153` / `0.418219` | `0.030382` / `15` | `562` (`0`) | `27.8737` / `43.0463` | `0.111508 / 0.111974` (`0.9958`) | `3.77e-15` (`11`) |
| `Flog_7!` | `1260` | `[6350400, 6355440)` | `1,152` | `0.728299` / `0.676653` | `0.028646` / `14` | `313` (`0`) | `485.2684` / `1339.7061` | `0.062103 / 0.063839` (`0.9728`) | `1.33e-15` (`12`) |
| `Flog_7!` | `5038` | `[25391520, 25396560)` | `1,152` | `0.740451` / `0.690476` | `0.03125` / `18` | `299` (`0`) | `849.3411` / `2585.2575` | `0.059325 / 0.058651` (`1.0115`) | `1.78e-15` (`11`) |
| `Plog_5#` | `1` | `[30, 60)` | `8` | `0.125` / `0.000` | `0.125` / `0` | `7` (`0`) | `1.1429` / `1.1429` | `0.233333 / 0.262697` (`0.8882`) | `2.22e-16` (`10`) |
| `Plog_5#` | `28` | `[840, 870)` | `8` | `0.500` / `0.333333` | `0.250` / `1` | `4` (`0`) | `11.0` / `14.0` | `0.133333 / 0.148124` (`0.9001`) | `6.66e-16` (`11`) |
| `Plog_7#` | `1` | `[210, 420)` | `48` | `0.270833` / `0.102564` | `0.041667` / `2` | `35` (`0`) | `4.7714` / `5.4857` | `0.166667 / 0.173835` (`0.9588`) | `1.22e-15` (`11`) |
| `Plog_7#` | `208` | `[43680, 43890)` | `48` | `0.666667` / `0.600` | `0.020833` / `0` | `16` (`0`) | `65.4375` / `126.0` | `0.07619 / 0.093571` (`0.8143`) | `2.22e-15` (`11`) |
| `Plog_11#` | `1` | `[2310, 4620)` | `480` | `0.416667` / `0.330144` | `0.016667` / `4` | `280` (`0`) | `17.6071` / `24.0` | `0.121212 / 0.122692` (`0.9879`) | `2.33e-15` (`11`) |
| `Plog_11#` | `577` | `[1332870, 1335180)` | `480` | `0.685417` / `0.637019` | `0.016667` / `4` | `151` (`0`) | `256.2781` / `591.2583` | `0.065368 / 0.070903` (`0.9219`) | `3.66e-15` (`11`) |
| `Plog_11#` | `2308` | `[5331480, 5333790)` | `480` | `0.677083` / `0.630072` | `0.020833` / `5` | `155` (`0`) | `431.7161` / `1046.7097` | `0.0671 / 0.06456` (`1.0393`) | `1.55e-15` (`11`) |

### 5.2 Multi-Mode `W4` Braid Transport & Exact Feedback-Loop Closure

- **Multi-mode Wave-1 cross-check (`B3_SQUIER`, `B4_SQUIER`, `LKB4`, `LKB5` across all `8` ladders):** `100%` identical survivor counts across all `4` modes, `max_squier_residual = 0.0`, `B3`/`B4` cumulative `||λ| - 1| <= 1.67e-15`, `LKB4` max Laurent terms `<= 98`, `LKB5` max Laurent terms `<= 162`.
- **Exhaustive `[2, W^2)` zero-oracle feedback-loop closure:**
  - `N = 3` (`W = 6`, `W^2 = 36`): `11` primes built (`exact_match_to_W2: true`).
  - `N = 4` (`W = 24`, `W^2 = 576`): `105` primes built (`exact_match_to_W2: true`).
  - `N = 5` (`W = 120`, `W^2 = 14,400`): `1,686` primes built (`exact_match_to_W2: true`).
- **Neutral Epistemic Framing:** These results establish exact finite-horizon and inductive zero-oracle prime construction matching Part I's `exactFlicker_closed_to_infinity`, and do not claim an unconditional proof of Binary Goldbach.

---

## 6. New Guardrails & Positive Findings Logged (`R11-GUARD-GB1`, `R11-POS-GB1`, `R11-POS-GB2`)

- **`R11-POS-GB1`:** Zero-Shear Wave-0 Prefix + 3-Tier Causal Wave-Horizon + `W4` Local Shadow Weave (`B3`/`B4` Squier + `LKB4`/`LKB5`) closes the zero-oracle feedback loop across `Flog 3!..7!` and `Plog 5#..11#` (`precision=1.0`, `recall=1.0`, `0` post-weave composite leakage, `0.0` Squier residual).
- **`R11-POS-GB2`:** Pre-primality closure-word separation isolates incorporated `p`-adic lock (`70.0%..87.668%`), higher-exponent `q^k` density (`12.5%` at `4!` down to `1.67%..3.13%` at `11#`/`7!`), multi-hit (`<= W/2`) vs. single-hit (`W/2 < q <= W`) wave separation, and 3-pair Mod-12 structural locks (`E00/E06` `0` `owner3 > 3`, `E04/E10` `0` `R1` squares).
- **`R11-GUARD-GB1`:** Direct discrete Newtonian `Δ^2 V_j` on unsplit `2 -> floor(sqrt(E))` `E`-relative local frames (`0` Mertens patches, `0` Band-2 seam splits) exhibits sign reversals across `9/9` tested frames due to local prime-gap and `nu_q(E)` jumps, bounding naive unsplit `Δ^2` deceleration arguments.
