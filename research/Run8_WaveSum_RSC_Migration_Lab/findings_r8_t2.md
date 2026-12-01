# `R8-T2` Findings — Semiprime Hyperbola Corner-Hops (`#7`, `#8`), Twin/Polignac Cofactor Bridge & `parsevalE2Q` Compression

> **Receipt:** [`receipt_r8_t2.json`](receipt_r8_t2.json) | **Script:** [`probe_r8_t2_hyperbola_twins_e2.py`](probe_r8_t2_hyperbola_twins_e2.py) | **Manifest:** [`MANIFEST_R8_T2.md`](MANIFEST_R8_T2.md)  
> **Execution & Audit:** `0.568 s` runtime (`< 20 s` budget), **`all_checks_ok: true`**, **`audit_passed: true`**, **`total_forbidden_hits: 0`** across all 4 owned files (`MANIFEST_R8_T2.md`, `probe_r8_t2_hyperbola_twins_e2.py`, `receipt_r8_t2.json`, `findings_r8_t2.md`).  
> **Native Operator Receipts (`> 0`):** `b_pulse_calls: 1,760,374`, `tdm_endpoint_pulse_calls: 69,478`, `wave_shear_coord_checks: 20`, `endpoint_sum_from_to_calls: 24`, `parseval_e2q_checks: 193`, `identity_7_8_10_12_checks: 3,896`, `exact_species_14_classifications: 2,695`.

---

## 1. Identity `#7` Banded Multiplicity (`k = 2, 3, 4`) & Twin / Polignac Cofactor Bridge

### 1.1 `[S/2, S]` High-Band Owners (`k = 2`) on Semiprimes & `T_{z4}`
For every open Legendre shell `(S^2, (S+1)^2) = [S^2 + 1, S^2 + 2S]`:
- **Semiprime (`Omega = 2`) Double-Hits (`S >= 2`):** Across all `11` tested scales `S in {2, 3, 4, 5, 10, 50, 100, 316, 1000, 3162, 5000}`, `0` triple-or-higher hits occurred and `100%` of double-hits (`1 + 1 + 1 + 1 + 4 + 2 = 10` double-hits total) produced exact **Twin Prime cofactors `(p_a, p_a + 2)`** (`0` exceptions).
- **General `T_{z4}` Double-Hits (`S >= 4`, `z_4 = isqrt(S) >= 2`):** `0` triple-or-higher hits occurred and `100%` of double-hits (`1 + 1 + 1 + 1 + 5 + 2 = 11` double-hits total) produced **consecutive odd `z_4`-rough pairs `(c_a, c_a + 2)`** (`0` exceptions), with every cofactor satisfying `Omega(c) <= 2` (`(z_4 + 1)^3 > 2S + 4` for `S >= 4`):
  - **`S = 5` Sharpness Lock (`(9, 11)`):** `p_x = 3` hits `(27, 33) in T_{z4}(5)` with cofactors `(9, 11)` where `9 = 3^2` is **`SQ_A`** (`Omega = 2`) and `11` is **`P_A`** (`Omega = 1`).
  - **`S = 3162`:** `5` double-hits split as `4` Twin-Prime `(P_A, P_A)` + `1` Prime+Semiprime (`Omega = 1, 2`).
  - **`S = 100, 316, 1000, 5000`:** `1, 1, 1, 2` double-hits, all Twin-Prime `(P_A, P_A)`.
- **Single-Hit (`<= 1`) Dominance on `[S/2, S]` (`T_{z4}`):**

| `S` | `|Q_band \cap [S/2, S]|` | `0`-hit | `1`-hit | `2`-hit | `<= 1` Fraction (All) | `1`-hit Fraction (Active) | Double-Hit Cofactor Split |
|---:|---:|---:|---:|---:|---:|---:|---|
| `50` | `6` | `2` | `4` | `0` | `1.000000` | `1.000000` | `—` |
| `100` | `10` | `2` | `7` | `1` | `0.900000` | `0.875000` | `1` Twin Prime |
| `316` | `28` | `15` | `12` | `1` | `0.964286` | `0.923077` | `1` Twin Prime |
| `1000` | `73` | `52` | `20` | `1` | `0.986301` | `0.952381` | `1` Twin Prime |
| `3162` | `197` | `132` | `60` | `5` | `0.974619` | `0.923077` | `4` Twin Prime + `1` (`Omega = 1, 2`) |
| `5000` | `302` | `199` | `101` | `2` | `0.993377` | `0.980583` | `2` Twin Prime |

### 1.2 Polignac Bands `(S/k, S/(k-1)]` (`k = 2, 3, 4`)
Across all `S >= 4`, consecutive odd cofactors of any `p_x in Q_band \cap (S/k, S/(k-1)]` obey `c_{i+1} - c_i <= 2(k-1)` and multiplicity `<= k` with **`0` exceptions** on both `T_{z4}` and `Omega = 2` semiprimes:
- **`k = 3` (`(S/3, S/2]`):** At `S = 5000` (`106` primes), max multiplicity is `2` (`55` `0`-hit, `43` `1`-hit, `8` `2`-hit), and the `8` `T_{z4}` cofactor gaps are `5` of gap `2` and `3` of gap `4` (`<= 4`); semiprime cofactors give `2` of gap `2` and `3` of gap `4`.
- **`k = 4` (`(S/4, S/3]`):** At `S = 5000` (`57` primes), max multiplicity is `2` (`19` `0`-hit, `28` `1`-hit, `10` `2`-hit), with `T_{z4}` gaps `{2: 5, 4: 5}` (`<= 6`); at `S = 3162` (`39` primes), `T_{z4}` gaps are `{2: 5, 4: 2, 6: 3}` and semiprime gaps are `{2: 3, 4: 1, 6: 2}` (`<= 6`). At `S = 50` (`k=4`, `1` prime), multiplicity reaches `3` with gaps `{2: 1, 4: 1}`.

---

## 2. Multi-Band `#125` `parsevalE2Q` Compression on `T_{z4}` (`R7-GUARD-L2`)

Comparing **Scheme 1** (unsplit `Q_band`), **Scheme 2** (baseline 2-band `Q_lo | Q_hi` at `mix_cap_h1`), **Scheme 3** (3-band separating `[S/2, S]`), **Scheme 4** (4-band separating `[S/3, S/2)` and `[S/2, S]`), and **Scheme 5** (5-band separating `[S/4, S/3)`, `[S/3, S/2)`, `[S/2, S]`):

| `S` | `e2_total` | `e2([S/3,S/2))` | `e2([S/2,S])` | Share `[S/2,S]` of `e2_tot` | `Ratio` S2 (`mix_cap_h1`) | `Ratio` S3 (`+[S/2,S]`) | `Ratio` S4 (`+[S/3,S/2)`) | `Ratio` S5 (`+[S/4,S/3)`) | `disp_CS` Drop S2→S4 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `50` | `5.3503` | `2.8565` | `1.1294` | `21.11%` | `0.804683` | `0.781669` | `0.784724` | `0.771546` | `+6.2521%` |
| `100` | `6.8029` | `1.0368` | `3.6161` | `53.15%` | `0.764572` | `0.764054` | `0.764045` | `0.763662` | `+0.2351%` |
| `316` | `22.6186` | `1.9872` | `8.3636` | `36.98%` | `0.863850` | `0.863519` | `0.859942` | `0.859942` | `+1.3427%` |
| `1000` | `64.1399` | `11.6809` | `18.8687` | `29.42%` | `0.876336` | `0.875173` | `0.875120` | `0.874446` | `+0.4150%` |
| `3162` | `252.9717` | `27.8645` | `53.2777` | `21.06%` | `0.922610` | `0.917679` | `0.915843` | `0.915471` | `+2.0712%` |
| `5000` | `396.3997` | `42.7639` | `71.6652` | `18.08%` | `0.930942` | `0.926184` | `0.925454` | `0.925134` | `+1.6847%` |

*(Note: at `S = 50`, `mix_cap_h1 = 18 > 50/3 = 16.67`, so S4 moves `q = 17` into `[S/3, S/2)`; for all `S >= 100`, `mix_cap_h1 < S/3` holds strictly, making S4 a strict refinement of S2.)*

### Structural Diagnosis for `R7-GUARD-L2` (`R8-GUARD-L2`)
1. Separating `[S/2, S]` and `[S/3, S/2)` removes cross-band Cauchy-Schwarz inflation against `Q_lo`, cutting `disp_CS` by `1.68%–2.07%` at `S = 3162..5000` (`0.930942 -> 0.925454` at `S = 5000`).
2. **Why band-splitting alone hits a wall (`R8-GUARD-L2`):** At `S = 5000`, `[S/2, S]` alone has `|Q_k2| = 302` primes with `e2 = 71.6652` (`34.05%` of `e2(Q_hi)`), giving Cauchy-Schwarz penalty `sqrt(302 * 71.6652) = 147.1152` (nearly matching its `L^1` dispersion `137.2873`). Because `98.06%` of active `[S/2, S]` primes hit `0` or `1` time (`h_q in {0, 1, 2}`), `e2([S/2, S])` is irreducible Bernoulli `0/1` hit variance (`~ S_1(Q_k2)`), yet the **actual signed linear residual** `|sum_{q in [S/2, S]} (h_q - |T_{z4}|/q)|` cancels down to only **`4.1237`** at `S = 5000` (`0.0245` at `S = 316`, `5.5877` at `S = 3162`). Closing `R7-GUARD-L2` unconditionally requires bypassing `L^2` Cauchy-Schwarz on `[S/2, S]` via direct signed/Type-I linear summation (`M1` + Identity `#7`) rather than finer `Q_j` band partitioning.

---

## 3. Identity `#8` Hyperbola Cross-Ordering (`S >= 4` Sharpness Lock) & Packing Residuals

- **Sharpness Lock (`S in {1, 2, 3, 4, 5, 10}`):**
  - **Odd Semiprimes (`p_a >= 3`):** `0` exceptions across ALL `S >= 1` (`734,114` all-pairs and `1,123` consecutive pairs across the entire grid).
  - **All Semiprimes (including `p = 2`):** At `S = 3` (`(9, 16) = {10, 14, 15}`), consecutive pairs have `0` exceptions, while all-pairs detects the exact `1` boundary counterexample **`(10 = 2*5, 15 = 3*5)`** (`p_a = 2 < p_c = 3` with `p_d = 5 = p_b`). For **all `S >= 4`**, `0` exceptions occur across all `1,050,837` ordered pairs and `1,631` consecutive pairs (`688,113` ordered / `836` consecutive pairs at `S = 5000`).
- **Packing & Corner-Hop Cancellation (`(p_d - p_b) p_c + (p_c - p_a) p_b = N_2 - N_1`):**

| `S` | Semiprimes `pi_2` | Shell Density `pi_2 / (2S)` | Odd Density `pi_2_odd / S` | Max Consec Run | Sliding Win `W` | Max Win Density | Mean Consec Gap | Mean Corner-Hop Arm / `2S` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `50` | `29` | `0.290000` | `0.440000` | `3` | `10` | `0.600000` | `3.5000` | `60.5414` |
| `100` | `50` | `0.250000` | `0.380000` | `3` | `14` | `0.500000` | `4.0204` | `171.9504` |
| `316` | `150` | `0.237342` | `0.376582` | `3` | `25` | `0.480000` | `4.1879` | `1,024.7568` |
| `1000` | `397` | `0.198500` | `0.318000` | `3` | `44` | `0.363636` | `5.0455` | `10,990.0426` |
| `3162` | `1,163` | `0.183903` | `0.302024` | `3` | `79` | `0.303797` | `5.4355` | `73,895.2167` |
| `5000` | `1,705` | `0.170500` | `0.283800` | `3` | `100` | `0.270000` | `5.8662` | `184,165.9638` |

Hyperbola lattice quantization forces every semiprime in `(S^2, (S+1)^2)` to have a unique smaller prime `p_a <= S` with step `p_a` (`2p_a` for odd semiprimes), capping global shell density well below `1/2` (`0.290 -> 0.1705`) and sliding-window max density strictly below `1/2` for all `S >= 316` (`0.480 -> 0.270`), while individual corner-hop arms reach `184,166x (2S)` at `S = 5000` before cancelling to mean gap `5.8662`.

---

## 4. Identities `#10` & `#12` on `T_{z4}` `P-3` Triprimes vs. `G2.63` `mixedTriprimeCap`

Across `S in {100, 316, 1000, 3162, 5000}` (`160` total `Omega = 3` elements in `T_{z4}`: `146` `P_B` distinct-prime triprimes, `14` `P_SQ` mixed `p^2 q` triprimes, `0` `C_A` prime cubes; at `S = 5`, `1` `C_A` cube `27 = 3^3`):
- **`G2.63` Compliance:** **`0`** `P_SQ` squared primes exceed `mixedTriprimeCap(S, 1)`, and **`0`** smallest prime factors `p_1` of any `T_{z4}` `Omega = 3` element exceed `mixedTriprimeCap(S, 1)`.
- **Identity `#10` Anchor-Power Ratio `(N - p_1^3)/(p_3^3 - p_1^3)`:**
  - Decreases as `S` grows (`0.193043` at `S=100`, `0.125597` at `S=316`, `0.102384` at `S=1000`, `0.059417` at `S=3162`, `0.062905` at `S=5000`; `min = 0.000323`, `max = 0.421722` at `S=5000`).
  - `P_SQ` separates cleanly into lower-anchor `p^2 q` (`p < q`, ratio `<= 0.024937` at `S=5000`) vs. upper-anchor `q p^2` (`q < p`, ratio `>= 0.218347` at `S=5000`).
- **Identity `#12` 3-Factor Multilinear Corner-Swap:** Verified identically on all `151` consecutive `T_{z4}` triprime pairs (`4 + 5 + 14 + 54 + 78`), with **`100%` (`151/151`)** exhibiting mixed-sign cancellation among `(T_1, T_2, T_3)` (max single-factor arm reaching `11,778.55 * (2S)` at `S = 5000`).
