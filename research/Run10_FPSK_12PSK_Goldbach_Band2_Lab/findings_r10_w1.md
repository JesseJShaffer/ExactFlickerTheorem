# Findings — Run 10 Worker 1 (`R10-W1`): Goldbach `J1` Pre-Winner Band-2 Placement Bound, Exact $\lfloor\sqrt{E/2}\rfloor$ Cutoff & `A+B` Full Odd Carrier

**Route:** Jesse's Protected Route `J1` (pure discrete `ℕ`, zero `J-ESC` mixing)  
**Artifact Dir:** `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`  
**Producer:** `probe_r10_w1_goldbach_j1_prewinner_band2.py` (pure stdlib Python, `NFF-LAW-2c+` compliant)  
**Receipt:** `receipt_r10_w1.json` (`all_checks_ok: true`, compact canonical `"results"` SHA-256 `09196a893f6aaf80fb9db8b8da8b7fb95aa96d018c9fd32d7f36bdd0042ca1c2`)

---

## 1. EFT Producer Architecture (`NFF-LAW-2c+` Compliance)

In accordance with Astra's Peer-Review Producer Rule (`NFF-LAW-2c+`):
1. **Zero square-start `bytearray` marking sieves & zero flat `lpf[...]`/`spf[...]` tables:** Every divisibility query uses the `#016`/`#020` integer-division pulse `b_pulse_z(q, x) = (x // q) - ((x - 1) // q)`.
2. **Wave-0 Freeze & `#013` Prefix-to-Tail Transport (`A = 7! = 5040`):**
   - Because $(7!)^2 = 25{,}401{,}600 > 19{,}399{,}390$, **100% of active external primes** ($\le \lfloor\sqrt{19{,}399{,}390}\rfloor = 4{,}404$) reside inside frozen Wave 0 $[1, 5040)$.
   - Incorporated primes $\{2, 3, 5, 7\}$ lock onto Wave-0 odd slots (`1,152` active $U_{5040}$ slots per wave, verified by `#013` prefix-to-tail conservation `C(0, H + t*D + r) == C(0, H) + t*|R| + C(H, H + r)` at `t = 12, 50`).
   - External prime ownership is transported onto per-wave dictionaries keyed by `(t_wave, r_slot) -> (d_owner, u_cof, 0)` with `23,246` `#013` `WaveShearQuotientWitness` assertions (`A * t_wave + r_slot == d * u_cof + rem`) and `144` `A.4` closed-form `C_{q,1}[a, b; r]` Flicker pulse assertions.
3. **Deterministic Runtime & Reproducibility:** Two consecutive fresh runs (`OPENBLAS_NUM_THREADS=1 python3 -B ...`) completed in **`58.69 s`** and **`60.29 s`** (`< 180 s`) with byte-identical `"results"` payloads (compact canonical `SHA-256 = 09196a893f6aaf80fb9db8b8da8b7fb95aa96d018c9fd32d7f36bdd0042ca1c2`).

---

## 2. Strict 3-Band Partition & Exact $\lfloor\sqrt{E/2}\rfloor$ Cutoff

Across all `24` targets (`2·13# = 60,060 + {0..10}`, `(6!)² = 518,400 + {0..10}`, `2·17# = 1,021,020 + {0..10}`, and the `7!`-aligned `504,000`-wide `2·19#` sub-window `[9,192,960, 9,696,960)` at `19,399,380 + {0..10}`), `#067` first-owner LPF hits are partitioned strictly into:
- **Band 1 (`q <= 29`):** Anchored periodic transport on $W_{10}$ / $7!$.
- **Band 2 (`29 < q <= floor(sqrt(M))`, $M = E/2$):** Greedily staged into geometric sub-bands $B_j$ obeying exact rational mass $\sum_{q \in B_j} 2/q \le 1/2$:
  - `60,060` ($\lfloor\sqrt{M}\rfloor = 173$): `B_0 [31..83]`, `B_1 [89..173]` (`2` stages).
  - `518,400` ($\lfloor\sqrt{M}\rfloor = 509$): `B_0 [31..83]`, `B_1 [89..331]`, `B_2 [337..509]` (`3` stages).
  - `1,021,020` ($\lfloor\sqrt{M}\rfloor = 714$): `B_0 [31..83]`, `B_1 [89..331]`, `B_2 [337..709]` (`3` stages).
  - `19,399,380` ($\lfloor\sqrt{M}\rfloor = 3114$): `B_0 [31..83]`, `B_1 [89..331]`, `B_2 [337..1783]`, `B_3 [1787..3109]` (`4` stages).
- **Upper Tail / Band 2b ($\lfloor\sqrt{M}\rfloor < q \le \lfloor\sqrt{E}\rfloor$):** Charged strictly separately.
  - At `E = 518,400`, `P_low(A+B)` reproduces Astra's exact Run10Review checkpoint: `head = 12,786`, `B_0 = 2,785`, `B_1 = 2,554`, `B_2 = 812`, **Band 2b `[521..719]` = `334`** (`812 + 334 = 1,146`), and `winners = 6,301`.
  - **Structural Upper-Tail Theorem (Verified `24/24`):** Because $a < M \implies \mathrm{LPF}(a) \le \lfloor\sqrt{M}\rfloor$, **zero** lower-arm hits occur in Band 2b (`lower_only == 0, intra_cc == 0` on all 24 targets), and every upper-arm Band-2b hit $E - a = q \cdot m$ has $m < 2q < q^2$ with $\mathrm{LPF}(m) \ge q$, forcing $m$ to be **100% prime** ($R_2$ semiprime).

---

## 3. Pre-Winner Band-2 Placement Bounds vs. Measured Losses & Crossing Rows (`R10-GUARD-GB1`)

For every stage $B_j$, the incoming physical set $S_j$ (`N_j = |S_j|`) is frozen **before** reading terminal prime labels, and two pre-winner upper bounds are evaluated side-by-side:
1. **`pred_naive_harmonic_plus_crossing`:** $\lceil N_j \lambda_j \rceil + \text{boundary\_slack}$, where $\lambda_j = \sum_{q \in B_j,\, q \nmid E} \nu_q / q$ ($\nu_q = 1$ on `P_low`, $\nu_q = 2$ on `W_win`).
2. **`pred_cofactor_scale_placement_bound`:** Replaces raw $1/q$ with the pre-winner Mertens rough-density cofactor-scale ratio $\max\!\bigl(1,\; \frac{1}{\ln(X_{\mathrm{lo}}/q)} \big/ \prod_{p \le z_j}(1 - 1/p)\bigr)$ (exact `Fraction` product for $P_{\mathrm{rough}}(z_j)$, zero terminal label inspection) plus $3.5\sigma$ envelope and window boundary crossing slack.

### Representative `E00` Results (`P_low_AB` and `W_win_AB`)

| Target ($E$) | Carrier | Stage $B_j$ | Incoming $N_j$ | Measured Loss (Rate) | Survival | Naive+Cross Bound | Scale-Corrected Bound (Slack) | Cross-Stage Seam Rows (`CC -> B_{>j}` + `B2b`) |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `60,060` | `P_low_AB` | `B_0 [31..83]` | `2,659` | `608` (`22.87%`) | `77.13%` | `672` | `762` (`+154`) | `0` |
| `60,060` | `P_low_AB` | `B_1 [89..173]` | `2,051` | **`373`** (`18.19%`) | `81.81%` | `297` (**EXCEEDED**) | `494` (`+121`) | `0` |
| `60,060` | `W_win_AB` | `B_0 [31..83]` | `3,885` | `1,627` (`41.88%`) | `58.12%` | `1,952` | `2,530` (`+903`) | `243` (`211 + 32`) |
| `60,060` | `W_win_AB` | `B_1 [89..173]` | `2,258` | `580` (`25.69%`) | `74.31%` | `649` | `810` (`+230`) | `4` (`0 + 4`) |
| `518,400` | `P_low_AB` | `B_0 [31..83]` | `12,786` | `2,785` (`21.78%`) | `78.22%` | `3,182` | `3,353` (`+568`) | `0` |
| `518,400` | `P_low_AB` | `B_1 [89..331]` | `10,001` | **`2,554`** (`25.54%`) | `74.46%` | `2,519` (**EXCEEDED**) | `2,943` (`+389`) | `0` |
| `518,400` | `P_low_AB` | `B_2 [337..509]` | `7,447` | **`812`** (`10.90%`) | `89.10%` | `566` (**EXCEEDED**) | `995` (`+183`) | `0` |
| `518,400` | `W_win_AB` | `B_0 [31..83]` | `22,941` | `8,980` (`39.14%`) | `60.86%` | `11,398` | `15,118` (`+6,138`) | `2,625` (`2,489 + 136`) |
| `518,400` | `W_win_AB` | `B_1 [89..331]` | `13,961` | `6,221` (`44.56%`) | `55.44%` | `6,997` | `8,917` (`+2,696`) | `524` (`416 + 108`) |
| `518,400` | `W_win_AB` | `B_2 [337..509]` | `7,740` | `1,105` (`14.28%`) | `85.72%` | `1,174` | `1,386` (`+281`) | `6` (`0 + 6`) |
| `1,021,020` | `P_low_AB` | `B_0 [31..83]` | `36,824` | `8,165` (`22.17%`) | `77.83%` | `9,140` | `9,430` (`+1,265`) | `0` |
| `1,021,020` | `P_low_AB` | `B_1 [89..331]` | `28,659` | `6,848` (`23.89%`) | `76.11%` | `7,136` | `7,597` (`+749`) | `0` |
| `1,021,020` | `P_low_AB` | `B_2 [337..709]` | `21,811` | **`3,760`** (`17.24%`) | `82.76%` | `2,701` (**EXCEEDED**) | `4,217` (`+457`) | `0` |
| `1,021,020` | `W_win_AB` | `B_2 [337..709]` | `24,175` | **`6,124`** (`25.33%`) | `74.67%` | `5,973` (**EXCEEDED**) | `7,239` (`+1,115`) | `76` (`0 + 76`) |
| `19,399,380` | `P_low_AB` | `B_0 [31..83]` | `28,896` | `6,589` (`22.80%`) | `77.20%` | `7,175` | `7,432` (`+843`) | `0` |
| `19,399,380` | `P_low_AB` | `B_1 [89..331]` | `22,307` | `4,791` (`21.48%`) | `78.52%` | `5,564` | `5,789` (`+998`) | `0` |
| `19,399,380` | `P_low_AB` | `B_2 [337..1783]` | `17,516` | **`4,735`** (`27.03%`) | `72.97%` | `4,580` (**EXCEEDED**) | `5,238` (`+503`) | `0` |
| `19,399,380` | `P_low_AB` | `B_3 [1787..3109]` | `12,781` | **`1,515`** (`11.85%`) | `88.15%` | `1,064` (**EXCEEDED**) | `1,734` (`+219`) | `0` |
| `19,399,380` | `W_win_AB` | `B_0 [31..83]` | `73,274` | `29,158` (`39.79%`) | `60.21%` | `36,346` | `36,820` (`+7,662`) | `12,764` (`12,748 + 16`) |
| `19,399,380` | `W_win_AB` | `B_2 [337..1783]` | `27,259` | `12,827` (`47.06%`) | `52.94%` | `14,021` | `15,757` (`+2,930`) | `1,337` (`1,319 + 18`) |
| `19,399,380` | `W_win_AB` | `B_3 [1787..3109]` | `14,432` | **`3,166`** (`21.94%`) | `78.06%` | `2,358` (**EXCEEDED**) | `3,743` (`+577`) | `1` (`0 + 1`) |

### Guardrail `R10-GUARD-GB1` Summary
- **Naive Harmonic Exceedances (`110` events across `24` targets × `4` carriers):** Unconditioned $N_j \sum_{q \in B_j} \nu_q / q$ fails systematically in late Band-2 stages (up to **`1.7308×`** on `2·19#` `P_low` `B_3`, **`1.6146×`** on `(6!)²`, **`1.4903×`** on `2·17#`, **`1.4333×`** on `2·13#`). On `2·19#` `P_low_AB` `B_2 [337..1783]`, measured loss reaches `27.03% > 25.00%`.
- **Root Mechanism:** Conditioning on $z_j$-roughness at scale $E$ ($P_{\mathrm{rough}}(z_j) \approx e^{-\gamma}/\ln z_j$) while $X_{\mathrm{arm}}/q < z_j^2$ forces cofactors $m = (E - a)/q$ to be **100% prime** at scale $E/q$, amplifying the per-prime strike probability by $\frac{1}{\ln(X_{\mathrm{arm}}/q)} \big/ P_{\mathrm{rough}}(z_j) \approx 1.4\times\text{--}1.7\times$.
- **Pre-Winner Cofactor-Scale Bound (`0/288` exceedances, `4` tight-ceiling alerts):** Incorporating the pre-winner $P_{\mathrm{rough}}(z_j)$ cofactor-scale ratio bounds **100% of all `288` Band-2 stage evaluations** without inspecting terminal prime labels (`min` `P_low_AB` stage survival `71.84%` at `2·19#`, `min` `W_win_AB` stage survival `52.40%` at `2·19#`).
- **Crossing Rows Across Stage Seams:** On `W_win_AB`, cross-stage `CC` rows (one arm in $B_j$, the other in $B_{>j}$ or Band 2b) account for `243/1627` (`14.9%`) at `60,060` `B_0`, `2,625/8,980` (`29.2%`) at `518,400` `B_0`, `8,911/27,543` (`32.4%`) at `1,021,020` `B_0`, and **`12,764/29,158` (`43.8%`)** at `19,399,380` `B_0`.

---

## 4. Full Odd Carrier `W_win`, `M6` `A+B`, & `M7` `phiShEval` Combined Shadow Band (`E00..E10`)

- **`M6` `A+B` Retention (`100%` verified across `24/24` targets):**
  - On Threevens `E00, E06` ($3 \mid E$), `CayleyCone.norm % 12 = 1` passes **100%** of `W_win` (`5,759 -> 5,759`, `69,119 -> 69,119`, `92,159 -> 92,159`, `86,198 -> 86,198`).
  - On non-Threevens `E02, E04, E08, E10` ($3 \nmid E$), `CayleyCone.norm % 12 = 1` prunes `~66.7%` of `W_win` (all $3 \mid a$ or $3 \mid (E-a)$ rows) and `~70–75%` of `CC` double composites (`9,213 -> 2,310` at `60,062`, `88,993 -> 24,081` at `518,402`, `171,932 -> 45,656` at `1,021,022`, `191,695 -> 55,131` at `19,399,382`), while retaining **100%** of $R_1$ prime pairs with $p, q > 3$.
  - **`R8.2-GUARD-SC1` confirmed:** `4,195..81,225` composites still pass `norm % 12 = 1` alone before Square-Cutoff affine `secantJ` + `secantLegMinus`/`secantLegPlus` decoding (`43,498` `b_pulse_z` Ptolemy pole-lock checks, `0` exceptions).
- **`M7` `phiShEval` & `offDiagonalCensus` (`48/48` `phiShEval` & `#067`/`#069` assertions, `18/18` census assertions):**
  - `phiShEval(0,0)` recovers exact $W(E)$, `phiShEval(0,0, chiral=True)` recovers exact $W^+(E) - W^-(E)$, `phiShEval(0,1)` recovers $|P_{\mathrm{low}}|$, `phiShEval(1,0)` recovers $|P_{\mathrm{up}}|$, `phiShEval(1,1)` recovers $|W_{\mathrm{win}}|$, and `phiShEval(1,1) - phiShEval(0,1) - phiShEval(1,0) + phiShEval(0,0)` recovers exact $|CC|$ both **before and after `A+B`** across all 6 rails `E00..E10`.
  - Full-window `offDiagonalCensus_and_overlap_credit` ($W_{\mathrm{off}} + |\mathrm{primitiveRows}| + \omega(2M) = \pi(2M - 2) + |\mathrm{bothComposite}|$) holds with `0` discrepancy on all `18` full targets (`60,060..1,021,030`).
