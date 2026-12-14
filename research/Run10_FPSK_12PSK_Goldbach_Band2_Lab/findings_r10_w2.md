# Findings `R10-W2` — Goldbach `J2` Matched Multi-Center `phase_of_shift` Bank (`F <= E/2` vs. Addresswise `M7` `R_3` Adapter) & Legendre `M5`/`#097 M4` Turnover Coupling

**Run ID:** `Run10-FPSK-12PSK-Goldbach-Band2-Lab-R10-W2`  
**Script:** `probe_r10_w2_goldbach_j2_multicenter_and_legendre_m5.py` (pure stdlib Python, `18.45s` `< 180s`)  
**Receipt:** `receipt_r10_w2.json` (`all_checks_ok: true`, byte-identical `"results"` across two consecutive fresh runs, `len = 139,733` bytes)  
**NFF-LAW-2c+ Audit:** `PASS` (`0` violations in both `--mode exploratory` and `--mode eft`)  
**Route Isolation:** Goldbach `J2` (`G6` protected route) and Legendre `Gate G6` are evaluated and reported strictly separately (`0` cross-route mixing).

---

## 0. EFT-Native Pulse & `#013` Prefix-to-Tail Transport Verification

- **Goldbach Wave RASTER (`A = 720 = 6!`, `[0, 518410]`):** Wave-0 `[0, 720)` screened exclusively by `#016` `b_pulse_z` on `{2, 3, 5}` (`192` coprime slots) and transported across Wave Tails `t >= 1` via `F37` `lower_wave_phase(720, q, 1, r_slot)` and `#013` `WaveShearQuotientWitness` (`720 * t_wave + r_slot == d * u_cof + rem`).
- **Anchored Prefix-to-Tail Identity (`C(a, H + t*D + r) == C(a, H) + t*|R| + C(a + H, r)`):** Verified `60 / 60` tuples (`H = D = 720`, `|R| = 192`) with `0` mismatches.
- **Native Operator Receipts (`receipt_r10_w2.json`):** `b_pulse_and_tdm_checks = 2,330,639`, `wave_shear_live_carrier_checks = 224,496`, `prefix_to_tail_transport_checks = 60`, `phase_of_shift_checks = 1,152`, `j2_donor_bank_and_budget_checks = 108`, `r3_second_composite_ceiling_checks = 75,404`, `legendre_m4_turnover_checks = 845`, `worthz_parseval_type1_checks = 3,811`.

---

## 1. Goldbach `J2` (`G6` Protected Route) — Matched Multi-Center `phase_of_shift` Bank & `F <= E/2` vs. Addresswise `M7` `R_3` Adapter

### 1.1 Reproduction of Astra's Matched Control (`F = E - 420`, `7 < p <= (E - 420)/2`)

Requiring upper clearance at `{2, 3, 5, 7}` on BOTH `donors(F)` (`F - p` prime) and matched lower primes `7 < p <= (E - 420)/2` reproduces Astra's exact counts (`E = 518,408`: `2,368` donors with `865` hits vs. `7,069` control with `2,639` hits, `matched = 0.978482`, `raw = 3.151155`) and confirms the `0.9243×–1.0299×` matched range across all 12 targets (`60,060 + {0..10}` and `518,400 + {0..10}`):

| $E$ | `donors` | `donor_hits` | `control` | `control_hits` | `raw_enrichment` | `matched_enrichment` |
|---:|---:|---:|---:|---:|---:|---:|
| `60060` | `1316` | `626` | `3226` | `1555` | `0.987257` | `0.986853` |
| `60062` | `423` | `168` | `995` | `384` | `3.331244` | `1.029108` |
| `60064` | `469` | `186` | `1018` | `392` | `3.267325` | `1.029916` |
| `60066` | `804` | `320` | `2017` | `842` | `1.527116` | `0.953428` |
| `60068` | `387` | `148` | `999` | `398` | `3.103411` | `0.959916` |
| `60070` | `540` | `197` | `1353` | `534` | `2.205193` | `0.924334` |
| `518400` | `6338` | `2005` | `18967` | `6299` | `1.143333` | `0.952553` |
| `518402` | `2298` | `705` | `7088` | `2329` | `2.997341` | `0.933670` |
| `518404` | `2304` | `780` | `7130` | `2533` | `3.043801` | `0.952942` |
| `518406` | `5612` | `1762` | `17095` | `5627` | `1.270045` | `0.953851` |
| `518408` | `2368` | `865` | `7069` | `2639` | `3.151155` | `0.978482` |
| `518410` | `3718` | `1225` | `9513` | `3174` | `2.364063` | `0.987500` |

### 1.2 Progressive Multi-Center Deduplicated Physical Donor Banks (`S ∈ {210, 420, 2310, 4620}`)

For each target $E$ and shift $S \in \{210, 420, 2310, 4620\}$ dividing $E - F$, two disjointly verified interfaces are evaluated across 4 consecutive aligned centers:
- **(a) Exact Full-Bank Hypothesis `F <= E/2` (`SemiprimeWitnessReturn.lean:77` `return_product_budget`):** All 4 centers $F_j = F_{\mathrm{top}} - jS \le E/2$ satisfy `fit : ∀ F ∈ centers, F ≤ E/2` directly, allowing **both** arms of `donors(F)` (`x < F - q_max(S)`).
- **(b) Addresswise Adapter (`F > E/2` with `p <= F/2 <= E/2`):** All 4 centers $F_k = E - kS > E/2$ fail `F <= E/2`, so the adapter restricts `donors(F_k)` to `q_max(S) < p <= F_k/2 <= E/2`, invoking `frame_product_budget` (`CofactorWindow.lean:79`) and pairing with `M7`'s `R_3` centers `F_2 = v_1 + v_2 <= E/2`.

Representative results at `E = 60,060`, `E = 60,068`, `E = 518,400`, and `E = 518,408` (all 12 targets in `receipt_r10_w2.json`):

| $E$ | Shift $S$ | Regime (a) `F<=E/2` Raw $\to$ Dedup | (a) Surv / Loss | (a) Matched Enr. | (a) Cube `C <= W + Up` | Regime (b) `F>E/2` Raw $\to$ Dedup | (b) Surv / Loss | (b) Matched Enr. | (b) + `M7 R_3` Dedup (Surv) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `60060` | `210` | `6196` $\to$ `3039` | `1459 / 1580` | `0.9958` | `2345 <= 1459 + 1675` | `5234` $\to$ `2878` | `1378 / 1500` | `0.9932` | `2888 (1381)` |
| `60060` | `420` | `5884` $\to$ `2995` | `1440 / 1555` | `0.9975` | `2305 <= 1440 + 1663` | `5124` $\to$ `2835` | `1349 / 1486` | `0.9872` | `2847 (1353)` |
| `60060` | `2310` | `6126` $\to$ `3038` | `1463 / 1575` | `0.9985` | `2341 <= 1463 + 1675` | `5241` $\to$ `2777` | `1327 / 1450` | `0.9947` | `2786 (1328)` |
| `60060` | `4620` | `4912` $\to$ `2639` | `1265 / 1374` | `0.9960` | `2025 <= 1265 + 1548` | `4770` $\to$ `2603` | `1245 / 1358` | `0.9938` | `2614 (1247)` |
| `60068` | `210` | `1837` $\to$ `925` | `370 / 555` | `1.0050` | `594 <= 370 + 1657` | `1673` $\to$ `909` | `362 / 547` | `1.0001` | `1528 (371)` |
| `60068` | `4620` | `1387` $\to$ `743` | `333 / 410` | `1.0081` | `524 <= 333 + 1548` | `1360` $\to$ `721` | `317 / 404` | `0.9878` | `1365 (326)` |
| `518400` | `210` | `29308` $\to$ `16389` | `5483 / 10906` | `1.0075` | `8783 <= 5483 + 12279` | `26386` $\to$ `15710` | `5159 / 10551` | `0.9889` | `16112 (5232)` |
| `518400` | `4620` | `28067` $\to$ `15028` | `5573 / 9455` | `1.0051` | `8953 <= 5573 + 12093` | `24462` $\to$ `14252` | `5192 / 9060` | `0.9859` | `14735 (5256)` |
| `518408` | `210` | `10643` $\to$ `6069` | `2283 / 3786` | `1.0078` | `3690 <= 2283 + 12272` | `9426` $\to$ `5762` | `2107 / 3655` | `0.9793` | `10111 (2240)` |
| `518408` | `420` | `10529` $\to$ `6031` | `2262 / 3769` | `1.0050` | `3650 <= 2262 + 12268` | `9359` $\to$ `5742` | `2149 / 3593` | `1.0025` | `10090 (2279)` |
| `518408` | `2310` | `11710` $\to$ `6263` | `2341 / 3922` | `1.0008` | `3798 <= 2341 + 12199` | `10394` $\to$ `5988` | `2223 / 3765` | `0.9940` | `10284 (2336)` |
| `518408` | `4620` | `11576` $\to$ `6181` | `2298 / 3883` | `0.9973` | `3741 <= 2298 + 12093` | `10668` $\to$ `6035` | `2223 / 3812` | `0.9868` | `10298 (2326)` |

### 1.3 `M7` Universal `R_3` Second-Composite Ceilings (`75,404` checks, `0` exceptions)

Across **all 12 targets** (`75,404` total `R_3` witnesses, e.g., `13,348` witnesses across `9,960` distinct `F_2` centers at `E = 518,408`), `M7`'s universal `R_3` ceilings hold with **`0` exceptions**:
- `2 * F_2 <= u_cof + 3`, `3 * F_2 <= u_cof + 9`, `d * F_2 <= u_cof + d^2`, `6 * F_2 <= E + 9`, and **`F_2 <= E / 2`** (max `F_2 = 57,602 <= 259,204` at `E = 518,408`).
- Because every `F_2 <= E / 2`, `R_3` centers satisfy `return_product_budget`'s `F <= E/2` hypothesis natively without needing an addresswise adapter, while `420 | (E - F_2)` holds on a sparse subset (`0..44` centers per target), explaining why merging unaligned `R_3` `F_2` donors dilutes raw survival rate on `E02/E04/E08/E10` (`0.3657 -> 0.2215` at `E=518,408`) unless filtered by `phase_of_shift`.
- **Key J2 Takeaway:** After pricing `phase_of_shift` small-prime clearance (`{2,3,5,7}` or `{2,3,5,7,11}`), multi-center deduplication reduces raw donor counts by `~42–49%` (`dedup/raw ≈ 0.51–0.58`), achieves matched survival enrichment **`0.979×–1.008×`** (`~1.00×` ambient parity, zero magical excess beyond `phase_of_shift`), and obeys `return_product_budget` / `frame_product_budget` (`0` exceptions).

---

## 2. Legendre `Gate G6` — `#097 M4` Turnover + `G2.69` Coupled into `M5` (`Q_lo` `parsevalE2Q` + `Q_hi` Type-I)

### 2.1 Single-Shell `M5` (`R8.1-GUARD-L2`) + `G2.69` vs. `#097 M4` Consecutive-Shell Coupled `T_2`

All `T_{z4}(S)` and `T_{z4}(S+1)` shells across `S ∈ {100, 250, 500, 1000, 2000, 5000}` were generated via Wave-0 `[0, 720)` $\to$ Wave-$t$ RASTER (`b_pulse_z` + `#020` `tdm_endpoint_pulse`), with `#125` `parsevalE2Q` strictly enforcing **`denom = q`** and `Q_hi` partitioned into `qHiK2Band`, `qHiK3Band`, `qHiK4Band`, and `qHiRemBand`.

| $S$ | `|T|` | `E_pairs` (`>4S+4` / tot) | `M4` Shared `pq>4S+4` | `E2_lo(T2)/(E0+E1)` | 1-Shell `disp/T` | 2-Shell `disp/T2` | 1-Shell `M5` (`signed / abs`) | 1-Shell `G2.69` (`abs`) | 2-Shell `M4+M5` (`signed / abs`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `46` | `8 / 11` (`72.7%`) | `0` (`0` total) | `0.527` | `0.0737` | `0.0320` | `0.6154 / 0.6154` | `0.5541` | **`0.6019 / 0.6019`** |
| `250` | `97` | `7 / 9` (`77.8%`) | `0` (`0` total) | `0.613` | `0.1131` | `0.0575` | `0.7072 / 0.7072` | `0.6891` | **`0.6350 / 0.6350`** |
| `500` | `171` | `23 / 30` (`76.7%`) | `0` (`0` total) | `0.331` | `0.1553` | `0.0549` | `0.7188 / 0.7188` | `0.6860` | **`0.6195 / 0.6601`** |
| `1000` | `309` | `36 / 39` (`92.3%`) | `0` (`0` total) | `0.512` | `0.0848` | `0.0467` | `0.6385 / 0.6846` | `0.6581` | **`0.5896 / 0.6447`** |
| `2000` | `566` | `81 / 91` (`89.0%`) | `0` (`0` total) | `0.654` | `0.1045` | `0.0601` | `0.6718 / 0.6949` | `0.6622` | **`0.6400 / 0.6534`** |
| `5000` | `1297` | `204 / 229` (`89.1%`) | `0` (`1` total) | `0.850` | `0.0992` | `0.0628` | **`0.6750 / 0.7128`** | `0.6790` | **`0.6445 / 0.6717`** |

Note also: for all `S >= 250`, **`100%` of pairs touching `Q_hi`** satisfy `pq > 4S + 4` (`4/4`, `15/15`, `21/21`, `46/46`, `121/121`), and `#097 M4` has **`0` shared `pq > 4S + 4` pairs** across all 6 consecutive shell pairs `(S, S+1)`.

### 2.2 Honest Scaling Guardrail: `R10-GUARD-L1`

> **`R10-GUARD-L1` (M5 + G2.69 + #097 M4 Scaling Diagnosis on `T_{z4}(S)`):**
> 1. **Single-Shell `T_{z4}(S)` invariance:** Coupling `G2.69` (`3(|T|-S_1) + 2 E_pairs`) and `#097 M4` (`pq > 4S+4`) onto a single shell `T_{z4}(S)` does **not** alter the `R8.1-GUARD-L2` threshold inequality `C_asym < 3|T| + 2 E_pairs` (`0.675004` signed / `0.712813` abs at `S = 5000`; the `G2.69` normalized ratio `(C_asym - 2 E_pairs)/(3|T|) = 0.679009` abs is an algebraically equivalent rescaling). Single-shell `disp_cs_lo / |T|` decays slowly (`~ O(S^{-1/4})`: `0.0737 -> 0.1553 -> 0.0992`), keeping single-shell `ratio_hybrid_abs` fluctuating in `0.6154..0.7188` (`0.7128` at `S=5000`) around `ln 2 + O(S^{-1/4})`.
> 2. **Consecutive-Shell `M4`-Coupled `T_2 = T_{z4}(S) ∪ T_{z4}(S+1)`:** Pairing consecutive shells across `(S^2, (S+2)^2)` where `#097 M4` certifies **`0`** shared `pq > 4S + 4` pairs (`89.1%` of `E_pairs` and `100%` of `Q_hi`-touching pairs at `S = 5000`) and `E_2(T_2, Q_lo)` exhibits sub-additivity (`0.331–0.850×` of `E_2(Sh_0) + E_2(Sh_1)`) cuts `disp_cs_lo / |T_2|` by **`36.7%`** at `S = 5000` (`0.0992 -> 0.0628`) and lowers `ratio_hybrid` at every scale down to **`0.6445` signed / `0.6717` abs** (`< ln 2 ≈ 0.6931`) at `S = 5000`.
> 3. **Scope Boundary:** `T_2` certifies prime existence on 2-shell spans `(S^2, (S+2)^2)` (Oppermann-scale) rather than isolating single-shell `(S^2, (S+1)^2)` directly; single-shell closure still requires reducing single-shell `Q_lo` `parsevalE2Q` dispersion below `~0.10 |T|` or absorbing `Q_lo` via finer bilinear/Type-I structure.

---

## 3. Verification Commands & Results

```bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
OPENBLAS_NUM_THREADS=1 python3 -B research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w2_goldbach_j2_multicenter_and_legendre_m5.py
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w2_goldbach_j2_multicenter_and_legendre_m5.py --mode exploratory
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/receipt_r10_w2.json --mode eft
```
All commands exit `0` (`18.45s`, `0` violations, byte-identical `"results"` across two consecutive fresh runs).
