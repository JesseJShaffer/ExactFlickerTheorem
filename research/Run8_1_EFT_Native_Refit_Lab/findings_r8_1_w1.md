# Findings `R8.1-W1` — EFT-Native Legendre `T_{z4}` Disjoint LPF/GPF, `#043` `ExactFlicker`, `#028` `Model-B r = -1` & Direct Type-I `Q_hi` Linear Summation

**Run ID:** `Run8.1-EFT-Native-Refit-Lab-R8.1-W1`  
**Script:** `probe_r8_1_w1_legendre_eft_type1.py`  
**Receipt:** `receipt_r8_1_w1.json` (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`)  
**Scales:** $S \in \{50, 100, 316, 1000, 3162, 5000\}$ on $[S^2 + 1, S^2 + 2S]$ (`sum |T_{z4}| = 2,657`).

---

## 1. Live Wave-0 $\to$ Wave-$t$ Clipped RASTER & `#013` Carrier Verification

All `2,657` elements of $T_{z4}(S)$ across $S \in \{50, 100, 316, 1000, 3162, 5000\}$ were generated strictly via live Wave-0 $\to$ Wave-$t$ clipped RASTER on anchored wave tiles (`A = 6! = 720`, `W = 30`, `192` Wave-0 coprime slots screened exclusively by `#016` `b_pulse` on `{2, 3, 5}`) and `#020` `tdmEndpointPulse`. Live `#013` `WaveShearQuotientWitness` addresses `(t_wave, r_slot, u_cof, rem)` obeying $720 \cdot t_{\mathrm{wave}} + r_{\mathrm{slot}} = d \cdot u_{\mathrm{cof}} + \mathrm{rem}$ were verified across **every** element of $T_{z4}(S)$ (`z4` roughness check) and **every** composite's `#067` LPF and `#068` GPF owner hit:
- `wave_shear_live_carrier_checks = 5,503` ($\ge 2,657 = \sum |T_{z4}|$, specifically `2,657 + 2 * 1,423 = 5,503`), `0` mismatches.
- `b_pulse_and_tdm_checks = 929,928`, `0` exceptions.

---

## 2. `#067` / `#068` Disjoint LPF/GPF, `#043` `ExactFlicker` & `#028` `Model-B r = -1` Receipts

| $S$ | $z_4$ | $\mathrm{cut}$ | $|T_{z4}|$ | $\pi_{\mathrm{shell}}$ | Composites | Distinct LPF Owners | Distinct `QS_m` Fibers | Populated `ExactSpecies14` | `#043` Rep1=Rep2 Monomials | `Model-B` `EvenOmega-PB` (`2 * S_PB`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `50` | `7` | `18` | `24` | `11` | `13` | `8` | `8` | `P_A (11), P_B (13)` | `24 / 24` | `13` (`0` `SQ_A`) |
| `100` | `10` | `30` | `46` | `23` | `23` | `14` | `18` | `P_A (23), P_B (21), P_SQ (2)` | `46 / 46` | `18` (`0` `SQ_A`) |
| `316` | `17` | `74` | `114` | `51` | `63` | `36` | `42` | `P_A (51), P_B (61), P_SQ (2)` | `114 / 114` | `57` (`0` `SQ_A`) |
| `1000` | `31` | `176` | `309` | `152` | `157` | `84` | `99` | `P_A (152), P_B (154), P_SQ (3)` | `309 / 309` | `142` (`0` `SQ_A`) |
| `3162` | `56` | `418` | `867` | `384` | `483` | `222` | `277` | `P_A (384), P_B (480), P_SQ (3)` | `867 / 867` | `428` (`0` `SQ_A`) |
| `5000` | `70` | `593` | `1297` | `613` | `684` | `330` | `409` | `P_A (613), P_B (680), P_SQ (4)` | `1297 / 1297` | `605` (`0` `SQ_A`) |

Key structural verifications (`0` exceptions across all `6` scales):
1. **`#067` / `#068` Zero-Slack Partition (`disjoint_lpf_gpf_owner_checks = 3,603`):** For every scale, $\sum_{q \in (z_4, S]} |H_q^{\mathrm{LPF}}(T_{z4})| = \sum_m |\mathrm{QS}_m(T_{z4})| = |T_{z4}| - \pi_{\mathrm{shell}}$ (`0` double-counting, `0` slack). Every $\Omega = 2$ composite has $m = \mathrm{LPF} \le S$, whereas every $\Omega = 3$ composite (`P_B` triprime or `P_SQ`) has $m = n/\mathrm{GPF} > S$ and $\mathrm{GPF} \le S$.
2. **`#043` `ExactFlicker` Dual-Form Equality (`exact_flicker_rep1_eq_rep2_checks = 2,657`):** Independent Quotient-Zone enumeration over $(p, m_{\mathrm{sh}}, e)$ matches WaveSet Pulse-Grid `(A = 720, W = 30)` monomial-by-monomial across all populated `ExactSpecies14` classes (`2,657 / 2,657` monomials). `ExactFlickerCertificate` 7-quota conservation passes on all `746` masked active `(720, r_slot)` slots and `72` full affine progressions (`exact_flicker_7quota_cert_checks = 818`), with `0` violations of `#043` genealogical TDM offsets.
3. **`#028` `Model-B r = -1` Exact Squarefree Isolation (`modelB_neg1_checks = 3,920`):** Across both `EvenOmega` elements ($S^{\mathrm{Model\,B}}(-1) + S = 2\,S_{\mathrm{Even}\Omega\text{-}\mathrm{PB}}$) and full $T_{z4}$ ($S^{\mathrm{Model\,B}}(-1) + S = 2(S_{P_A} + S_{P_B})$), `0` exceptions occur.

---

## 3. `#125` `wOrthZ` (`denom = q`) & Direct Type-I `Q_hi` Linear Summation vs. Run 8 All-Band Cauchy–Schwarz

For every prime $q \in (z_4, S]$, exact `#125` $\sum_{n \in T_{z4}} w_{\mathrm{OrthZ}}(q, n) = q \cdot h_q - |T_{z4}|$ and exact rational `Fraction` filter-bank additivity $E_2(T_{z4}, Q_{\mathrm{lo}}) + E_2(T_{z4}, Q_{\mathrm{hi}}) = E_2(T_{z4}, Q_{\mathrm{band}})$ (`denom = q` strictly) hold with `0` discrepancy (`worthz_type1_checks = 3,577`). Both `#097` `M1` Fubini transpose (`<= 1` prime $q \in [S/2, S]$ per $z_4$-rough cofactor $c > S$: `614` cofactors, `105` hits at $S = 5000$, `0` violations) and Identity `#7` (`<= k` hits on $(S/k, S/(k-1)]$, `0` exceptions) hold at all `6` scales.

### 3.1 Budget Comparison Across $S = 50..5000$ (`ratio = C_asym / (A_supply + C_credit)`)

| $S$ | $\sum_{Q_{\mathrm{band}}} \frac{1}{q}$ | `#067` LPF (`|A_miss|/|T|`) | Exact `O_actual` | Run 8 CS (`Q_lo \| Q_hi`) | Hybrid `Q_lo` CS + `Q_hi` Signed | Hybrid `Q_lo` CS + `Q_hi` Abs | Hybrid `Q_lo` CS + `Q_hi` BandAbs | Hybrid `[S/2, S]` Only |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `50` | `0.485456` | `0.541667` | `0.541667` | `0.804683` | `0.571041` | `0.588641` | `0.596594` | `0.677182` |
| `100` | `0.626627` | `0.500000` | `0.568750` | `0.764572` | `0.615448` | `0.615448` | `0.686607` | `0.698294` |
| `316` | `0.619677` | `0.552632` | `0.586486` | `0.863850` | `0.649052` | `0.670444` | `0.678419` | `0.739639` |
| `1000` | `0.632383` | `0.508091` | `0.546269` | `0.876336` | `0.638474` | `0.684616` | `0.695059` | `0.792218` |
| `3162` | `0.668755` | `0.557093` | `0.605344` | `0.922610` | `0.677113` | `0.677113` | `0.690203` | `0.818131` |
| `5000` | `0.676406` | `0.527371` | `0.577144` | **`0.930942`** | **`0.675004`** | **`0.712813`** | **`0.712813`** | `0.827547` |

### 3.2 Dispersion Scaling Diagnosis at $S = 5000$ (`|T_{z4}| = 1,297`)

- **Run 8 All-Band Cauchy–Schwarz (`0.930942`):** Reproduced identically (`0.930942`). The fatal flaw is on $Q_{\mathrm{hi}} = (593, 5000]$ (`|Q_hi| = 561`), where `disp_cs_hi = 343.6198` (`0.264934 * |T|`). Because $|Q_{\mathrm{hi}}| \sim S / \log S$ has the **same asymptotic order** as $|T_{z4}| \sim 4S / (e^{\gamma_{\mathrm{E}}} \log S)$ and $E_2(Q_{\mathrm{hi}}) = 210.4716 = \Theta(|T_{z4}|)$, `sqrt(|Q_hi| * E2(Q_hi))` is **irreducibly $\Theta(|T_{z4}|)$** (`~0.265 |T|`) and pushes `ratio` steadily upward (`0.8047 -> 0.9309`), threatening `>= 1` asymptotically!
- **Why Replacing `[S/2, S]` Alone Is Insufficient (`0.827547`):** Even after bypassing Cauchy–Schwarz on $[S/2, S]$ (`disp_cs_k2 = 147.1152` vs `|res_k2_signed| = 4.1237`, a `35.7x` reduction), the intermediate band `(593, 2500)` still contains `259` primes (`Theta(S / log S)`) and keeps `ratio_hybrid_k2_only` climbing (`0.6772 -> 0.8275`).
- **Full `Q_hi` Direct Type-I Linear Summation (`0.712813` abs / `0.675004` signed):** Evaluating $\sum_{q \in Q_{\mathrm{hi}}} (h_q - |T|/q)$ linearly collapses the entire $Q_{\mathrm{hi}}$ dispersion from `343.6198` (`0.2649 |T|`) down to `27.4051` (`0.0211 |T|`, `12.5x` smaller!), while on $Q_{\mathrm{lo}} = (70, 593]$ (`|Q_lo| = 89 = O(S^{3/4} / \log S) = o(|T|)`), `#125` `parsevalE2Q` Cauchy–Schwarz gives `disp_cs_lo = 128.6375` (`0.0992 |T| = O(S^{7/8} / \log S) = o(|T|)`). Meanwhile the Mertens harmonic main term $\sum_{q \in (z_4, S]} 1/q = 0.676406 \to \ln 2 \approx 0.693147 < 1$.
- **Exact `#067` Disjoint LPF Owner Budget (`0.527371`):** Under disjoint first-owner partitioning $\sum |H_q^{\mathrm{LPF}}| = |T_{z4}| - \pi_{\mathrm{shell}}$, there is zero `k_2`/`k_3` overlap and the composite obstruction fraction sits stably around `0.5000..0.5571` (`0.527371` at $S = 5000$).

---

## 4. Formulated Guardrail: `R8.1-GUARD-L2` (Superseding `R8-GUARD-L2`)

> **`R8.1-GUARD-L2` (EFT-Native Disjoint LPF/GPF + `Q_lo` `#125` Parseval + Full `Q_hi` Type-I Linear Summation):**
> On $T_{z4}(S)$, exact `#067` disjoint LPF ownership satisfies $\sum_{q \in (z_4, S]} |H_q^{\mathrm{LPF}}(T_{z4})| = |T_{z4}| - \pi_{\mathrm{shell}}$ (`0.527371 |T|` at $S = 5000$), identically matching `OSP-06` $O_{\mathrm{actual}} = 3 \sum |H_q^{\mathrm{LPF}}| + C_{\mathrm{credit}}$ (`ratio_exact = 0.577144`). When upper-bounding $3 S_1$ via `#125` `wOrthZ`/`parsevalE2Q` (`denom = q` strictly), `L^2` Cauchy–Schwarz is asymptotically admissible **only** on $Q_{\mathrm{lo}} = (z_4, \mathrm{mixedTriprimeCap}(S, 1)]$ where $|Q_{\mathrm{lo}}| = O(S^{3/4}/\log S) = o(|T_{z4}|)$ yields `disp_cs_lo = O(S^{7/8}/\log S) = o(|T_{z4}|)`. Applying `L^2` Cauchy–Schwarz anywhere in $Q_{\mathrm{hi}} = (\mathrm{cut}, S]$—even after isolating $[S/2, S]$—leaves $|Q_{\mathrm{hi}} \setminus [S/2, S]| = \Theta(S/\log S) = \Theta(|T_{z4}|)$ primes whose Bernoulli `0/1` hit variance inflates `disp_cs_hi` to $\Theta(|T_{z4}|)$ (`343.62 = 0.2649 |T|` at $S = 5000$, driving Run 8's `0.930942` climb and `0.827547` for `[S/2, S]`-only). Asymptotic closure of `LEG-GUARD-04`/`OSP-06` requires pairing `#125` `parsevalE2Q` on $Q_{\mathrm{lo}}$ with **direct Type-I linear summation** across **all** of $Q_{\mathrm{hi}} = (\mathrm{cut}, S]$ (`#097` `M1` Fubini transpose + Identity `#7` banded multiplicity), collapsing `Q_hi` error to `0.0211 |T|` and anchoring `ratio_hybrid` at `0.7128` (`0.6750` signed) near the Mertens $\ln 2 \approx 0.6931 < 1$ asymptote.
