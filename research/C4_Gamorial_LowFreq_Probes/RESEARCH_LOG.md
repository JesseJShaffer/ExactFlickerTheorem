# C4-Gamorial-LowFreq-v1 — Research Provenance Log

- **Run ID:** `C4-Gamorial-LowFreq-v1`
- **Status:** `ALL CHECKS PASSED` (`all_checks_ok: true`)
- **Total Wall-Clock Runtime:** `15.612 s` (`P1`: `6.956 s`, `P2`: `3.721 s`, `P3`: `4.421 s`, `P4`: `0.514 s`)
- **Reproduction Command:**
  ```bash
  /home/nothideokuze/VirtualFiles/venv/bin/python3 -B \
    /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/run_c4_probes.py
  ```
- **Machine-Verified Receipt:** [`c4_probe_receipt.json`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/c4_probe_receipt.json)

---

## 1. Probe Suite Inventory

- [`c4_common.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/c4_common.py): Pure-pulse prime generator (`b_pulse_z`), Möbius table, Gamorial spine `r_spine(m) = (\Gamma(m + 1/2)/\Gamma(m))^4`, smooth local weights `smooth_local_weights_table`, `W^2` divisor oracle `divisor_weights_w2`, high-precision tail-accelerated `svj_trace` / `svj_trace_batch`, and 8-term Euler–Maclaurin `fast_dirichlet_L`.
- [`probe_p1_zeta_svj_and_lowfreq.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/probe_p1_zeta_svj_and_lowfreq.py): `6/6` `complex_gamma_anchor.md` calibration, spine sweep up to `m = 150` (`V = 90,000`), Mellin contour split against `T_*`, and $s = -2$ double-pole vs. $\gamma_1$ crossover.
- [`probe_p2_dynamic_gamorial_and_odd_species.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/probe_p2_dynamic_gamorial_and_odd_species.py): Exact `W^2` divisor gate, dynamic `P = \lceil m^{7/3}\rceil` & `P = m^3` Eq. (7) sweep (`m \in [2..30]`), derivative trace bias law, and odd-species balance `2 O_P = S_P^{(1)} - S_P^{(-1)}`.
- [`probe_p3_twisted_chi4_chi23_microscope.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/probe_p3_twisted_chi4_chi23_microscope.py): Pole-free twisted traces for $\chi_{-4}$ (`q = 4`) and $\chi_{-23}$ (`q = 23`) through `m = 100`, Mellin contour verification, first-zero visibility, and $\chi_{-4}$ prime-cutoff bias scan.
- [`probe_p4_countercase_offline_zero_bisection.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/probe_p4_countercase_offline_zero_bisection.py): Synthetic off-line zero detection threshold radii $R_{\mathrm{det}}$ and `sigma = 1 + 1/\log R` collar vs. oscillatory strip bisections for $\zeta$ and $\chi_{-4}$.
- [`run_c4_probes.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/run_c4_probes.py): Unified runner writing `c4_probe_receipt.json`.

---

## 2. Calibration Gate (`P1`: `6/6` Published `complex_gamma_anchor.md` Brackets)

All six reference values of $10^6 \cdot S_{V,J}(R_m)$ at $V = 2 m^2$ match the published enclosures in [`complex_gamma_anchor.md`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/SGCounter/complex_gamma_anchor.md):

| `m` | `V = 2m^2` | Observed $10^6 S_{V,J}(R_m)$ | Published Enclosure | Status |
|---:|---:|---:|:---:|:---:|
| 1 | 2 | `136592.79122454778` | `[136592, 136593]` | PASS |
| 2 | 8 | `-541790.8449271949` | `[-541791, -541790]` | PASS |
| 3 | 18 | `-1398656.4291315237` | `[-1398659, -1398655]` | PASS |
| 4 | 32 | `-1734612.530771584` | `[-1734614, -1734612]` | PASS |
| 8 | 128 | `-1972559.0848158603` | `[-1972561, -1972557]` | PASS |
| 12 | 288 | `-1993373.9100342144` | `[-1993380, -1993366]` | PASS |

Extended Mellin contour checks on `m in {4, 12, 30, 100}` matched `S_{V,J}(R_m)` with `max_mellin_contour_err = 2.678544538834093e-10` (and `1.3032507842560255e-13` at `m = 30`, `3.027213878256817e-13` at `m = 100`).

---

## 3. Positive Bisections & Verified Invariants

### 3.1 `P2` — Exact `W^2` Bridge, Dynamic `P = m^{7/3}` / `P = m^3` Eq. (7) & Odd-Species Balance
- **Exactness Gate (`P in {5, 7, 11}`, `R in {2, 4}`, `v in {-1, 0, 1}`, and `\log G_P(R)`):** `exact_gate_max_err = 1.064777029389046e-39` against brute-force `d | W^2` divisor evaluation (`divisor_weights_w2`).
- **Dynamic Eq. (7) Bisection (`m in [2..30]`, `R_m <= 885.125`, `P <= 27,000`):** `all_eq7_passed = true` (`0 < \log G_P(R_m) - 2 \ell(R_m) - R_m^2 D_P <= (\zeta(4)/3) R_m^4 / P^3` across all 11 `m` values for both `P_{7/3}` and `P_{cube}`).
- **Trace Bias & Odd-Species Balance (`2 O_P = S_P^{(1)} - S_P^{(-1)}`):**
  - Derivative trace bias $|(S_P^{(-1)}(R_m) - S(R_m)) - R_m^2 D_P|$ remained strictly below `0.5159x` of the Eq. (7) bound (`max_trace_bias_res_over_eq7_bd = 0.5158941690285477`).
  - At `m = 30` (`R_{30} = 885.1249911785427`, `P_{cube} = 27,000`), `D_P = 4.03176834967643e-06`, `O_P = 422.53610558939755`, giving `(O_P - 3 R_m / (2\pi)) / \sqrt{R_m} = -0.002687206354987556` and `(S_P^{(-1)} - R_m^2 D_P) / \sqrt{R_m} = -0.06727730018115717`.

### 3.2 `P3` — Pole-Free Twisted $\chi_{-4}$ & $\chi_{-23}$ Microscope
- `fast_dirichlet_L` (`k_blocks = 22`) matched `mp.dirichlet` at `s = 1.12 + 23i` within `1.2903667581500313e-15` ($\chi_{-4}$) and `3.069039122309917e-15` ($\chi_{-23}$).
- Mellin contour inversion on `m in {4, 12, 30, 60}` matched `S_\chi(R_m)` within `max_contour_err = 5.568878691519785e-13` ($\chi_{-4}$) and `2.359640260962692e-13` ($\chi_{-23}$).
- **Zero-Visibility Bisection vs. $\zeta$:** Removing the $s = 1$ pole and lowering $\gamma_1$ exponentially boosts $\left|\frac{\pi}{\sin(\pi \rho_1 / 2) L'(\rho_1)}\right|$:
  - $\zeta$: $\gamma_1 = 14.134725141734695$, $|2 c_1| = 1.8041658217531295 \times 10^{-9}$.
  - $\chi_{-4}$ (`L(0) = 0.5`, `Res_0 = 2.0`): $\gamma_1 = 6.020948904697597$, $|2 c_1| = 3.7472657764916524 \times 10^{-4}$ ($\approx 2.08 \times 10^5\times$ larger); at `m = 100` (`R = 9950.125`), the single $\rho_1$ conjugate pair accounts for `98.62%` of $S_{\chi_{-4}}(R) - 2$ (`ratio = 0.986214368202875`).
  - $\chi_{-23}$ (`L(0) = 3.0`, `Res_0 = 1/3`): $\gamma_1 = 2.871339848930368$, $|2 c_1| = 0.045789206964001856$ ($\approx 2.54 \times 10^7\times$ larger); at `m = 30` (`R = 885.125`), `S_{\chi_{-23}}(R) - 1/3 = 1.0452916643100656` vs. `zero1_osc = 1.1086913977459325` (`ratio = 1.0606526729338395`).

### 3.3 `P4` — Low-Frequency Collar vs. Oscillatory Strip Bisection (`sigma = 1 + 1/\log R`)
- Splitting `[0, T_*]` at $\delta \in \{0.25, 0.5, 1.0, 2.0\}$ reveals massive sign cancellation between the sub-collar `[0, \delta]` and oscillatory rest `[\delta, T_*]`:
  - $\zeta$, `R = 10,000` (`T_* = 5.345246341569248`): `low_freq_total = -2.764452391578338`, `first_integrand_sign_change_t = 0.09531377711254019`, with `\delta = 1.0` giving `collar = -386.05567938341176` vs. `osc_rest = +383.2912269918334`.
  - $\chi_{-4}$, `R = 10,000`: `low_freq_total = +1.5160555374970812`, `first_integrand_sign_change_t = 0.16970088383956847`, with `\delta = 0.25` giving `collar = +1380.3192553785873` vs. `osc_rest = -1378.8031998410902`.
- The first integrand sign change shrinks as $O(1 / \log R)$ (from `0.1868` at `R=100` to `0.0953` at `R=10,000` on $\zeta$), making uniform stationary-phase / collar-cancellation bounds essential before claiming any sign-definite positivity from fixed small $\delta$ alone.

---

## 4. Honest Empirical Guardrails (`C4-GUARD-*`)

- **`C4-GUARD-1` (`s = -2` Double-Pole Masking on $\zeta$):** Because $1/\zeta(s)$ has a double zero pole of the Mellin integrand $\frac{\pi}{2 \sin(\pi s / 2)\zeta(s)}$ at $s = -2$, $S(R) + 2$ decays with leading residue term $c_{\mathrm{dp}} (\log R) / R^2$ (`double_pole_logR_over_R2_coeff = 65.68477332576988`). Meanwhile the first critical zero $\gamma_1 \approx 14.1347$ has damped amplitude `1.8041658217531295e-09 * sqrt(R)`. Thus the $\gamma_1$ wave only overtakes the $s = -2$ residual above **`R_* = 43,232.65423865227`** (`m >= 209`). No probe with `R < 4.4 \times 10^4` can use raw $S(R) + 2$ on $\zeta$ to isolate $\gamma_1$.
- **`C4-GUARD-2` (Twisted $\chi_{-4}$ Prime-Cutoff Bias Sign Oscillation):** Scanning `D_P^{(\chi_{-4})} = G \prod_{3 \le p \le P} (1 - \chi_{-4}(p) p^{-2})^2 - 1/G` through `P = 199` produced **`20` sign flips** driven by `p \equiv 1 \pmod 4` vs. `p \equiv 3 \pmod 4` (`+0.03908` at `P=3`, `-0.04958` at `P=5`, `+0.01140` at `P=11`, `-0.00914` at `P=17`, `-5.587e-05` at `P=199`). Consequently, an unsigned/one-sided `D_P > 0` inequality valid for $\zeta$ does NOT transfer blindly to twisted prime cutoffs without conjugate-pair / signed cancellation structure.
- **`C4-GUARD-3` (Exponential High-Frequency Off-Line Zero Blindness of Unsmoothed Cosecant Kernel):** Damping `2 |\pi / (2 \sin(\pi \rho_0 / 2))| \sim 2\pi e^{-\pi |\gamma_0|/2}` causes detection radii $R_{\mathrm{det}}$ (even assuming unit slope $|L'(\rho_0)| \sim 1$) to explode with $|\gamma_0|$: at $\beta_0 = 0.75, \gamma_0 = 14.13473$, $O(1)$ threshold already needs `log10(R) = 11.792` and $\sqrt{R}$ overtake needs `log10(R) = 35.377` (at $\beta_0 = 0.6$, `14.741` and `88.444`). Conversely, the $R$-cosecant trace is sharply sensitive to real and ultra-low-lying critical zeros ($\gamma_0 = 0$: `R < 1`; $\gamma_0 = 2, \beta_0 = 0.75$: `log10(R_det_sqrt) = 2.267`; $\chi_{-23}$ at $\gamma_1 = 2.871$: visible already at `R \sim 885`). Therefore high-$\gamma$ RH/GRH bounds cannot rely on fixed-kernel cosecant damping alone and require either frequency-shifted / wave-packet kernels or all-$d$ global positivity mechanisms.

---

## 5. Recommended Run-3 Lean Promotion Targets (`LAW-1`–`LAW-5`, Under `< 900` Lines)

1. **Exact Finite-Stage `W^2` Divisor & Euler Identity (`P2` Gate):** Formalize the finite divisor representation `sum_{d | W^2} c(d) f(R/d)` for `v in {-1, 0, 1}`, exact odd-species pairing `2 O_P(R) = S_P^{(1)}(R) - S_P^{(-1)}(R)`, and `S_P^{(-1)}(R) = R^2 d/dR (\log G_P(R))` cleanly in pure `ExactFlickerTheorem` style without any black-box prime sieves (`0` `omega`/`decide`/`sorry`).
2. **Analytic Eq. (7) Dynamic Gamorial Bias Inequality (`P2` Sweep):** Formalize the uniform bias term `R^2 D_P` and `(\zeta(4)/3) R^4 / P^3` envelope for `P >= R^{7/9}` / `P = m^3`, isolating exact `R^2 D_P` subtraction for both `\log G_P(R)` and `S_P^{(-1)}(R)`.
3. **Low-Frequency Contour Bisection & `C4-GUARD-*` Hygiene (`P1`/`P3`/`P4`):** Formalize the contour split `[0, T_*] \sqcup [T_*, \infty)` on `\sigma = 1 + 1/\log R` with explicit `T_* = (\log R + 2 \log\log R)/\pi + 1` exponential tail decay, paired with explicit formal counter-lemmas encoding `C4-GUARD-1..3` so downstream Run-3 agents target frequency-shifted / twisted `L(s, \chi_{-q})` low-zero barriers and global positivity without falling into high-$\gamma$ cosecant damping traps.
