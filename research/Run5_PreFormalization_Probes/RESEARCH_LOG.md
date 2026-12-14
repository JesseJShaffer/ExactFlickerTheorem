# Run 5 Pre-Formalization Smoke-Test Research Log (`R5-A` – `R5-D`)

> **Scope & Isolation:** Pure read-only Step-1 Python empirical discovery & falsification suite executed in `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/` while **Run 4** builds in the main session. Zero `.lean` edits, zero `lake` commands, zero `git` mutations, and zero `ES_Zeros` imports.
>
> **Repro Command:**
> ```bash
> /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/run_r5_probes.py
> ```
> **Audit Receipt:** [run5_probes_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/run5_probes_receipt.json) (`all_checks_ok: true`, elapsed `132.007 s`; hygiene grep: `0` code hits for `math.gcd`, `pow(..., -1,`, `gaussian_prime_norms_up_to`, `mobius_table_1d`, `mp.e1`, `Akatsuka`).

---

## Executive Summary of Verbatim Timings

| Stage | Script | Elapsed (s) | Verdict |
|---|---|---:|---|
| Precompute Gaussian primaries (`7,854`) | [run_r5_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/run_r5_probes.py) | `0.142` | `ok` |
| **`R5-A`** Wall #1 Cauchy Shift & Cap Decay | [r5_a_wall1_contour_shift.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/r5_a_wall1_contour_shift.py) | `126.615` | `ok: true` (**Green light for Lane D1**) |
| **`R5-B`** Hecke All-`k` Theta, `3-4-1`, Turán | [r5_b_hecke_allk_turan_and_341.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/r5_b_hecke_allk_turan_and_341.py) | `4.801` | `ok: true` (**`R5-GUARD-H1` + `R5-GUARD-H2` discovered**) |
| **`R5-C`** Legendre Short-Window `L^2/L^4` & `T_{z4}` | [r5_c_legendre_short_window_and_pven_moment.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/r5_c_legendre_short_window_and_pven_moment.py) | `0.387` | `ok: true` (**`99.3%–100%` `T_{z4}` floor + `R5-GUARD-L1`**) |
| **`R5-D`** Twin Korial-2, DH `1/42`, Native OMC | [r5_d_twin_korial2_and_dh_calibration.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/r5_d_twin_korial2_and_dh_calibration.py) | `0.062` | `ok: true` (**`TP-GUARD-03` confirmed + OMC transfers verified**) |

---

## Pillar 1 (`R5-A`): Wall #1 — Finite-Rectangle Cauchy Shift & Horizontal Cap Decay

Tests the 2-stage Run-5 (`D1`) discharge plan for `ContourResidueShiftContract` (`GuinandWeilContourMellinExplicitBridge.lean` and the 6 downstream Weil/Positivity modules) on `[-0.5, 1.5] × [-T, T]` paired with `gaussianToeplitzWeilKernel` $\Phi(z) = (\pi/\alpha)\exp((z - i t_0)^2/(2\alpha))$ ($\alpha = 1$).

### 1.1 Super-Exponential Horizontal Cap Extinction (`35`-digit precision)

| Height `T` | `|H_top(xi_0, t_0=0)|` | `\exp(-T^2 / 2)` | `|H_top(Lambda_4, t_0=6)|` | `\exp(-(T-6)^2 / 2)` |
|---:|---:|---:|---:|---:|
| `5` | `6.346038e-07` | `3.726653e-06` | `0.549343` | `0.606531` |
| `10` | `1.318460e-23` | `1.928750e-22` | `3.728111e-04` | `3.354626e-04` |
| `15` | `1.364102e-50` | `1.386343e-49` | `5.065355e-19` | `2.576757e-18` |
| `20` | `1.203065e-87` | `1.383897e-87` | `1.282502e-43` | `2.748785e-43` |
| `30` | `6.779417e-196` | `3.693883e-196` | `1.096393e-125` | `8.378943e-126` |

- Across every height `T = 5..30`, $|H_{\mathrm{top}}(T)| / \exp(-(T - t_0)^2 / 2) = O(1)$, confirming that **any** crude polynomial $O(T^A)$ log-derivative bound on zero-free horizontal lines $T_k \in [k, k+1]$ (available from `GRH24`/`GRH32` `BorelLocalZeroDensityEngine.lean`) drives both horizontal caps super-exponentially to `0`.

### 1.2 Exact Finite-Rectangle Cauchy Residue Identity (`30`-digit precision)

| Target & Box | Enclosed Zero(s) & Poles | `cauchy_lhs_re` | `expected_residue_sum_re` | `abs_err` | `top_cap_abs` |
|---|---|---:|---:|---:|---:|
| `\Lambda(s, \chi_{-4})`, `T = 12, t_0 = 6` | `\pm 6.0209489047`, `\pm 10.2437703042` (`0` poles) | `3.141289224310233` | `3.141289224310233` | `3.944305e-31` | `4.384699e-09` |
| `\xi_0(s)`, `T = 16, t_0 = 14` | `\pm 14.1347251417` + poles `s = 0, 1` (`-1` each) | `3.1132103291122255` | `3.1132103291122255` | `2.500138e-233`* | `0.045772` |

*\*Honest numerical note:* For `\xi_0` at `30`-digit working precision, the real parts of `cauchy_lhs_z` and `expected_res_z` agreed identically to all `30` decimal digits (`0` ulp difference at `dps = 30`), leaving only the symmetric imaginary-part rounding tail (`2.50e-233`). Both rectangles verify exact Cauchy residue closure to full `30`-digit working precision (`< 10^{-29}`).

---

## Pillar 2 (`R5-B`): Hecke Grössencharakter $L(s, \psi_k)$ — Guardrails `R5-GUARD-H1` & `R5-GUARD-H2` + Universal `3-4-1`

### 2.1 All-`k` Pointwise Theta Sweep (`k = 1..8`, weights `4k = 4..32`)

| `k` | Weight `4k` | `\theta_{4k}(1)` | `\min_{t \in [1, 3]} \theta_{4k}(t)` | Pointwise `> 0` on `t \ge 1`? | `L(1/2, \psi_k)` |
|---:|---:|---:|---:|:---:|---:|
| `1` | `4` | `+0.143191` | `+3.226939e-04` | **Yes** | `+0.520074` |
| `2` | `8` | `+0.295308` | `+3.232149e-04` | **Yes** | `+1.684125` |
| **`3`** | **`12`** | **`-0.233915`** | **`-0.233915`** | **NO (`R5-GUARD-H1`)** | **`+1.215168`** |
| `4` | `16` | `+3.198942` | `+3.294668e-04` | Yes | `+3.168806` |
| `5` | `20` | `-4.530458` | `-4.530458` | NO | `+0.815732` |
| `6` | `24` | `+307.492020` | `+4.295003e-04` | Yes | `+3.885683` |
| `7` | `28` | `+10171.377315` | `-0.803489` | NO (positive at `t=1`, dips `< 0` for `t > 1`) | `+1.823122` |
| `8` | `32` | `-41619.400264` | `-41619.400264` | NO | `+3.642427` |

- **`R5-GUARD-H1` (Locked):** Naive all-`k` pointwise theta positivity `\theta_{4k}(t) > 0` fails immediately at **`k = 3`** (weight `12`, where `(1+i)^{12} = -64` overwhelms `4 e^{-\pi}`). Notice also `k = 7` is positive at `t = 1` (`+10,171.38`) yet crosses zero on `(1, 3]`, and `L(1/2, \psi_k) > 0` across all `k = 1..8` even when `\theta_{4k}` changes sign.

### 2.2 Pólya–Jensen Kernel Log-Concavity & `L''''(u)` (`k = 1, 2`) — **`R5-GUARD-H2`**

| `k` (`\psi_k`) | `\max_{[0, 1.5]} L''(u)` | Globally Log-Concave (`L'' \le 0`)? | `\max_{[0, 1.5]} L''''(u)` | `L'''' \le 0` on Grid? | Degree-2 Jensen Turán `T_2(0), T_2(1), T_2(2)` |
|---:|---:|:---:|---:|:---:|---|
| `1` (`\psi_1`, wt `4`) | `-19.367804` (`u=0.0`) | **Yes** | **`-104.428444`** (`u=0.0`) | **Yes** | `8.2897e-07`, `5.4163e-09`, `3.1971e-11` |
| `2` (`\psi_2`, wt `8`) | `-6.464505` (`u=0.0`) | **Yes** | **`+9.408347`** (`u=0.4`) | **NO (`R5-GUARD-H2`)** | `5.1301e-05`, `5.2388e-07`, `4.5025e-09` |

- **`R5-GUARD-H2` (NEW Guardrail):** Both `\psi_1` and `\psi_2` are strongly log-concave (`L'' < 0` everywhere -> all-`n` degree-2 Jensen Turán `T_2(n) > 0` unconditionally via `GRH13`), and `\psi_1` ALSO obeys `L''''(u) \le -104.43 < 0` across `[0, 1.5]` (making the Csordas–Norfolk–Varga higher-degree shortcut viable for `k = 1`). However, **`k = 2` (`\psi_2`) violates `L''''(u) \le 0` near `u = 0.4` (`+9.4083 > 0`)**, pruning any attempt to prove `L'''' \le 0` uniformly for `k \ge 2`.

### 2.3 Universal Pure-Pulse Hecke `3-4-1` Nonnegativity (Works for ALL `k \ge 1`!)

Evaluated directly from the `7,854` pure-pulse Gaussian primaries (`N \le 10,000`) via the `-L'/L` log-derivative `3-4-1` sum:
$$\mathrm{Re}\!\left[-3\,\frac{\zeta_{\mathbb{Q}(i)}'}{\zeta_{\mathbb{Q}(i)}}(\sigma) - 4\,\frac{L'}{L}(\sigma + it, \psi_1) - \frac{L'}{L}(\sigma + 2it, \psi_2)\right] \ge 0.$$

| `\sigma` | `t` | `-3 (\zeta_{\mathbb{Q}(i)}'/\zeta_{\mathbb{Q}(i)})(\sigma)` | `-4 \mathrm{Re}(L'/L)(\sigma+it, \psi_1)` | `-\mathrm{Re}(L'/L)(\sigma+2it, \psi_2)` | Total `3-4-1` Sum |
|---:|---:|---:|---:|---:|---:|
| `1.15` | `0.000000` | `12.698834` | `-1.136539` | `+0.205062` | **`+11.767357`** |
| `1.15` | `2.000000` | `12.698834` | `-0.289086` | `-0.991809` | **`+11.417939`** |
| `1.15` | `4.117509` | `12.698834` | `+1.078974` | `+0.272374` | **`+14.050182`** |
| `1.15` | `7.535156` (`\gamma_1(\psi_1)`) | `12.698834` | `-3.359334` | `-0.685600` | **`+8.653901`** |
| `1.30` | `0.000000` | `7.253508` | `-1.025761` | `+0.192579` | **`+6.420326`** |
| `1.30` | `2.000000` | `7.253508` | `-0.260593` | `-0.747939` | **`+6.244977`** |
| `1.30` | `4.117509` | `7.253508` | `+0.994327` | `+0.208302` | **`+8.456137`** |
| `1.30` | `7.535156` (`\gamma_1(\psi_1)`) | `7.253508` | `-2.389891` | `-0.502889` | **`+4.360728`** |

- **Strategic Takeaway:** Because `3 + 4\cos(\phi) + \cos(2\phi) = 2(1+\cos\phi)^2 \ge 0` holds termwise on every pure-pulse Gaussian prime power regardless of `k`, the **all-`k` Hecke `3-4-1` non-vanishing on `\mathrm{Re}(s) = 1` + de la Vallée Poussin zero-free strip** completely bypasses `R5-GUARD-H1` and applies universally to **every `k \ge 1`**!

---

## Pillar 3 (`R5-C`): Legendre Conjecture — Short-Window `L^2/L^4` & Pure-Discrete `T_{z4}` Quadratic Shadow Floor

### 3.1 Direction L-A: Fejér Shell Fluctuations (`H = \lfloor\sqrt{S_0}\rfloor` Short-Window vs Dyadic `L^2/L^4`)

| `S_0` | `H = \lfloor\sqrt{S_0}\rfloor` | Short `L^2 / (S \log S)` | Dyadic `L^2 / (S \log S)` | Short Total `L^2 / (S+1/2)^2` | Dyadic Kurtosis `L^4 / (L^2)^2` | `\max |\Delta| / (S+1/2)` |
|---:|---:|---:|---:|---:|---:|---:|
| `250` | `15` | `0.433687` | `0.732080` | `0.143102` | `2.856614` | `0.182329` |
| `500` | `22` | `0.738358` | `0.814739` | `0.201496` | `3.156320` | `0.235013` |
| `1000` | `31` | `0.442365` | `0.818140` | `0.094634` | `3.119452` | `0.111323` |
| `1500` | `38` | `0.592970` | `0.613660` | `0.109785` | `3.075014` | `0.100771` |

- **Empirical signal:** Short-window total $L^2$ stays `9.5%–20.1%` of a single shell's `(S+1/2)^2` margin, `\max|\Delta|/(S+1/2)` shrinks to `0.1008` at `S_0 = 1500`, and dyadic kurtosis `L^4 / (L^2)^2` hugs the Gaussian benchmark `3.0` (`2.857–3.156`).
- **`R5-GUARD-L1` (Locked):** Despite strong empirical concentration, worst-case theoretical short-window $L^2$ preserves the uncertainty-principle coherent-bin invariant $H \cdot (S \log S) \cdot (S / H) = S^2 \log S$, so unconditional closure beyond `RH-GUARD-24` requires fourth-moment (`L^4`) or zero pair-correlation cancellation rather than pure $L^2$ shortening.

### 3.2 Direction L-B: Pure-Discrete `T_{z4}` Quadratic Shadow Floor (`99.3%–100.0%` Capture!)

On the fourth-root carrier $T_{z_4} = \{n \in (S^2, (S+1)^2) : \mathrm{LPF}(n) > z_4 = \lfloor\sqrt{S}\rfloor\}$ (strictly subordinate to the **Square Cutoff $q \le S$**!), every $n \in T_{z_4}$ satisfies $(z_4 + 1)^4 > (S+1)^2 - 1$, forcing $k(n) = \#\{p \in (z_4, S] : p \mid n\} \in \{0, 1, 2, 3\}$ and $m(n) = 1 - k(n) \in \{-2, -1, 0, 1\}$. Because the quadratic `ShellShadowMoments` polynomial $\frac{m(m+2)}{3} = 1 - k + \frac{2}{3}\binom{k}{2}$ evaluates to `1` at `k = 0` (prime), `0` at `k = 1` (semiprime), `-1/3 <= 0` at `k = 2`, and **exact `0` at `k = 3` (triples)**, it **annihilates the triple-overlap overcount** that made naive linear+pair inclusion-exclusion overshoot (`bipartite_plus_midmid_slack < 0`):

$$\pi\bigl((S^2, (S+1)^2)\bigr) \;\ge\; \left\lceil \frac{H_2(T_{z_4}) + 2 H_1(T_{z_4})}{3} \right\rceil = \left\lceil |T_{z_4}| - S_1(T_{z_4}) + \frac{2}{3} E_{\mathrm{pairs}}(T_{z_4}) \right\rceil.$$

| `S` | `z_4` | `|T_{z_4}|` | `\pi_{\mathrm{shell}}` | `max_hits` | `quad_shadow_floor` | Capture Ratio | Linear+Pair Slack (`-#triples`) | Distinct Odd Pven Owners | Top-3 Odd Pven Owners (`3, 5, 7`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `100` | `10` | `46` | `23` | `3` | **`23`** | **`100.00%`** | `-3` | `17` | `(3, 33), (5, 13), (7, 8)` |
| `316` | `17` | `114` | `51` | `3` | **`51`** | **`100.00%`** | `-3` | `42` | `(3, 105), (5, 42), (7, 24)` |
| `1000` | `31` | `309` | `152` | `3` | **`151`** | **`99.34%`** | `-6` | `94` | `(3, 333), (5, 133), (7, 76)` |
| `1500` | `38` | `441` | `187` | `3` | **`186`** | **`99.47%`** | `-13` | `136` | `(3, 500), (5, 200), (7, 115)` |

- **Exact Pven Conservation Verified:** Across all 4 shells, `odd_primes_in_shell + sum(odd_pven_counts.values()) == S` identically (zero dropped composites, exact disjoint Pven owner partition on odd physical slots).

---

## Pillar 4 (`R5-D`): Twin Primes (`Korial-2`, `TP-GUARD-03`, `GRH61a` `1/42` DH) & Native `OMCComputeReview` Transfers

### 4.1 Direction T-A: Zero-Leak `Korial-2` Twin Wings `[q, q^2)` & Cyclic Burau Energy Floor

| `q` | `6k` Span | Zero-Leak Twins | Max Desert (`6k` slots) | `desert / q` | Jacobsthal Headroom (`span / desert`) | Cyclic Burau `E_{\mathrm{quad}}` | CS Floor `\lceil \mathrm{span}^2 / E_{\mathrm{quad}} \rceil` | CS Tightness |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `13` | `25` | `9` | `4` | `0.3077` | `6.25×` | `85` | `8` | `88.89%` |
| `29` | `134` | `28` | `24` | `0.8276` | `5.58×` | `1,252` | `15` | `53.57%` |
| `53` | `458` | `74` | `27` | `0.5094` | `16.96×` | `5,192` | `41` | `55.41%` |
| `101` | `1,682` | `201` | `34` | `0.3366` | `49.47×` | `24,022` | `118` | `58.71%` |
| `199` | `6,566` | `574` | `82` | `0.4121` | `80.07×` | `132,726` | `325` | `56.62%` |
| `317` | `16,694` | `1,207` | `104` | `0.3281` | **`160.52×`** | `410,832` | `679` | `56.26%` |

- **`TP-GUARD-03` Extension Check (Honest Negative Finding):** Across `20` tested finite sub-window extensions inside `[k_lo, k_hi]`, right-only extensions showed **`6 / 20`** density reversals and symmetric two-sided extensions showed **`13 / 20`** density reversals — confirming `TP-GUARD-03` is a genuine finite-window fluctuation that is **not** cured by symmetrizing a single scale.

### 4.2 Direction T-B: `GRH61a` (`c_{\mathrm{DH}} = 1/42`) Repulsion Calibration for Heath-Brown Siegel-Zero -> Twin Bridge

| `\log_{10} Q` | Siegel Defect `\varepsilon` | `c_{\mathrm{DH}} \log(1/\varepsilon)` (`\times \log Q` strip width) | Repelled `\sigma`-Drop |
|---:|---:|---:|---:|
| `6` | `1e-6` / `1e-18` / `1e-42` | `0.3289` / `0.9868` / `2.3026` | `0.0238` / `0.0714` / `0.1667` |
| `12` | `1e-6` / `1e-18` / `1e-42` | `0.3289` / `0.9868` / `2.3026` | `0.0119` / `0.0357` / `0.0833` |
| `24` | `1e-6` / `1e-18` / `1e-42` | `0.3289` / `0.9868` / `2.3026` | `0.0060` / `0.0179` / `0.0417` |

- Because `GRH61a` is already proved unconditionally in EFT (`c_DH = 1/42`), wiring a conditional **Siegel-zero -> Twin Primes (Heath-Brown 1983)** reduction in Lean creates a formal **GRH-vs-Twin dichotomy bridge** linking both research tracks.

### 4.3 Native `OMCComputeReview` Transfer Checks (Zero `ES_Zeros` Imports)

- **Shared `FPSKRowClock` cache:** `4/4` Gaussian clocks (`1+2i, 2+i, 3+2i, 2+3i`) matched `from_divisor == from_pulse_scan`.
- **Unified Eisenstein column-lattice clock `(c_step, h_per, advance)`:** **`450 / 450`** pointwise pulse comparisons matched across `(2,1), (3,1), (3,2), (4,1)` on `y ∈ {-2, -1, 0, 1, 2}`.
- **`D = 23` HNF ideal basis direct-ready:** `p = 2` splits into `[[2, 0, 1], [2, 1, 1]]` matching the same `(h, 0), (b, c)` column-lattice representation.
- **General signed mirror borrow `b = [r_x > r_E]`:** **`10,065 / 10,065`** signed `(E, d, x)` triples matched `divmod(E - x, d)` identically, including Astra's witness `(E=30, d=7, x=1) -> (4, 1)`.

---

## Fine-Tuned Run-5 Lean Lane Recommendations (Ready for `Run5_Teamwork_Prompt.md` After Run 4 Lands)

1. **Lane 1 (`D1` — Priority #1, Locked): Wall #1 `ContourResidueShiftContract` Discharge**
   - `R5-A` confirms super-exponential horizontal cap extinction (`6.78e-196` at `T=30`) + exact finite-rectangle Cauchy shift (`3.94e-31` on `\Lambda_4`, exact `30`-digit closure on `\xi_0`).
   - Formalize the 2-stage Cauchy rectangle shift + `GRH24`/`GRH32` polynomial-height cap killer to discharge `ContourResidueShiftContract` across all 6 Weil/Positivity modules!
2. **Lane 2 (`H1` — Hecke All-`k` `3-4-1` + `k=1,2` Turán, Honoring `R5-GUARD-H1/H2`):**
   - **Pivot cleanly based on `R5-B`:** Formalize the **universal all-`k` pure-pulse Hecke `3-4-1` non-vanishing on `\mathrm{Re}(s) = 1` + de la Vallée Poussin zero-free strip** (works for **all `k \ge 1`**, immune to `R5-GUARD-H1`), PLUS `k = 1` (`\psi_1`) log-concavity & `L'''' \le 0` (`max = -104.43`) and `k = 2` (`\psi_2`) log-concavity (`L'' \le -6.46`, degree-2 all-`n` Turán) without falsely claiming `L'''' \le 0` for `k = 2` (`R5-GUARD-H2`) or pointwise `\theta_{4k} > 0` for `k \ge 3` (`R5-GUARD-H1`).
3. **Lane 3 (`L1` — Pure-Discrete Legendre `T_{z4}` Quadratic Shadow Floor & Odd Pven-Burau + Piggybacked Goldbach `#128`):**
   - `R5-C` uncovered a **100% `ℕ`/`ℤ`-safe all-`S` theorem** under Square Cutoff $q \le S$: $\pi((S^2,(S+1)^2)) \ge \lceil |T_{z_4}| - S_1(T_{z_4}) + \frac{2}{3} E_{\mathrm{pairs}}(T_{z_4}) \rceil$, which annihilates $m=-2$ triples and captures `99.34%–100.00%` of primes on Legendre shells (while piggybacking Goldbach `#128` reflected square shells via the general signed mirror borrow `b = [r_x > r_E]`).
   - Keep `R5-GUARD-L1` logged so we do **not** waste Lean effort on pure short-window $L^2$ alone without an $L^4$ / pair-correlation lever.
4. **Lane 4 (`T1` — Twin `Korial-2` Pven-Burau Energy + Native Column-Lattice `FPSKRowClock` + Signed Mirror Borrow + `GRH61a` -> Heath-Brown Dichotomy):**
   - Formalize the unified column-lattice `(c_step, h_per, advance)` row clock (`Gaussian` / `Eisenstein` / `D=23` HNF) + general signed mirror borrow `(Q_E - Q_x - b, r_E - r_x + d*b)` **natively inside EFT** (`0` `ES_Zeros` imports!), wire Pven-labeled cyclic Burau energy on `Korial-2` zero-leak Twin wings (avoiding single-scale symmetric monotonicity per `TP-GUARD-03`), and lift `GRH61a`'s proved `1/42` Deuring–Heilbronn repulsion into the conditional Siegel-zero -> Twin Primes dichotomy bridge!
