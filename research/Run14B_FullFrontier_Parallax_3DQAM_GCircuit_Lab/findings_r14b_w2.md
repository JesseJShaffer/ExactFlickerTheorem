# Run 14B Worker W2 (`R14B-W2`) Scientific Findings — ERH `C2` (2D Complex Lattice Theta Downward Jensen Induction) & `C3` (Dual `#085` Crescent Euler-Tail Bisection)

- **Worker / Phase:** `R14B-W2` (`Phase B` — Full Frontier Empirical Bisection Lab)
- **Script:** `probe_r14b_w2_erh_c2_2dtheta_jensen_and_c3_dual_crescent.py`
- **Receipt:** `receipt_r14b_w2.json` (`all_checks_ok: true`, `252,078` positive integer `native_operator_receipts`, deterministic canonical `"results"` SHA-256 `7d07d4f2701c44d4f057f95a37314e501df133e7a3e406d02d5f8fa87c2fa36a`)
- **Aligned Lean 4.36 Bridges (read-only):**
  - `RiemannHypothesis/Research/PhysicalThetaJensenEquivalenceBridge.lean`
  - `RiemannHypothesis/Research/JensenWedgeExactMuCutoffAndGuard43Bridge.lean`
  - `RiemannHypothesis/Research/DualCrescentFlickerBeltramiAndEulerBallBridge.lean` (`14A-M1`)
- **Scientific Scope Note:** All numerical verifications below are finite-degree (`d ≤ 32`) / finite-height (`t ≤ 2000`, `P_cut_max = 50,000`) empirical bisection findings at `50`–`72`-dps precision. They measure exact algebraic/analytic scaling laws and structural obstructions for the open Stage-10 `C2` and `C3` walls without overclaiming unconditional RH/GRH/ERH closure or stamping defeatist closure-impossibility claims.

---

## 0. Pure-EFT Native Operator Carrier (`#016`/`#020` Pulses + `#013` Wave-Shear on `A = 720`)

All arithmetic carriers were constructed without flat marking sieves, flat `lpf`/`spf` tables, or built-in/Euclidean GCD loops:

- **Master Factorial Anchor `A = 720 = 6!` (`wave0_coprime_slots = 192`):** Generated via exact `#016`/`#020` division-difference pulses `b_pulse_z(q, r) = (r // q) - ((r - 1) // q)` for `q ∈ {2, 3, 5}`.
- **Square Cutoff Prime Carrier (`P_cut_max = 50,000`, `q ≤ 223`, `48` small owner primes):** Produced all **`5,133` primes** up to `49,999` via Wave-0-to-Wave-`t` transport on `A = 720`, checking `70` `tdm_endpoint_pulse` wave intervals, `8,203` composite first-owner hits, and **`13,332` live `#013` `(t_wave, r_slot, u_cof, rem)` transport identities** (`assert A * t_wave + r_slot == d * u_cof + rem`), totaling **`228,701` `b_pulse_z` calls**.
- **Exact 2D Lattice Norm Multiplicities (`1 ≤ n ≤ 90`):** Direct integer-lattice enumeration of Gaussian `r_2(n) = #{(a,b) ∈ ℤ² : a² + b² = n}` (`40` nonzero norms) and Eisenstein `r_3(n) = #{(a,b) ∈ ℤ² : a² - a b + b² = n}` (`32` nonzero norms), cross-verified across all `90` integers (`180` checks) against Jacobi's exact divisor formulas `4 ∑_{d | n} χ_{-4}(d)` and `6 ∑_{d | n} χ_{-3}(d)` using pure `b_pulse_z(d, n)`.

---

## 1. Section A (`C2`) — Non-Fixed-`R` Downward Jensen Induction on 2D Complex Lattice Theta Kernels

### 1.1 Unified Spectral Transform & `72`-dps Mellin–Cosh Verification (`R14-POS-C2a`)

All 5 families are aligned on the **exact same spectral coordinate** $s = 1/2 + w$ via
$$F_f(w^2) = \int_0^\infty \Phi_f(u)\,\cosh(w u)\,du = \sum_{k=0}^\infty \frac{\gamma_k}{k!}(w^2)^k, \qquad \gamma_k = \frac{k!}{(2k)!} M_{2k}, \qquad M_m = \int_0^\infty u^m \Phi_f(u)\,du,$$
so critical-line zeros $s = 1/2 + i T$ map universally to negative real points $w^2 = -T^2 < 0$:
- **1D reference families (`t = e^{2u}`, degree-1 $\Theta(1/t) = t^{1/2}\Theta(t)$):** `xi` (`polyaKernelPhi`), `chi4` (`charPolyaKernel 4 chi4Z .odd1`), and `chi12` (`charPolyaKernel 12 chi12Z .even0`).
- **2D complex lattice Dedekind families (`t = e^u`, degree-2 $\Theta_K(1/t) = t\,\Theta_K(t)$):**
  - `zeta_Qi` ($\zeta_{\mathbb{Q}(i)}(s) = \zeta(s) L(s, \chi_{-4})$, $|d_K| = 4$, $w_K = 4$, $c_{a,b} = \pi(a^2 + b^2) \ge \pi > 2$):
    $$K_{\mathbb{Q}(i)}(u) = \frac{2}{4}\, e^{u/2} \sum_{n \ge 1} r_2(n)\, x_n (x_n - 2)\, e^{-x_n}, \qquad x_n = \pi n e^u.$$
  - `zeta_Qw` ($\zeta_{\mathbb{Q}(\omega)}(s) = \zeta(s) L(s, \chi_{-3})$, $|d_K| = 3$, $w_K = 6$, $c_{a,b} = \frac{2\pi}{\sqrt{3}}(a^2 - ab + b^2) \ge 3.6276 > 2$):
    $$K_{\mathbb{Q}(\omega)}(u) = \frac{2}{6}\, e^{u/2} \sum_{n \ge 1} r_3(n)\, x_n (x_n - 2)\, e^{-x_n}, \qquad x_n = \frac{2\pi}{\sqrt{3}} n e^u.$$

Using an `11`-panel composite Gauss–Legendre quadrature on `[0, 6.2]` (`1,056` nodes at `72`-dps, cross-checked against `2,112` nodes on both $M_0$ and $M_{200}$):

| Family | Scale | Lowest Zero $T_1$ | Chasse Ceiling (`RH-GUARD-43`) | $K(0)$ | Min $-(\log K)''$ on $[0.1, 2.5]$ | Evenness Err $G_K(-u)=G_K(u)$ | Max Mellin Rel Err ($w \in \{0,\frac14,\frac12,1,2i\}$) | Quad Err $M_{200}$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `xi` | $t=e^{2u}$ | `14.1347` | `200.29` | `1.78679` | `19.4359` | — | `7.04e-73` | `1.34e-72` |
| `chi4` | $t=e^{2u}$ | `6.0209` | `36.75` | `1.81354` | `4.1236` | — | `6.37e-73` | `4.64e-73` |
| `chi12` | $t=e^{2u}$ | `3.8046` | `14.98` | `3.07290` | `1.3745` | — | `1.27e-72` | `6.10e-73` |
| `zeta_Qi` | $t=e^u$ | `6.0209` | `36.75` | `0.41154` | `3.9218` | `1.19e-73` | `1.43e-72` | `1.18e-68` |
| `zeta_Qw` | $t=e^u$ | `8.0397` | `65.14` | `0.31768` | `5.6212` | `3.44e-73` | `5.41e-73` | `7.83e-73` |

All 5 families verify their exact Mellin–cosh generating identities to **`< 1.5e-72`** (far stricter than the `1e-45` threshold), and all 5 kernels are strictly positive and strictly log-concave on the sampled domain.

### 1.2 Exact `μ_n`-Compressed Kim–Lee Cutoffs `n_*(d)` (`R14-GUARD-C2b`)

Matching `JensenWedgeExactMuCutoffAndGuard43Bridge.lean` (`exactMu_kimLeeRadius_compression_and_d64_witness`), the exact Kim–Lee IBP moment ratio is $\mu_n^{\mathrm{int}} = M_{2n+1}/M_{2n}$ (strictly bounded above by the $\gamma$-derived RMS ratio $\mu_n^{\mathrm{rms}} = \sqrt{2(2n+1)\gamma_{n+1}/\gamma_n} = \sqrt{M_{2n+2}/M_{2n}}$, whereas the raw Taylor ratio $\gamma_{n+1}/\gamma_n = M_{2n+2}/(2(2n+1)M_{2n})$ is smaller by $2(2n+1)$). For `xi`, we recover the Lean witness verbatim: $\mu_{15}^{\mathrm{int}} = 0.897467 < 9/10$ and $n_*(64) = 15$ (`< 296 = kimLeeShiftCutoff 64`).

| Family | $\mu_0^{\mathrm{int}}$ | $\mu_{15}^{\mathrm{int}}$ | $\mu_{32}^{\mathrm{int}}$ | $n_*(5)$ | $n_*(8)$ | $n_*(12)$ | $n_*(16)$ | $n_*(24)$ | $n_*(32)$ | $n_*(64)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `xi` | `0.17323` | `0.89747` | `1.13343` | `3` | `4` | `5` | `6` | `8` | `10` | `15` |
| `chi4` | `0.32307` | `1.34717` | `1.62267` | `5` | `7` | `9` | `11` | `14` | `17` | `26` |
| `chi12` | `0.47663` | `1.74260` | `2.04266` | `8` | `10` | `12` | `15` | `19` | `22` | `34` |
| `zeta_Qi` | `0.36404` | `1.80470` | `2.27308` | `7` | `10` | `13` | `15` | `20` | `25` | `39` |
| `zeta_Qw` | `0.32145` | `1.70924` | `2.17178` | `7` | `9` | `12` | `14` | `19` | `23` | `37` |

**Honest Structural Finding (`R14-GUARD-C2b`):** Passing from 1D theta kernels (`t = e^{2u}`) to 2D complex lattice Dedekind theta kernels (`t = e^u`) halves the double-exponential decay exponent in `u`, nearly doubling $\mu_n^{\mathrm{int}}$ relative to `xi` (`1.8047` / `1.7092` vs `0.8975` at $n = 15$). As a result, the finite downward wedge $0 \le n \le n_*(d)$ is **wider in shift count** for the 2D lattice kernels (`n_*(32) = 25` for `ζ_{ℚ(i)}`, `23` for `ζ_{ℚ(ω)}`) than for ALL three 1D reference families (`10` for `ξ`, `17` for `χ_{-4}`, `22` for `χ_{+12}`).

### 1.3 Downward Rolle Induction (`n = n_*(d) → 0`) & Exact `62`-dps Bezoutiant Margins (`R14-POS-C2b`, `R14-GUARD-C2a`)

Starting from the exact `d = 1` linear root (`jensenPoly_deg1_exact_root`: $r_1 = -\gamma_{S-1}/\gamma_S$) and climbing each diagonal $S = d + n + 1$ via `jensenPoly_derivative_eq_mul_shift`, all **`389` `(family, d, n)` pairs** (`7,567` roots polished at `62`-dps to residual `< 1e-48`) passed **100% strict hyperbolicity** across every metric:
- **Exact Rolle sign alternation:** For ascending roots $r_1 < r_2 < \dots < r_d < 0$ of $J^{d, n+1}$, $(-1)^{d+1-j} J^{d+1, n}(r_j) > 0$ for all $1 \le j \le d$ (note: at $j = d$ closest to $0$, $J^{d+1, n}(r_d) < 0$ so $(-1)^1 J^{d+1, n}(r_d) > 0$).
- **Raw diag-normalized Bezoutiant $D^{-1/2} B(J^{d+1, n}, J^{d, n+1}) D^{-1/2}$:** Strictly positive-definite via `62`-dps $LDL^T$ (`min_piv > 0` for all `389/389` slices).
- **Hermite-centered diag-normalized Bezoutiant $D^{-1/2} B_{\mathrm{cent}}(J^{d+1, n}, J^{d, n+1}) D^{-1/2}$:** Shifted to the exact mean root $x_0 = -\gamma_{n+d}/\gamma_{n+d+1}$ (removing trivial negative-axis monomial Vandermonde conditioning while preserving congruence signature), strictly positive-definite via `62`-dps `mp.eigsy` ($\lambda_{\min} > 0$ for all `389/389` slices).

**Head-to-Head Comparison at `n = 0` Across `d ∈ {5, 12, 16, 32}` (Exceeding `RH-GUARD-43`'s `d = 14` (`14.98`) Ceiling for `χ_{+12}`):**

| Family | `d=5` `bez_lmin` | `d=16` `bez_lmin` | `d=32` `bez_lmin` | `d=32` `raw_piv` | `d=32` `min_rolle_m0` | `d=32` `min_rolle_norm` | `d=32` `bez` `n0/n*` | `log10(bez)` Slope / deg | `log10(rolle_norm)` Slope / deg |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `zeta_Qw` | `3.653e-2` | `4.242e-8` | **`3.226e-18`** | `4.564e-31` | `2.937e-10` | `1.145e-23` | `0.2106` | **`-0.5988`** | `-0.6668` |
| `zeta_Qi` | `4.438e-2` | `3.535e-8` | **`1.918e-18`** | `1.637e-30` | `1.523e-9` | `2.731e-23` | `0.1572` | `-0.6119` | `-0.6601` |
| `xi` | `3.692e-2` | `3.302e-8` | `1.811e-18` | `1.275e-30` | `8.427e-10` | `2.277e-23` | `0.4024` | `-0.6081` | `-0.6598` |
| `chi4` | `2.347e-2` | `2.479e-9` | `8.508e-21` | `1.487e-27` | `1.022e-6` | `2.465e-21` | `0.0301` | `-0.6866` | `-0.6101` |
| `chi12` | `1.490e-2` | `4.106e-10` | `2.446e-22` | `4.289e-26` | `2.770e-5` | `2.404e-20` | `0.00273` | `-0.7363` | `-0.5847` |

**Key Direct Ratios at `d = 32, n = 0` (`R14-POS-C2b` vs. `R14-GUARD-C2a`):**
- **Intrinsic Hermite-Centered Bezoutiant Widening (`R14-POS-C2b`):**
  - `zeta_Qi / chi4` = **`225.43×`** wider (despite sharing the exact same lowest zero $T_1 \approx 6.0209$!).
  - `zeta_Qi / chi12` = **`7,842.69×`** wider.
  - `zeta_Qi / xi` = **`1.0589×`** wider, and `zeta_Qw / xi` = **`1.7808×`** wider!
  - Thus replacing a 1D signed Dirichlet kernel with a **100% term-by-term strictly positive 2D complex lattice Dedekind kernel** dramatically improves intrinsic Hermite-centered Bezoutiant spectral conditioning (pulling the high-degree decay slope from `-0.687`/`-0.736` decades/deg up to `-0.612`/`-0.599`, matching or beating Riemann `xi`'s `-0.608`).
- **Basis-Inversion & Exponential Decay Obstruction (`R14-GUARD-C2a`):**
  - On **unshifted negative-axis monomial Rolle norms**, the ranking **inverts** (`zeta_Qi / chi4 = 0.01108` for `min_rolle_norm` and `0.001491` for `min_rolle_m0`; `zeta_Qi / chi12 = 0.001136` and `5.498e-5`) because tighter Hermite clustering amplifies binomial cancellation $\sum \binom{d+1}{k} \gamma_{n+k} |r_j|^k$ on $x < 0$.
  - Stepping **downward** `n = n_*(d) → 0` **increases** `min_rolle_norm` monotonically for all 5 families (`32.6×` for `xi`, `536.7×` for `chi4`, `3,486.7×` for `chi12`, `2,095.7×` for `zeta_Qi`, `1,019.2×` for `zeta_Qw` at `d = 32`), whereas the intrinsic **Hermite-centered Bezoutiant $\lambda_{\min}$ decreases monotonically downward** for all 5 families at `d ≥ 16`, attaining its wedge minimum at **`n = 0`** (`n0/n*` at `d = 32`: `0.4024` for `xi`, `0.2106` for `zeta_Qw`, `0.1572` for `zeta_Qi`, `0.03014` for `chi4`, `0.002732` for `chi12`).
  - Even for `zeta_Qw` (best slope `-0.5988` decades/deg), $\lambda_{\min}(B_{\mathrm{cent}})$ still decays **exponentially in `d`** (`~10^{-0.60 d}`), dropping below float64 machine precision (`2.2e-16`) by `d = 28..32` (`raw_piv ~ 10^{-30}`–`10^{-31}`). High-precision (`≥ 60`-dps) arithmetic is mandatory for numerical certification at `d ≥ 24`, and any all-`d` symbolic downward induction cannot rely on a $d$-uniform positive lower bound in raw or centered Bezoutiant coordinates.

---

## 2. Section B (`C3`) — Dual `#085` Crescent `B_min(t, σ)` Tail Bisection & `k = 1` vs. `k ≥ 2` Separation

### 2.1 `14A-M1` Exact `Fraction` Identities & `50`-dps Closed Forms (`R14-POS-C3a`)

All `14A-M1` (`DualCrescentFlickerBeltramiAndEulerBallBridge.lean`) identities were verified with zero floating-point approximation:
- `flickerCompress(N) == 1 - 1 / (N + 1)` verified identically for all `0 ≤ N ≤ 100` (`101` exact `Fraction` assertions).
- `flickerParallax(r1, r2) == 1 / (1 + r1) - 1 / (1 + r2)` and `(0, 1)` positivity for `r1 < r2` verified across `324` rational pairs.
- **Newtonian `1/k` Dual `#085` Crescent Exponent Pencil (`u085_newtonian_exponent_pencil`):**
  - Critical-line exact circle `‖u085(k * (1/2 + i t)) - (1 - 1/k)‖² == 1/k²` verified in exact `Fraction` across `35` `(k, t)` pairs (`k ∈ {1,2,3,4,5,10,16}`).
  - Open-strip strict containment `u085(s) ∈ C_{#085}`, `‖u085(k s) - (1 - 1/k)‖ < 1/k`, and `‖u085(k s) - 1/2‖ < 1/2` (`k ≥ 2`) verified across `120` exact `Fraction` checks AND `840` `50`-dps `mpmath` checks across all `168` canonical sweep points.
- **`50`-dps Closed-Form Sanity Checks:** `L(1, χ_{-4}) = π/4` (`err = 1.34e-51`), `L(2, χ_{-4}) = G` (`err = 0.0`), `L(1, χ_{-3}) = π/(3√3)` (`err = 0.0`), `L(1, χ_{+12}) = ln(2+√3)/√3` (`err = 0.0`).

### 2.2 Canonical `168`-Point Sweep (`σ ∈ {0.99, 0.98, 0.95, 0.90}`, `t ≤ 2000`, `P_cut_max = 50,000`)

Targeted near-resonance peaks maximizing $\mathrm{Re} \sum_{p \le 19} \chi(p) p^{-it}$ on `(0, 2000]` (deterministic grid + golden-section refinement, separation $\ge 50$):
- **`χ_{-4}` (`max = 7.0`):** `t = 585.654260` (`6.2279`, `89.0%`), `t = 1335.016096` (`6.5622`, `93.7%`), `t = 1780.735194` (`6.0388`, `86.3%`).
- **`χ_{-3}` (`max = 7.0`):** `t = 548.727091` (`6.2265`, `88.9%`), `t = 810.727496` (`5.8588`, `83.7%`), `t = 1673.019440` (`6.3107`, `90.2%`).
- **`χ_{+12}` (`max = 6.0`):** `t = 673.318693` (`5.3422`, `89.0%`), `t = 786.272641` (`5.6462`, `94.1%`), `t = 1812.952505` (`5.2020`, `86.7%`).

Across all **`168` `(χ, σ, t)` points** (every single boundary `B_min` and preceding prime cross-verified in `50`-dps `mpmath`, `max_abs_diff = 3.377e-13`):

| Strip `σ` (`η = 1 - σ`) | Cleared `Re > 0` | Cleared `‖L_{>B}-1‖ < 1` | Max `B_min_re_pos` | Max `B_min_unit_ball` | Re-Exits (`Re` / `Ball`) | Max `|S_{≥2}(100)|` | Median `|S_{≥2}|/|S_1|` at `B=100` | Max `B_min / log(1+t)` | Max `B_min / (log(1+t))²` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.99` (`1/100`) | `42/42` | `42/42` | `1` | `3` | `0 / 0` | `0.000755` | `0.00606` | `0.4706` | `0.0738` |
| `0.98` (`1/50`) | `42/42` | `42/42` | `1` | `3` | `0 / 0` | `0.000835` | `0.00637` | `0.4706` | `0.0738` |
| `0.95` (`1/20`) | `42/42` | `42/42` | `1` | `5` | `0 / 0` | `0.001130` | `0.00724` | `0.6664` | `0.0888` |
| `0.90` (`1/10`) | `42/42` | `42/42` | `1` | `5` | `0 / 0` | `0.001871` | `0.00946` | `0.7676` | `0.1178` |

**Interpretation (`R14-POS-C3a`):** On the near-1 strip `σ ∈ [0.90, 0.99]` up to `t = 2000`, ALL `132` base-height points already satisfy `Re(L) > 0` and `‖L - 1‖ < 1` at `B = 1`. Constructive `Re`-resonance peaks push `|L(0.90 + it)|` up to `3.630` (`χ_{-3}`), `2.907` (`χ_{-4}`), and `2.205` (`χ_{+12}`), breaking out of the unit ball at `B = 1` — yet peeling strictly the smallest `1–3` active primes (`B_min = 2` for `χ_{-3}`, `3..5` for `χ_{-4}`, `5` for `χ_{+12}`) immediately restores `‖L_{>B} - 1‖ < 1` with **zero re-exits** all the way to `P_cut_max = 50,000` (where `‖L_{>50000} - 1‖ ≤ 0.00523`).

### 2.3 Exact `k = 1` Linear Prime Tail `S_1(B)` vs. `k ≥ 2` Newtonian `1/k` Tail `S_{≥2}(B)` (`R14-POS-C3b`)

Using the exact Möbius inversion identity for quadratic characters ($\chi^2 = \chi_0$ principal, $\chi^3 = \chi$),
$$S_{\ge 2}(B; s, \chi) = \sum_{k \ge 2} \frac{1}{k} \sum_{p > B} \chi(p)^k p^{-k s} = -\sum_{m=2}^\infty \frac{\mu(m)}{m} \log L_{>B}(m s, \chi^m), \qquad S_1(B; s, \chi) = \log L_{>B}(s, \chi) - S_{\ge 2}(B; s, \chi),$$
verified across **`72` `50`-dps Möbius checkpoints** against direct prime-power summation over `100 < p ≤ 50,000` (`max_abs_diff = 5.991e-6`, strictly inside the analytic $>50,000$ tail bound):
- Because `k ≥ 2` powers map strictly into `newtonianDisk085 k` and `‖u - 1/2‖ < 1/2` (`2σ > 1` absolute convergence), `|S_{≥2}(100)|` is uniformly **`≤ 0.00187`** on `σ ≥ 0.90` (accounting for a median of only **`0.61%–0.95%`** of `|S_1(100)|`) and remains **`≤ 0.01296`** (`~1.3%`) even when `σ` drops all the way to **`0.55`**!
- Consequently, the entire height- and strip-dependent Euler-tail oscillation is governed strictly by the **`k = 1` linear prime channel `S_1(B)`** living in the open `#085` crescent $C_{\#085}$.

### 2.4 Deep-Strip & Imaginary-Phase Resonance Stress Bisection (`R14-GUARD-C3a`, `R14-GUARD-C3b`)

To test honestly where `Re(L) ≤ 0` and late unit-ball re-exits actually ignite (avoiding a false "fixed small `B` clears the whole strip" extrapolation from `σ ≥ 0.90`), we swept `24` stress points across `σ ∈ {0.90, 0.75, 0.60, 0.55}` at `t = 2000.0` plus each character's peak **imaginary-phase resonance** maximizing $|\mathrm{Im}\sum_{p \le 19} \chi(p) p^{-it}|$ (`χ_{-4}`: `t = 1334.35`, `6.719/7`; `χ_{-3}`: `t = 1673.65`, `6.395/7`; `χ_{+12}`: `t = 785.65`, `5.644/6`):

| Char | `σ` | Height Kind (`t`) | `L(s, χ)` | `B_re` (1st / Perm) | `B_ub` (1st / Perm, `π`, `rx`) | `‖L_{>50k}-1‖` | `|S_{≥2}(100)|` | `si-log` | `si-Plog` | Parallax |
|---|---:|---|---|---|---|---:|---:|---:|---:|---:|
| `chi_m4` | `0.90` | `im_res` (`1334.35`) | `+0.469 + 0.971i` | `1 / 1` | `3 / 3` (`π=2, rx=0`) | `0.0051` | `0.00038` | `0.5809` | `0.6667` | `+0.0857` |
| `chi_m4` | `0.60` | `im_res` (`1334.35`) | **`-0.616 + 0.881i`** | **`5 / 5`** | `7 / 7` (`π=4, rx=0`) | `0.2268` | `0.00752` | `0.6753` | `0.8000` | `+0.1247` |
| `chi_m4` | `0.55` | `im_res` (`1334.35`) | **`-0.909 + 0.696i`** | **`5 / 5`** | `11 / 11` (`π=5, rx=0`) | **`0.4598`** | `0.01274` | `0.7130` | `0.8333` | `+0.1203` |
| `chi_p12` | `0.75` | `im_res` (`785.65`) | `+0.426 + 1.255i` | `1 / 1` | `7 / 7` (`π=4, rx=0`) | `0.0015` | `0.00145` | `0.6753` | `0.8000` | `+0.1247` |
| `chi_p12` | `0.60` | `im_res` (`785.65`) | **`-0.307 + 1.714i`** | **`5 / 5`** | `17 / 17` (`π=7, rx=0`) | `0.0326` | `0.00509` | `0.7430` | `0.8750` | `+0.1320` |
| `chi_p12` | `0.55` | `im_res` (`785.65`) | **`-0.720 + 1.868i`** | **`5 / 5`** | **`23 / 53` (`π=16, rx=3`)** | `0.0719` | `0.00743` | `0.7996` | `0.9412` | **`+0.1416`** |
| `chi_p12` | `0.55` | `base_2000` (`2000.0`) | `+0.854 + 0.141i` | `1 / 1` | **`1 / 769` (`π=136, rx=4`)** | **`0.3963`** | `0.01296` | `0.8692` | `0.9927` | `+0.1235` |

**Two Honest Guardrails Extracted (`R14-GUARD-C3a`, `R14-GUARD-C3b`):**
1. **`R14-GUARD-C3a` (Empirical `σ`-Bisection & Late Re-Exit Onset):** While `σ ∈ [0.90, 0.99]` up to `t = 2000` is completely benign (`B_min ≤ 5`, `0` re-exits), descending toward the critical line exposes a sharp phase transition: (i) **`Re(L) < 0`** ignites by `σ = 0.60` under imaginary-phase resonance (`chi_m4` and `chi_p12`), requiring `B_min_re_pos = 5`; (ii) by `σ = 0.55`, `‖L_{>50000} - 1‖` swells `~100×` to `0.395–0.460`, and **late unit-ball re-exits ignite** (`chi_p12` at `t = 2000.0` clears `‖L - 1‖ < 1` at `B = 1` yet exits **`4` times** before stabilizing permanently at **`B = 769`** (`π(769) = 136`); `chi_p12` at `t = 785.65` enters at `B = 23`, exits **`3` times**, and stabilizes at `B = 53`). Meanwhile `|S_{≥2}(100)|` stays `≤ 0.0130`, confirming that **all late re-exits and near-`1/2` tail growth are 100% `k = 1` linear prime-tail (`S_1`) phenomena**.
2. **`R14-GUARD-C3b` (`flickerCompress` `si-log` vs. `si-Plog` Parallax Sign Flip & Asymptotic Decay):** Defining `si_log(B) = flickerCompress(log(1 + B))` and `si_Plog(B) = flickerCompress(π(B))`, the parallax `si_Plog(B) - si_log(B) = 1/(1 + log(1 + B)) - 1/(1 + π(B))` is **negative** for `B ∈ {1, 2}` (`-0.4094` at `B = 1`, `-0.0235` at `B = 2` since `π(2) = 1 < ln 3 = 1.0986`), crosses strictly **positive** for all `B ≥ 3` (`+0.0857` at `B = 3`, `+0.1082` at `B = 5`, peaking near `+0.1416` at `B = 53`), and then decreases monotonically (`+0.1235` at `B = 769`) at rate `~ 1 / log B` as `B → ∞`.

---

## 3. Disjoint Registry of Positive Findings & Guardrails (`R14-*-C2*` / `R14-*-C3*`)

| ID | Category | Concise Verified Statement |
|---|---|---|
| `R14-POS-C2a` | Positive (`C2`) | 2D complex lattice theta kernels $K_{\mathbb{Q}(i)}(u)$ and $K_{\mathbb{Q}(\omega)}(u)$ (`t = e^u`) are 100% term-by-term positive, even (`≤ 3.44e-73`), log-concave, and match completed Dedekind $\Lambda_K^*(1/2 + w)$ to `≤ 1.43e-72` at `72`-dps. |
| `R14-POS-C2b` | Positive (`C2`) | All `389/389` downward-wedge slices (`5` families × `d ∈ {5,8,12,16,24,32}` × `n = 0..n_*(d)`) pass `62`-dps Rolle alternation + Bezoutiant PD; at `d = 32, n = 0`, 2D lattice kernels widen Hermite-centered Bezoutiant $\lambda_{\min}$ by **`225.43×`** over `χ_{-4}`, **`7,842.69×`** over `χ_{+12}`, and **`1.059×`/`1.781×`** over `ξ`. |
| `R14-GUARD-C2a` | Guardrail (`C2`) | Both Rolle norms and centered Bezoutiant $\lambda_{\min}$ decay exponentially in degree (`~10^{-0.60 d}` even for `ζ_{ℚ(ω)}`), dipping below float64 precision by `d ≈ 28..32`; unshifted negative-axis Rolle norms invert family rankings, and centered Bezoutiant $\lambda_{\min}$ decreases downward to its wedge minimum at `n = 0` for `d ≥ 16`. |
| `R14-GUARD-C2b` | Guardrail (`C2`) | Degree-2 lattice theta symmetry (`t = e^u` vs 1D `t = e^{2u}`) nearly doubles $\mu_n^{\mathrm{int}}$ relative to `ξ`, expanding Kim–Lee wedge depth to `n_*(32) = 25` (`ζ_{ℚ(i)}`) and `23` (`ζ_{ℚ(ω)}`) vs `10` (`ξ`), `17` (`χ_{-4}`), `22` (`χ_{+12}`). |
| `R14-POS-C3a` | Positive (`C3`) | Exact `Fraction` verification of `14A-M1` (`flickerCompress`, `flickerParallax`, Newtonian `1/k` circles/disks) + `168/168` canonical sweep clearance on `σ ∈ [0.90, 0.99]`, `t ≤ 2000` with `B_min_re_pos = 1`, `B_min_unit_ball ≤ 5`, `0` re-exits (`50`-dps boundary diff `≤ 3.38e-13`). |
| `R14-POS-C3b` | Positive (`C3`) | Exact `50`-dps Möbius separation (`72` checkpoints, `max_diff = 5.99e-6`) proves the Newtonian `k ≥ 2` tail stays uniformly tiny (`|S_{≥2}(100)| ≤ 0.00187` on `σ ≥ 0.90`, `≤ 0.0130` even at `σ = 0.55`; median `< 1%` of `|S_1(100)|`), isolating all `C3` growth strictly to the `k = 1` crescent channel `S_1(B)`. |
| `R14-GUARD-C3a` | Guardrail (`C3`) | Deep-strip + `Im`-resonance bisection (`σ = 0.90 → 0.55`) exposes `Re(L) < 0` onset at `σ = 0.60` (`B_re = 5`, `B_ub = 7..17`) and late unit-ball re-exits at `σ = 0.55` (`chi_p12`, `t = 2000`: `1 → 769` with `4` re-exits; `err50k` swells `~100×` to `0.40–0.46`), blocking naive fixed-`B` extrapolation from `σ ≥ 0.90`. |
| `R14-GUARD-C3b` | Guardrail (`C3`) | `flickerParallax(log(1 + B), π(B))` changes sign between `B = 2` (`-0.0235`) and `B = 3` (`+0.0857`), peaks near `+0.1416` (`B = 53`), and decays asymptotically as `~ 1/log B` (`+0.1235` at `B = 769`). |
