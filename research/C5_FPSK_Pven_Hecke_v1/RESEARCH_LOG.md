# `C5-FPSK-Pven-Hecke-v1` Research Log (Imaginary Pvens, 2D `FPSK` Burau Gaps, Entire Hecke $L(s, \psi_k)$ & `#151` Octupole Calibration)

- **Run ID:** `C5-FPSK-Pven-Hecke-v1` (Step-1 Isolated Python Verification preceding Run-4 Lean formalization)
- **Runtime & Environment:** `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B` (`Python 3.12.3`, `mpmath 1.3.0`, `35`–`50`-digit working precision)
- **Reproduction Command:**
  ```bash
  /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C5_FPSK_Pven_Hecke_v1/run_c5_probes.py
  ```
- **Execution Receipt:** `c5_probe_receipt.json` (`all_checks_ok: true`, elapsed **`17.300 s`**)
  - Precompute pure-pulse sources (`564` $\mathbb{Z}$ primes $\le 4,096$, `7,854` Gaussian primaries, `6,049` Eisenstein primaries $\le 10,000$): `0.285 s`
  - `C5_P1`: `0.319 s` (`ok: true`)
  - `C5_P2`: `0.002 s` (`ok: true`)
  - `C5_P3`: `16.442 s` (`ok: true`)
  - `C5_P4`: `0.252 s` (`ok: true`)
- **Hygiene & Isolation Audit:**
  - Zero `.lean` edits, zero `lake` calls, zero `git` mutations, zero edits to `C4` (`v1`–`v4`) or `SGCounter/`.
  - Code-level grep confirmed **0 occurrences** of `math.gcd`, `pow(..., -1, ...)`, `gaussian_prime_norms_up_to`, `mobius_table_1d`, `mp.e1`, or `Akatsuka` across all five `C5` scripts.

---

## 1. Detailed Findings (Verbatim from `c5_probe_receipt.json`)

### `C5_P1` — Pure-Pulse Imaginary Pven Well-Ordered Partitions (`0.319 s`)
Independently reproduced 100% of Astra's `PvenKernelReview` metrics using our pure-pulse `v4_common.py` engine:
- **Rational odd Pven carrier ($\le 4,096$):** `1` unit, `563` odd primes, `1,484` odd owned composites, `562` consecutive gaps, open Legendre shells `[2, 62]`, `208` Goldbach even targets (`6..420`, `34–35` per rail), and gap `113..127` owners `[115:5, 117:3, 119:7, 121:11, 123:3, 125:5]` ($\to X_3^2 X_5^2 X_7 X_{11}$).
- **Gaussian imaginary Pvens ($N \le 10,000$, `7,854` primaries):**
  - Odd-norm: `1` unit, `1,231` prime seeds, `2,696` owned composites (`3,928` total); `2` odd coordinate parity classes `(0, 1): 1,939`, `(1, 0): 1,989`.
  - Even-norm: `1` seed `(1+i)`, `3,925` composites, **`0`** owned away from `1 + i`.
  - **`PVEN-GUARD-CONJ`:** **`183`** least-norm ties (`first = (5, 0)`, competing `(1, 2)` vs `(2, 1)`, owner `(1, 2)`), **`183`** owner flips under normalized conjugation (exact iff tied!), and **`0`** conjugation mismatches on full `FPSK` `(source, depth)` factor support.
- **Eisenstein imaginary Pvens ($N \le 10,000$, `6,049` primaries):**
  - Odd-norm: `1` unit, `1,235` prime seeds, `3,303` owned composites (`4,539` total); `3` odd coordinate parity classes `(0, 1): 1,511`, `(1, 0): 1,539`, `(1, 1): 1,489`.
  - **`PVEN-GUARD-E1` (Filter-Before-Bucket Law):** Out of `1,509` even-norm composites, **`506`** are owned away from inert `2 = (2, 0)` — first witness **`(4, 2) = 2(2 + ω)`** of norm `12`, whose norm-ordered owner is `(2, 1)` (norm `3`) while `N(2)² = 16 > 12`. Pre-filtering by `b_pulse_eisen((2, 0), z) == 0` BEFORE assigning well-ordered owners preserves both odd-norm exclusivity and the exact Square Cutoff.
  - **`PVEN-GUARD-CONJ`:** **`85`** least-norm ties (`first = (7, 0)`, competing `(3, 1)` vs `(3, 2)`, owner `(3, 1)`), **`85`** conjugation owner flips, and **`0`** `FPSK` full-support conjugation mismatches.
- **`D = 23` dyadic split screen:** Split primes above `2` are `(2, 0, 1)` and `(2, 1, 1)` with mixed product `(2, 0, 2)` (norm `4`).

### `C5_P2` — 2D `FPSK` Row-Scan Pven-Labeled Timing Burau Gap Polynomials (`0.002 s`)
Lifted Astra's Priority #1 upgrade directly onto horizontal `FPSK` scan rows:
- **Gaussian row `y = 1` (`49` odd-norm slots, `18` prime hits, `17` consecutive gaps):**
  - Exact scalar collapse (`X_pi -> w` recovers run-length polynomial identically) and **`0`** `FPSKRowClock` slot mismatches.
  - Conjugate split Pven owners separate cleanly along the same scan line: `(1, 2)` owns `x = [8, 18, 28, 38, 48, 58, 68, 78, 88, 98]` (`9` interior composites) and `(2, 1)` owns `x = [12, 22, 32, 42, 52, 62, 72, 82, 92]` (`9` interior composites).
  - Concrete 6-slot interior gap witness between primes `(40, 1)` and `(54, 1)`:
    `[42:(2,1), 44:(2,3), 46:(5,2), 48:(1,2), 50:(4,5), 52:(2,1)]` — separating `(1, 2)` and `(2, 1)` inside the gap monomial itself!
- **Gaussian row `y = 2` (`50` odd-norm slots, `21` prime hits, `20` gaps):** Exact scalar collapse, `0` `FPSK` slot mismatches, `(1, 2)` owns `[11, 21, ..., 91]` and `(2, 1)` owns `[9, 19, ..., 99]`.
- **Eisenstein row `y = 1` (`99` odd-norm slots, `32` prime hits, `31` gaps):** Automatically odd-norm (`N(a + ω) = a² - a + 1` is always odd), exact scalar collapse, cleanly separating split owners `(3, 1)` (`[10, 24, 31, ...]`) and `(3, 2)` (`[12, 19, 33, ...]`).

### `C5_P3` — Entire Hecke Grössencharakter $L(s, \psi_k)$ (`k = 1, 2`) — Analytic Dual of `FPSK` (`16.442 s`)
- **Breaks `GAM-GUARD-2` & `V4-GUARD-8` Analytically:** $\psi_1(1 + 2i) = -0.28 - 0.96i$ vs $\psi_1(2 + i) = -0.28 + 0.96i$; at `s = 0.75 + 2i`, their single-source Euler factors differ by **`0.623199`** (vs `0.0` for radial `k = 0`).
- **Exact Functional Equation & Unconditional Real-Axis Positivity (Zero $s = 1$ Pole):**
  - **`psi_1` (weight 4):** `fe_max_err_in_strip = 0.0`, `dirichlet_s4_match_err = 5.76e-16`, `min_theta_4 on t >= 1 = +0.0003227 > 0` (no real / Siegel zero: `L(0.5, psi_1) = 0.520074`, `L(0.75, psi_1) = 0.575569`).
    - First critical-line zero IVT bracket `[7.5, 7.6]` (`+3.436e-6 -> -5.509e-6`), **`gamma1 = 7.535156076017816`**.
    - Pure-pulse `b_pulse_gauss` Shifted Guinand–Weil detector (`pole_mult = 0`!): **`1.00262466`** at $\gamma_1(\psi_1)$ vs **`4.3199e-7`** at control `t = 3.7676` (**`2,320,967×`** SNR!).
  - **`psi_2` (weight 8):** `fe_max_err_in_strip = 0.0`, `dirichlet_s4_match_err = 5.83e-16`, `min_theta_8 on t >= 1 = +0.0003232 > 0` (`L(0.5, psi_2) = 1.684125`, `L(0.75, psi_2) = 1.587030`).
    - First critical-line zero IVT bracket `[4.1, 4.2]` (`+1.964e-4 -> -8.612e-4`), **`gamma1 = 4.117508786748062`**.
    - Pure-pulse `b_pulse_gauss` Shifted Guinand–Weil detector (`pole_mult = 0`!): **`1.00001666`** at $\gamma_1(\psi_2)$ vs `0.01323` (`75.57×` SNR).
- **`C5-GUARD-1` (Honest Critical-Strip Euler Tail Experiment on Entire $L(s, \psi_1)$):**
  - Zero $s = 1$ pole eliminates the `RH-GUARD-41` pole rebound (`L_{>B}(0.75, psi_1)` stays near `1.0`: `B = 100 -> 1.0358`, `500 -> 1.00028`, `2000 -> 1.01084`, `10000 -> 1.00228`; at `0.75 + 2i`, `dist_to_1`: `0.02417 -> 0.00657 -> 0.00753 -> 0.00282`), **but** convergence is explicitly **non-monotone** (`500 -> 2000` ticks up at both points), confirming oscillatory tail behavior even without a pole.

### `C5_P4` — `#150`/`#151` Anchored Lighthouse Spine vs. Tail Calibration (`0.252 s`, Run-4 Lane D2)
Measured `‖Err‖ / ‖FullSpine‖` for $\chi_{-4}$ at `J = 25` wave blocks across `#151` anchors `A = 12` (`4*3`), `A = 60 = lcm(1..5)`, and `A = 420 = lcm(1..7)`:
- `A = 12` (dipole `M_0 = 0, M_1 ≠ 0`): `s = 0.75 -> 1.295e-2`, `0.75+2i -> 1.466e-2`, `0.6+6.02095i -> 1.481e-1`.
- `A = 60 = lcm(1..5)` (`20 | A` $\implies$ **octupole `M_0 = M_1 = M_2 = 0`**!): `s = 0.75 -> 1.765e-7`, `0.75+2i -> 4.704e-7`, `0.6+6.02095i -> 4.485e-5` (**`10^5×` sharper** than `A = 12`!).
- `A = 420 = lcm(1..7)`: `s = 0.75 -> 3.396e-8`, `0.75+2i -> 1.320e-7`, `0.6+6.02095i -> 1.160e-5`.

---

## 2. File Inventory (`C5_FPSK_Pven_Hecke_v1/`)

- `c5_p1_imaginary_pvens.py` — Pure-pulse rational/Gaussian/Eisenstein/`D=23` Pven partition + `PVEN-GUARD-E1` & `PVEN-GUARD-CONJ`.
- `c5_p2_fpsk_row_pven_gaps.py` — 2D `FPSK` horizontal row-scan Pven-labeled Timing Burau gap polynomials (`Z[i]` `y=1,2`, `Z[w]` `y=1`).
- `c5_p3_hecke_grossencharakter.py` — Entire Hecke $L(s, \psi_1), L(s, \psi_2)$ functional equation, real-axis positivity, pure-pulse GW (`pole_mult = 0`), and `C5-GUARD-1`.
- `c5_p4_lighthouse_anchor_pincer.py` — `#150`/`#151` anchored Lighthouse octupole calibration (`A = 12, 60, 420`).
- `run_c5_probes.py` · `c5_probe_receipt.json` · `RESEARCH_LOG.md`.
