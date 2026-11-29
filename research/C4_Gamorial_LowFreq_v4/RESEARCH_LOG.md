# `C4-Gamorial-LowFreq-v4` Research Log (`FPSK` Carrier + Composite Hemisphere + Full Kernel Coverage)

- **Run ID:** `C4-Gamorial-LowFreq-v4`
- **Versioning Lineage:**
  - `v1`: `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/` (preserved untouched)
  - `v2`: `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v2/` (preserved untouched)
  - `v3`: `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v3/` (preserved untouched)
  - **`v4` (this directory):** `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v4/` — clean version bump renaming `RSCi -> FPSK` (Frequency-Phase-Shift Keying), adding pure-pulse `FPSKRowClock` + `OrthogonalFrequencyTDMmultiplexor.wOrth` row-shear keying, row-shift demodulation & full disk decode, and integrating every exact integer control surfaced in Astra's `KERNEL_COVERAGE.md` and `check_phase_keyed_ftdm.py`.
- **Runtime & Environment:** `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B` (`Python 3.12.3`, `mpmath 1.3.0`, `45`–`60`-digit working precision)
- **Reproduction Command:**
  ```bash
  /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v4/run_v4_probes.py
  ```
- **Execution Receipt:** `c4_v4_probe_receipt.json` (`all_checks_ok: true`, elapsed **`23.299 s`**)
  - Precompute native pulse sources (`550` $\mathbb{Z}$ primes, `7,854` Gaussian primaries / `1,232` primes, `1,815` Eisenstein primaries): `0.198 s`
  - `V4_P1`: `4.086 s` (`ok: true`)
  - `V4_P2`: `8.066 s` (`ok: true`)
  - `V4_P3`: `1.252 s` (`ok: true`)
  - `V4_P4`: `9.698 s` (`ok: true`)
- **Hygiene & Isolation Audit:**
  - Zero `.lean` edits, zero `lake` calls, zero `git` mutations, zero writes outside `C4_Gamorial_LowFreq_v4/`.
  - Code-level grep confirmed **0 occurrences** of `math.gcd`, `pow(..., -1, ...)`, `gaussian_prime_norms_up_to`, `mobius_table_1d`, `mp.e1`, `Akatsuka`, or legacy `rsci_` identifiers across all six `v4` scripts.
  - Strict Square Cutoff ($p^2 \le n$, $N(\pi)^2 \le N(\alpha)$) and exact integer-division pulses (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`) throughout.

---

## 1. Key `v4` Upgrades (`FPSK` Unification + Full Kernel-Coverage Controls)

1. **Pure-Pulse `FPSKRowClock` & Direct `wOrth` Row-Shear Lift (`V4_P3`):**
   - For any nonzero Gaussian divisor $d = (a, b)$, `FPSKRowClock.from_pulse_scan(d)` measures `(row_step, period, slope)` directly from `b_pulse_gauss` with **zero `gcd` and zero modular inverse**:
     1. `period` = smallest $x \ge 1$ on row $y = 0$ where `b_pulse_gauss(d, (x, 0)) == 1`,
     2. `row_step = N(d) // period`,
     3. `x_hit` = unique $x \in [0, \mathrm{period} - 1]$ on row $y = \mathrm{row\_step}$ where `b_pulse_gauss(d, (x, row_step)) == 1`,
     4. `slope = x_hit // row_step`.
   - Verified identically against `from_divisor`, native `b_pulse_gauss` (**`178,552`** integer comparisons across `28` source-depth cases), and **`88,576`** exact `OrthogonalFrequencyTDMmultiplexor.wOrth` row-shear evaluations (`w_orth(period, x, slope * y) == period * b_pulse_gauss(d, (x, y)) - 1` + horizontal shift invariance `tdm_fdm_shear_covariance`).
   - Norm-5 conjugate Hensel row-1 phase ladders:
     - `1 + 2i`: **`[3, 18, 68, 443, 1068]`**
     - `2 + i`: **`[2, 7, 57, 182, 2057]`**
     - Exact conjugate mirror law $\mathrm{slope}(\pi^e) + \mathrm{slope}(\bar{\pi}^e) = 5^e$ (`5, 25, 125, 625, 3125`) verified for all `e = 1..5`.
2. **Row-Shift Demodulation & Full Disk `FPSK` Decode (`V4_P3`):**
   - Real-axis scan ($y = 0$) distinguishes only `3/4` masks of `{1+2i, 2+i}` (conjugate swap invisible); shifting one row up ($y = 1$) separates all **`4/4`** masks directly via phase slots `x = 3` and `x = 2`, while a clipped window `x in {0, 1}` drops to `1/4`.
   - Full disk decode (`N <= 10,000`): **`1,280`** source-power clocks, **`22,873`** threshold strikes, **`17,856`** exact `(source, depth)` labels across `7,854` primaries (`6,573` multi-source addresses, max `5` distinct sources), **`17,856 / 17,856`** trig-free `fpsk_decode_shell` upper-hemisphere round-trips, **`0`** factor-profile mismatches, **`0`** species mismatches.
3. **Dual-Layer `FPSK` Architecture (`V4_P3`):**
   - **Per-channel `FPSK` carrier:** losslessly keys every individual physical source `(row_step, period, slope, depth)` and ray `(e*a, e*b, e)` at squared radius `e^2`.
   - **Composite `FPSK` `180°` shared-cube species hemisphere:** aggregates `(k, B, ell, s)` onto the unit hemisphere across all `7,853` non-unit primaries (`max_err = 2.2204e-16`; `165` shared `y < 0`, `1,941` exclusive `y > 0`, `5,747` meridian `y = 0`), separating `(5, 0)` vs `(3, 4)` by **`90.0°`** and exclusive `SQ_C` `(2, 14)` vs shared `SQ_A_C_A` `(4, 4)` by **`78.4630°`**.
4. **All Exact Kernel-Coverage Controls (`V4_P1`–`V4_P4`):**
   - **Voronoi carry-transport continuation (`V4_P1`):** `(1,1) -> (1,3)` (`1/10` carries, `1/4` live, raw `(-1,-2) -> carry (-1,0), slot (0,1)`), `(1,3) -> (-5,5)` (**`10/50` carries, `4/16` live**, raw `(-2,-4) -> carry (0,1), slot (3,1)`), `(-5,5) -> (-15,15)` (**`0/450` carries, `128` live**).
   - **Weighted & clipped 50-slot bisection fold (`V4_P1`):** unweighted full sum `0`; `(1,2)` pulse-weighted sum **`0`**; `(1,1)` pulse-weighted sum **`25`**; norm-clipped `N <= 4` (`0` pairs, `13` singles, balance **`+5`**) and `N <= 9` (`4` pairs, `21` singles, balance **`-3`**).
   - **Physical `D = 23` prime-power HNF ideals (`V4_P1`):** multiplied out all **`605`** distinct physical `ValidIdealHNF` prime-power ideal addresses $\le 4,000$ from `556` prime ideals, reproducing all `309` radial bins; confirmed norm-4 squares `(4,2,1)` & `(4,1,1)` included and mixed `(2,0,2)` excluded.
   - **Clipped single-prime trace transfer & `V4-GUARD-8` (`V4_P2`):** exact rational `Fraction` verification of `500 -> 100 -> 20` (`R = 4 -> 4/5 -> 4/25`) for `v in {-1, 0, +1}`, unclipped errors (`v = -1: -0.001438915`, `v = 0: -0.001644374`, `v = +1: -0.000638879`), `(R/2)(d/dR) log G = T` verified to `4.86e-63`, AND **`V4-GUARD-8`**: `{1+i, 1+2i}` vs `{1+i, 2+i}` agree with **`0`** radial trace difference at `R = 4` while differing on **`98 / 395`** physical addresses (`+1` vs `-1` at `2 + i`).
   - **FTDM double-division second-clock carries & LPF/GPF histories (`V4_P3`):** `17,856` row-owner incidences verified (`14,970` nonzero $\pi^2 \to \pi$ carries); **`388 / 7,854`** multi-history primaries (first `(4, 0)` `SQ_B` with `2` histories; histogram `{1: 7466, 2: 294, 3: 70, 4: 2, 5: 16, 7: 5, 11: 1}`).
   - **Eisenstein `676` 4-corner hexagonal divisions (`V4_P3`):** `536` nonzero remainders, `0` violations of `3*N(r) <= N(beta)` vs `8` naive square-rounding violations (smallest witness `z = (-3, -2), beta = (5, 0)`).
   - **`DualChannelSQABackbone` character support (`V4_P3`):** exact `s = 1` factorization on declared support $\chi(p) \in \{-1, 1\}$ for conductors `4, 3, 23`; unfiltered conductor-prime excesses `1/3`, `1/8`, `1/528`.
   - **Full 6-even-rail cyclic Lean Burau sweep (`V4_P4`):**
     - `W = 30` (`E = 30..40`): `(K, E_quad)` = `(8, 132)`, `(3, 324)`, `(3, 396)`, `(6, 172)`, `(3, 324)`, `(4, 252)`.
     - `W = 210` (`E = 210..220`): `(K, E_quad)` = `(48, 1132)`, `(15, 3708)`, `(15, 3852)`, `(30, 2172)`, `(15, 3708)`, `(20, 2628)`.
   - **`V4-GUARD-6` & `V4-GUARD-9` (`V4_P4`):** Norm-25 `(5, 0) <-> (3, 4)` swap rejected by physical reconstruction, composite `FPSK` hemisphere (`90°` jump), AND per-channel `FPSK` clocks; conjugate split-source `(1, 2) <-> (2, 1)` swap (invisible on `y = 0`) rejected immediately on `y = 1` (`slope 3 vs 2 mod 5`; `18 vs 7 mod 25`).

---

## 2. Preserved `v3` Baseline Locks (All Re-Verified Verbatim in `c4_v4_probe_receipt.json`)

- **Calibration & Blind Peak (`V4_P1`):** `6/6` `complex_gamma_anchor.md` enclosures via pure `b_pulse_z`; blind `[4, 8]` `b_pulse_gauss` scan recovered `t = 6.0209476709` (`err = 1.2338e-6`, `64.56x` control); exact integer dual-Voronoi orthogonality `49/49` on `(-5,5)`, `449/449` on `(-15,15)`, and `10/10` (`9/9` exact zeros) on asymmetric `(1,3)`.
- **2D Trace, Exact Cutoffs & `V4-GUARD-7` (`V4_P2`):** `res0 = -4.0`, $R_*^{(2D)} \approx 1830.0043$ (`23.624x` speedup), Mellin contour error `2.3537e-13`, `m = 8 -> P = 128` exact, all `9` sweep `m` records (`18/18` positive `D_P_Zi`, max envelope utilization `0.158686`), `P = 6` local-odd audit (`2,320` rows, `3` `P_A`, `95` globally square-bearing, witness `(9, 9)`).
- **`#158` 9-Channel Lift & Aggregate Controls (`V4_P3`):** `229` smooth rows (`223` `(norm, twist)` cells), norm-25 `PS_PB = +i, PS_SQ = 0`, Euler identity error `0.0` (`s = 2.5`) and `9.0277e-47` (`s = 2.0 + 6.02095i`); `2,943` `(norm, fine14, coarse9, phase)` cells, `0` `Q2` `P_A`-gate failures, cutoff progression `2.1439e-5 -> 8.7288e-6 -> 4.0259e-6`; Eisenstein `6`-sector DFT `9.3591e-47`; `D = 23` separated `192` discrete checks + IVT bracket (`+0.00258167` at `2.87` $\to$ `-0.01650025` at `2.88`).
- **Guardrails `V4-GUARD-1`..`V4-GUARD-5` (`V4_P4`):** Omitted arithmetic tails `1001..4000`, monodromy `e^{-2\pi} = 0.00186744` + convergent `H_reg` (`|H_reg|_{10k} = 0.752964`, Cauchy step `0.001703`), `2,460/6,241` carry iff, Band-3 `445 P_B + 17 SQ_A = 462`, and 50-slot toroidal MUR (`240 vs 568`, `264 vs 362`, `266 vs 356`, `504 vs 568`).

---

## 3. File Inventory (`C4_Gamorial_LowFreq_v4/`)

- `v4_common.py` — Pure-pulse primitives, `w_orth`, `FPSKRowClock` (`from_pulse_scan` + `from_divisor`), `fpsk_decode_shell`, `fpsk_species_hemisphere_coords`, `eisen_hex_qr`, `lpf_gpf_history_count`.
- `probe_v4_p1_native_flicker_fpsk_voronoi.py` — `V4_P1` calibration, blind peak, `605` `D = 23` physical HNF prime-power addresses, dual-Voronoi orthogonality, carry-transport continuation, and weighted/clipped 50-slot fold.
- `probe_v4_p2_2d_gamorial_and_clipped_transfer.py` — `V4_P2` 2D Mellin trace, exact cutoffs, `V4-GUARD-7`, clipped prime-step transfer (`500 -> 100 -> 20`), and `V4-GUARD-8` conjugate radial blindness.
- `probe_v4_p3_fpsk_carrier_9channel_and_species.py` — `V4_P3` double-division + LPF/GPF histories, pure-pulse `FPSK` carrier & disk decode, composite `FPSK` `180°` hemisphere, `#158` 9-channel lift, Eisenstein hex divisions, `D = 23`, and `DualChannelSQABackbone` support.
- `probe_v4_p4_countercases_and_fpsk_gates.py` — `V4_P4` `V4-GUARD-1`..`V4-GUARD-6` + `V4-GUARD-9` (`FPSK` conjugate split-source swap gate) + full 6-even-rail cyclic Burau on `W = 30, 210` + 50-slot MUR.
- `run_v4_probes.py` — Unified runner emitting `c4_v4_probe_receipt.json`.
- `c4_v4_probe_receipt.json` — Verbatim machine receipt (`all_checks_ok: true`).
- `RESEARCH_LOG.md` — This provenance report.
