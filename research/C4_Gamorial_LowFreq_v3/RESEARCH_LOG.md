# `C4-Gamorial-LowFreq-v3` Research Log (Upgraded Native-Pulse, `#158` 9-Channel & `RSCi` Hemisphere Suite)

- **Run ID:** `C4-Gamorial-LowFreq-v3`
- **Versioning Lineage:**
  - `v1`: `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_Probes/` (preserved untouched)
  - `v2`: `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v2/` (preserved untouched; audited by Astra in `research/SGCounter/C4_v2_species_review/`)
  - **`v3` (this directory):** `ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v3/` — clean version bump implementing all Astra review fixes plus Jesse's `RSCi` unit-hemisphere & `180°` shared-cube encoding.
- **Runtime & Environment:** `/home/nothideokuze/VirtualFiles/venv/bin/python3 -B` (`Python 3.12.3`, `mpmath 1.3.0`, `45`–`50`-digit working precision)
- **Reproduction Command:**
  ```bash
  /home/nothideokuze/VirtualFiles/venv/bin/python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/C4_Gamorial_LowFreq_v3/run_v3_probes.py
  ```
- **Execution Receipt:** `c4_v3_probe_receipt.json` (`all_checks_ok: true`, elapsed **`21.810 s`**)
  - Precompute native pulse sources (`550` $\mathbb{Z}$ primes, `7,854` Gaussian primaries / `1,232` primes, `1,815` Eisenstein primaries): `0.191 s`
  - `V3_P1`: `3.933 s` (`ok: true`)
  - `V3_P2`: `8.143 s` (`ok: true`)
  - `V3_P3`: `0.670 s` (`ok: true`)
  - `V3_P4`: `8.871 s` (`ok: true`)
- **Hygiene & Isolation Audit:**
  - Zero `.lean` edits, zero `lake` builds, zero `git` mutations, zero writes outside `C4_Gamorial_LowFreq_v3/`.
  - Code-level grep confirmed **0 occurrences** of `math.gcd`, `gaussian_prime_norms_up_to`, `mobius_table_1d`, `mp.e1`, or `Akatsuka` across all six `v3` scripts.
  - Strict Square Cutoff ($p^2 \le n$, $N(\pi)^2 \le N(\alpha)$) and exact integer-division pulses (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`) throughout.

---

## 1. Summary of Upgrades from Astra's `v2` Review & Jesse's `RSCi` Recommendation

| Finding / Recommendation | `v3` Implementation & Machine-Verified Outcome |
|---|---|
| **Downstream species & placement loss (`(5,0) ↔ (3,4)` at norm 25)** | Added mandatory per-row physical address reconstruction across all `7,854` Gaussian primaries (`0` failures) and an automated norm-25 swap mutation gate (`V3-GUARD-6`). Confirmed radial `(norm, Omega % 4)` multisets are blind to swapping `(5,0)` (`P_B`) and `(3,4)` (`SQ_A`), while physical reconstruction rejects both misplaced rows (`[3,4] -> [5,0]`, `[5,0] -> [3,4]`) and the `RSCi` hemisphere jumps `90.0°` from `(1,0,0)` to `(0,1,0)`. |
| **`#158` 9-channel complex `PseudoSpecies9` Gaussian lift** | Implemented the exact 9-channel complex Euler-sum lift from `ComplexFullFTDMAndAllPseudoSpeciesBridge.lean:92–160` on physical Gaussian primes `{(1,1):0, (1,2):0, (2,1):1, (3,0):0}` (`229` smooth physical rows, `223` distinct `(norm, twist_turn)` cells across all 9 channels). Exact coefficient match across all 9 channels, norm-25 twisted separation (`PS_PB = +i`, `PS_SQ = 0`), and algebraic Euler identity error `0.0` at `s = 2.5` and `9.03e-47` at `s = 2.0 + 6.02095i`. |
| **Jesse's `RSCi` unit-hemisphere & `180°` shared-cube arc** | Encoded `(k, B, ell, s)` onto $\mathbf{h}_{\mathrm{RSCi}}(\alpha) = \bigl(\sqrt{k/\Omega_G},\; \sigma_s\sqrt{2B/\Omega_G},\; \sqrt{3\ell/\Omega_G}\bigr) \in S^2_{\mathrm{hemi}}$ (`x >= 0, z >= 0, y in [-1, 1]`, $\sigma_s = -1$ iff shared $s > 0$). Verified unit-sphere norm on all `7,853` non-unit primaries (`max_err = 2.22e-16`), `90.0°` separation of `(5,0)` vs `(3,4)`, and `78.463°` separation of exclusive `SQ_C` `(2,14)` (`y = +0.6325`) vs shared `SQ_A_C_A` `(4,4)` (`y = -0.6325`). |
| **Floating-point DFT roundoff & asymmetric dual Voronoi tile** | Replaced floating-point root-of-unity sums with exact integer phase-histogram orthogonality checks (`0` roundoff): `49/49` exact zeros on `W = (-5,5)`, `449/449` on `W = (-15,15)`, and `10/10` distinct characters (`9/9` exact zeros) on asymmetric `W = (1,3)` using the dual conjugate Voronoi tile `V(conj(W))` (vs only `9` distinct characters on primal `V(W)`). |
| **Float cutoff error at `m = 8` & incomplete sweep receipt** | Replaced `ceil(m**(7/3))` with exact integer `iceil_cuberoot(m ** 7)`: at `m = 8`, exact `P = 128` (`128^3 = 8^7`, fixing v2's `129`). Logged all `9` sweep `m` values (`2, 3, 4, 6, 8, 10, 12, 16, 20`) verbatim and framed the 2D `Eq. (7)` bound honestly as an empirical 2D comparison envelope. |
| **Prefix-local odd rows vs global squarefreeness** | Logged explicitly as `V3-GUARD-7`: at cutoff `P = 6`, `2,320` local-odd rows (`3` `P_A`) contain **`95` globally square-bearing addresses** — witness `(9, 9) = (1 + i) * (3, 0)^2` ($\mu_G = 0$). |
| **Blind peak detection, `D = 23` separation, omitted tail, `H_reg`, Band-3 split** | Added blind `[4.0, 8.0]` grid peak-finder recovering $\gamma_1(\chi_{-4}) \approx 6.0209477$ (`err = 1.23e-6`); separated `D = 23` discrete `ValidIdealHNF` checks from an independent IVT sign-change bracket on completed $\Lambda(1/2 + it, \chi_{-23})$ over `[2.87, 2.88]`; measured actual omitted arithmetic sums `1001..4000` (`V3-GUARD-1`); verified convergent nonvanishing Euler factor $H_{\mathrm{reg}}(s)$ at `s = 0.6 + 6.02095i` (`V3-GUARD-2`); decomposed Band-3 `462` semiprimes into `445 P_B + 17 SQ_A` (`V3-GUARD-4`). |

---

## 2. Detailed Probe Findings (Verbatim from `c4_v3_probe_receipt.json`)

### `V3_P1` — Native Flicker Calibration, Blind Peak Detection & Exact Dual-Voronoi Orthogonality (`3.933 s`)
- **6/6 Published Calibration Enclosures (`complex_gamma_anchor.md`, pure `b_pulse_z` Möbius):**
  - `m = 1` (`V = 2`): `136592.7912` in `[136592, 136593]`
  - `m = 2` (`V = 8`): `-541790.8449` in `[-541791, -541790]`
  - `m = 3` (`V = 18`): `-1398656.4291` in `[-1398659, -1398655]`
  - `m = 4` (`V = 32`): `-1734612.5308` in `[-1734614, -1734612]`
  - `m = 8` (`V = 128`): `-1972559.0848` in `[-1972561, -1972557]`
  - `m = 12` (`V = 288`): `-1993373.9100` in `[-1993380, -1993366]`
- **Shifted Guinand–Weil Radial Controls (`sigma_w = 0.7`, zero Dirichlet character tables):**
  - $\mathbb{Z}$ (`589` `b_pulse_z` flickers): `0.9999999324` at $\gamma_1(\zeta) \approx 14.134725$ vs `-1.654e-7` at control `t = 10` (`6.046e6x` ratio).
  - $\mathbb{Z}[i]$ (`1,280` `b_pulse_gauss` flickers): **blind peak scan over `[4.0, 8.0]`** located peak `t = 6.0209476709` (`err = 1.2338e-6` vs $\gamma_1(\chi_{-4}) \approx 6.0209489047$, detector `0.9999998690`, `64.56x` over control `t = 4`). At $\gamma_1(\zeta)$, detector reads `1.2683444026`, matching the expected $\zeta + \chi_{-4}$ neighbor overlap `1.2683447047` to `3.02e-7`.
  - $\mathbb{Z}[\omega]$ (`453` `b_pulse_eisen` flickers): `1.0000264677` at $\gamma_1(\chi_{-3}) \approx 8.039737$ vs `0.0013856` at control `t = 5.5` (`721.74x`).
  - $D = 23$ (`556` `ValidIdealHNF` prime ideals $\le 4000$, `605` flickers): `1.1583755605` at $\gamma_1(\chi_{-23}) \approx 2.871340$ vs `0.057915` at control `t = 1.2` (`20.00x`).
- **Exact Integer Dual-Voronoi Orthogonality (`0` decimal roundoff):**
  - 1D divisors of `720` and `900`: `55` exact integer zeros.
  - `W = (-5, 5)`: `50` slots, `50` primal / `50` dual distinct modes, `49/49` nontrivial modes exact integer zero.
  - `W = (-15, 15)`: `450` slots, `450` primal / `450` dual distinct modes, `449/449` nontrivial modes exact integer zero.
  - `W = (1, 3)` (asymmetric): `10` slots, primal tile `V(W)` has only `9` distinct characters while dual conjugate tile `V(conj(W))` restores all `10/10` distinct characters with `9/9` nontrivial modes exact integer zero.
  - `395` Gaussian local-order `v in {-1, 0, +1}` checks passed.

### `V3_P2` — 2D Gamorial Trace, Exact Integer Cutoffs & `V3-GUARD-7` (`8.143 s`)
- **2D Dedekind Mellin Anchor ($\mathbb{Z}[i]$):**
  - Exact `s = 0` residue `-4.0`; `s = -1` simple-pole coefficient `32.3252460480`.
  - First $\chi_{-4}$ zero crossover radius $R_*^{(2D)} \approx 1830.0043$ (`23.624x` faster than 1D $\zeta$).
  - Direct Mellin contour agreement at `m = 4, 12, 30`: max absolute error **`2.3537e-13`**.
- **Exact Cutoff Fix (`m = 8`) & Complete `9`-Point Sweep (`m = 2, 3, 4, 6, 8, 10, 12, 16, 20`):**
  - At `m = 8`, exact `iceil_cuberoot(8^7) = 128` (`128^3 = 8^7`), correcting v2's float `ceil(8**(7/3)) = 129`.
  - All `18` `(m, P)` pairs (`P = iceil_cuberoot(m^7)` and `P = m^3`) recorded in full in `c4_v3_probe_receipt.json`: every `D_P_Zi > 0` (`18/18`), and all `18` residuals lie inside the empirical 2D comparison envelope (max utilization `0.158686` at `m = 2, P = 8`; down to `0.046453` at `m = 20, P = 8000`).
- **`V3-GUARD-7` (Prefix-Local Odd vs Global Squarefree):**
  - At prefix cutoff `P = 6`, `2,320` local-odd Gaussian rows (`3` `P_A`) include **`95` globally square-bearing addresses** — witness `(9, 9) = (1 + i) * (3, 0)^2` with global $\mu_G(9 + 9i) = 0$. Local odd parity relative to a finite prefix is exact locally, but cannot be used as a global squarefree filter without the Square Cutoff.

### `V3_P3` — Physical Reconstruction, `#158` 9-Channel Lift & Jesse's `RSCi` Hemisphere (`0.670 s`)
- **Per-Row Physical Address Reconstruction Gate:** `7,854 / 7,854` Gaussian primaries reconstructed from physical prime factors with **`0` failures**; `GaussGridCoord` on `W = (-5, 5)` verified lossless.
- **`#158` 9-Channel Complex Gaussian Source Lift:**
  - Support `{(1,1):0, (1,2):0, (2,1):1, (3,0):0}` (`229` smooth physical primaries with $N \le 10,000$).
  - Exact coefficient-by-coefficient match across all 9 channels (`223` distinct `(norm, twist_turn)` cells: `PS_UNIT: 1, PS_PA: 4, PS_PB: 11, PS_SQ: 31, PS_C: 7, PS_P_SQ: 75, PS_P_C: 28, PS_SQ_C: 28, PS_P_SQ_C: 38`).
  - Norm-25 twisted amplitudes cleanly separate the two species: `PS_PB = +i` (`[0, 1]`), `PS_SQ = 0` (`[0, 0]`).
  - Analytic 9-channel Euler-sum bundle checks:
    - `s = 2.5`: `nine_sum_alg_err = 0.0`, `total_euler_id_err = 0.0`, `max_channel_clip_err_le_10000 = 4.5515e-10`.
    - `s = 2.0 + 6.02095i`: `nine_sum_alg_err = 9.0277e-47`, `total_euler_id_err = 2.1895e-47`, `max_channel_clip_err_le_10000 = 2.8086e-08`.
- **Jesse's `RSCi` Unit-Hemisphere & `180°` Shared-Cube Arc Encoding:**
  - All `7,853` non-unit primaries satisfy $\|\mathbf{h}_{\mathrm{RSCi}}(\alpha)\|_2 = 1$ (`max_unit_sphere_norm_err = 2.2204e-16`).
  - `180°` arc occupancy: `165` on shared cube-square arc (`y < 0`, `s > 0`), `1,941` on exclusive-square arc (`y > 0`, `s = 0`), `5,747` on zero-square meridian (`y = 0`).
  - Norm-25 orthogonal separation: `(5, 0)` (`P_B`) $\mapsto (1, 0, 0)$ (physical angle `0.0°`) vs `(3, 4)` (`SQ_A`) $\mapsto (0, 1, 0)$ (physical angle `53.1301°`) — exact **`90.0°`** hemisphere separation.
  - Shared vs exclusive `180°` cube-square separation: exclusive `SQ_C` `(2, 14)` $\mapsto (0, +0.632456, +0.774597)$ vs shared `SQ_A_C_A` `(4, 4)` $\mapsto (0, -0.632456, +0.774597)$ — **`78.4630°`** separation.
  - Distinct hemisphere directions by coarse species: `PS_PA: 1`, `PS_PB: 1`, `PS_SQ: 1`, `PS_C: 1`, `PS_P_C: 4`, `PS_P_SQ: 9`, `PS_SQ_C: 9`, `PS_P_SQ_C: 9`.
  - *Honest scope note:* Same-pole subfamilies (`P_A` vs `P_B` at `(1, 0, 0)`; `SQ_A` vs `SQ_B` vs `SQ_SQ` at `(0, 1, 0)`) are resolved by the complementary depth/angle coordinates `(\Omega_G, j, \arg(\alpha), N(\alpha))`.
- **Retained 14-Fine / 9-Coarse Species, Aggregate Controls, Eisenstein & `D = 23`:**
  - `2,943` occupied `(norm, fine14, coarse9, phase)` cells; `7,854` flattened unique primaries; `PS_C` split `Q3: 3, Q4: 8`; `Q2` `P_A`-gate `0` failures (`1,232` `P_A`, `592` square-bearing, `5` squarefree `Omega=5` leaks rejected).
  - Finite-cutoff progression for the 4-quadrant aggregate Euler ratio at `s = 2.0 + 6.02095i`: `2500 -> 2.1439e-5`, `5000 -> 8.7288e-6`, `10000 -> 4.0259e-6`.
  - Eisenstein `6`-sector DFT: `1,815` unique primaries, `dft_alg_err = 9.3591e-47`, `liouville_2_5_err = 6.6516e-8`.
  - `D = 23` cleanly separated: `192` discrete coprime integer checks (`166` `ValidIdealHNF` prime ideals $\le 1000$, `0` `D_P` sign flips) + independent analytic IVT bracket on completed $\Lambda(1/2 + it, \chi_{-23})$ (`+0.00258167` at `t = 2.87` to `-0.01650025` at `t = 2.88`).

### `V3_P4` — Guardrails `V3-GUARD-1` through `V3-GUARD-6` & Exact Lean Burau / MUR (`8.871 s`)
- **`V3-GUARD-1` (Bandwidth Horizon & Actual Omitted Arithmetic Tail `1001..4000`):**
  - `sigma_w = 1.0`: Gaussian weight at `1000` = `4.3488e-11`; actual omitted arithmetic sum signed = `1.9957e-11`, unsigned = `1.0542e-10`.
  - `sigma_w = 0.5`: Gaussian weight at `1000` = `2.5680e-3`; actual omitted arithmetic sum signed = `5.1391e-4`, unsigned = `1.3139e-2`.
  - `sigma_w = 0.25`: Gaussian weight at `1000` = `0.22511`; actual omitted arithmetic sum signed = `0.11284`, unsigned = `1.30271`.
- **`V3-GUARD-2` (Quarter-Turn Monodromy & Convergent `H_reg` Euler Factor):**
  - Around $\rho_1(\chi_{-4}) \approx 1/2 + 6.020949i$: winding number `K = 1.0`, local model $|G_i|$ monodromy `0.0018674427` ($= e^{-2\pi}$), Pythagorean pair `1.0`.
  - Direct verification of the convergent nonvanishing bridge factor $H_{\mathrm{reg}}(s) = \prod_\pi (1 - i N(\pi)^{-s})^{-1}(1 - N(\pi)^{-s})^i$ at `s = 0.6 + 6.02095i`: `|H_reg|_{10k} = 0.752964`, Cauchy step from `2500` to `10000` = `0.001703`.
- **`V3-GUARD-3` (Physical 2D Locks):** `2,460 / 6,241` carry-iff-corrupted; `5` `Q2` squarefree `Omega=5` leaks rejected (`first = (15, 75)`, norm `5850`); `3 + 4i` flip `[-3, -4] -> [-4, 3]`.
- **`V3-GUARD-4` (Band-3 LPF Semiprime Split):** `17` prime owners in $(U^{1/3}, U^{1/2}]$, `462` disjoint semiprimes decomposing cleanly into **`445 P_B + 17 SQ_A`**; `psi_G` cancellation ratio `1.2232` (`5 pos / 12 neg`, signed `-44.9062` vs unsigned `54.9286`); `pi_G - li` `0 pos / 17 neg` (`-95.5129`).
- **`V3-GUARD-5` (Dedekind `s = 1/2` Pole, `D = 23` Norm-2, Cyclic Lean Burau & 50-Slot MUR):**
  - 2D Liouville residue at `s = 1/2`: `-0.402740931453`; removable limit at `s = -1`: `-0.626595472248`.
  - `D = 23`: `(2, 0, 1)^3 = (8, 6, 1)` (`ValidIdealHNF`), zero norm-2 principal elements.
  - Exact cyclic Lean Burau (`BilateralBurauMUREnergyBridge.lean`, zero `math.gcd`): `W = 30, E = 30 -> K_cyclic = 8, E_quad_cyclic = 132` (`cs_floor = 7`, tightness `0.875`); `W = 210, E = 210 -> K_cyclic = 48, E_quad_cyclic = 1132` (`cs_floor = 39`, tightness `0.8125`).
  - Exact 50-slot toroidal MUR match with Lean: `A(0,0): 240 vs 568`, `A(1,2): 264 vs 362`, `A(2,1): 266 vs 356`, `A(1,0): 504 vs 568`.
- **`V3-GUARD-6` (Astra Decisive Norm-25 Swap Rejection Gate):**
  - Deliberately swapping factor/species records of `(5, 0)` (`P_B`) and `(3, 4)` (`SQ_A`):
    - Radial `(norm, Omega % 4)` multiset: **`radial_norm_phase_blind_to_swap = true`** (reproducing why `v2` missed it).
    - Per-row physical address reconstruction: **caught both misplaced rows** (`[3, 4] -> [5, 0]` and `[5, 0] -> [3, 4]`).
    - `RSCi` hemisphere coordinate at `(5, 0)`: jumped `90.0°` from `(1.0, 0.0, 0.0)` to `(0.0, 1.0, 0.0)`.

---

## 3. File Inventory (`C4_Gamorial_LowFreq_v3/`)

- `v3_common.py` — Pure integer-division pulse engine (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`), physical reconstruction gate, `#158` 9-channel classification, Jesse's `RSCi` hemisphere coordinates, and `ValidIdealHNF` arithmetic.
- `probe_v3_p1_native_flicker_dual_voronoi.py` — `V3_P1` calibration, blind `[4, 8]` $\gamma_1(\chi_{-4})$ detector, radial GW controls, and exact integer dual-Voronoi orthogonality.
- `probe_v3_p2_2d_gamorial_exact_cutoffs.py` — `V3_P2` 2D Dedekind Mellin contour, exact `iceil_cuberoot(m^7)` cutoffs, full `9`-point sweep, and `V3-GUARD-7`.
- `probe_v3_p3_9channel_species_and_reconstruction.py` — `V3_P3` physical reconstruction gate, `#158` 9-channel complex lift, Jesse's `RSCi` hemisphere + `180°` shared-cube encoding, 14-fine/9-coarse retention, Eisenstein DFT, and separated `D = 23` discrete + IVT checks.
- `probe_v3_p4_countercases_and_swap_gate.py` — `V3_P4` guardrails `V3-GUARD-1` through `V3-GUARD-6`, `H_reg`, Band-3 `445 P_B + 17 SQ_A` split, cyclic Lean Burau, and 50-slot toroidal MUR.
- `run_v3_probes.py` — Unified runner emitting `c4_v3_probe_receipt.json`.
- `c4_v3_probe_receipt.json` — Verbatim machine receipt (`all_checks_ok: true`).
- `RESEARCH_LOG.md` — This provenance report.
