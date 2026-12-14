# IO-Omega-Flat-v1 — Research Provenance Log

- **Run ID:** `IO-Omega-Flat-v1` (re-verified + synced with Astra's independent SGCounter cross-check in [`SGCounter/IO_Omega_Flat_v1/io_probe_receipt.json`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/SGCounter/IO_Omega_Flat_v1/io_probe_receipt.json))
- **Status:** `ALL CHECKS PASSED` (`all_checks_ok: true`)
- **Total Wall-Clock Runtime:** `3.422 s` (`precompute_2d_factors`: `0.164 s`, `IO1`: `0.119 s`, `IO2`: `2.322 s`, `IO3`: `0.144 s`, `IO4`: `0.056 s`, `IO5`: `0.616 s`)
- **Reproduction Command:**
  ```bash
  /home/nothideokuze/VirtualFiles/venv/bin/python3 -B \
    /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/run_io_probes.py
  ```
- **Machine-Verified Receipt:** [`io_probe_receipt.json`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/io_probe_receipt.json)

---

## 1. Suite Inventory

- [`io_common.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/io_common.py): Pure-pulse `b_pulse_z` / `b_pulse_gauss` / `b_pulse_eisen` Square-Cutoff factorizers (`N(\pi)^2 \le N(\alpha)`), `Q1`/`S6` primary decompositions & quadrants, 2D PrimeEX `#021`/`#027`/`#028`/`#029` dehydrators, and `D = 23` `ValidIdealHNF` ideal arithmetic.
- [`probe_io1_imaginary_native_omega_and_char_lock.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/probe_io1_imaginary_native_omega_and_char_lock.py): Complete additivity with 1-bit `Q1` carry, intrinsic `R_G(n)^2 = \chi_{-4}(n)` & `(-1)^{\Omega_E(n)} = \chi_{-3}(n)` character locks, and `V4-L01` 2D LPF cofactor inverse-turn law.
- [`probe_io2_gaussian_bias_and_quarter_turn_euler.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/probe_io2_gaussian_bias_and_quarter_turn_euler.py): Re-evaluation of `C4-GUARD-2` inside $\mathbb{Z}[i]$, 2D quarter-turn Euler product $G_{i,\mathbb{Z}[i]}(s)$ & conjugate-paired energy, `W^2` 2D Gamorial trace identity, and quadrant partial-sum scaling up to `X = 10,000`.
- [`probe_io3_pseudospecies_flattening_final_position.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/probe_io3_pseudospecies_flattening_final_position.py): 2D triadic RSC flattening `\Psi_G(\alpha) = i^{\Omega_G(\alpha)}\cdot\alpha`, 100% global injectivity up to `N = 10,000`, carry-corrected multiplication, and 4-coordinate Voronoi transport on `W = (-5, 5)`.
- [`probe_io4_non_ufd_d23_ideal_omega_and_eisenstein.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/probe_io4_non_ufd_d23_ideal_omega_and_eisenstein.py): Eisenstein `\mu_6`-flattening (`N <= 3,000`) and non-UFD `D = 23` `ValidIdealHNF` Ideal-Omega & Dedekind bias monotonicity.
- [`probe_io5_native_countercases.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/probe_io5_native_countercases.py): Generator-native countercases & formal guardrails `IO-GUARD-1`..`IO-GUARD-5`.
- [`run_io_probes.py`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryNativeOmegaFlattening/run_io_probes.py): Unified runner emitting `io_probe_receipt.json`.

---

## 2. Verified Findings (`IO1`–`IO4`)

### 2.1 `IO1` — Imaginary Native Omega & Intrinsic Character Locks (`0.099 s`)
- **Complete Additivity with 1-Bit `Q1` Carry (`6,241` pairs, `N \le 100`):** `additivity_failures = 0`, `unexpected_carries = 0`, `additivity_carry_i_count = 2,460` (`39.417%` require stripping `u_{cof} = i`).
- **Intrinsic Real-Axis Locks (`0` failures):**
  - `1,000 / 1,000` odd integers (`1..1999`) satisfy $R_G(n)^2 = (-1)^{\Omega_G(n)} = \chi_{-4}(n)$ and $R_G(n) = R_{\mathbb{Z}}(n)\, i^{\Omega_{1\pmod 4}(n)}$ identically (`n = 3`: $\Omega_G = 1, R_G = i \implies -1$; `n = 5`: $\Omega_G = 2, R_G = -1 \implies +1$; `n = 15`: $\Omega_G = 3, R_G = -i \implies -1$).
  - `667 / 667` integers $3 \nmid n \le 1000$ satisfy $(-1)^{\Omega_E(n)} = \chi_{-3}(n)$.
- **2D LPF Cofactor Inverse-Turn (`V4-L01`):** Verified across all `7,853` primary Gaussian elements with `2 \le N(\alpha) \le 10,000` (`lpf_inverse_turn_failures = 0`).

### 2.2 `IO2` — `C4-GUARD-2` Eliminated in $\mathbb{Z}[i]$ & 2D Quarter-Turn Euler Energy (`2.303 s`)
- **Monotone `D_P^{\mathbb{Z}[i]}`:** Across all `302` Gaussian primes up to norm `2,000` in canonical lexicographic order, **`c4_guard_2_recheck_sign_flips = 0`** and **`monotone_descent_failures = 0`**, descending strictly from `0.18381963846782562` at `(1, 1)` to `7.772182323599326e-05` at `(34, 29)` (`N = 1997`) with Euler peel accuracy `max_dp_peel_err = 2.4639345755397804e-51` and inert pairing accuracy `2.6727647100921956e-51`.
- **Quarter-Turn Euler Product & Paired Energy:** Truncated direct sum `G_{i,\mathbb{Z}[i]}(s)` matches Euler product within `1.637e-05` (`s = 2.0`), `1.187e-07` (`s = 2.5`), `7.433e-06` (`2.0 + 3i`), and `3.391e-06` (`2.0 + 6.02095i`); paired energy $G_i(s) G_{-i}(s)$ matches $\zeta_{\mathbb{Q}(i)}(4s)/\zeta_{\mathbb{Q}(i)}(2s)$ to `3.201e-14` (`s = 2.0`) and `2.485e-18` (`s = 2.5`).
- **2D `W^2` Gamorial Odd-Species Identity (`W_G = (1+i)(1+2i)(2+i)(3)`, `3^4 = 81` divisors):** Exact series-vs-divisor match and `v = 0` 2-term collapse both hold with error `2.9316342066392824e-39`; at `R = 4`, `S^{(-1)} = -0.1610183422898172`, `S^{(1)} = 3.6614645175721723`, `O_{W,\mathbb{Z}[i]} = 1.9112414299309948`.
- **Quadrant Sums (`X = 10,000`):** `M_G^{(i)}(10000) = -1423 - 309i` (`M_G_i_re / sqrt(X) = -14.23`), `L_G(10000) = -80`, `M_G(10000) = -4`.

### 2.3 `IO3` — PseudoSpecies Ring Flattening `\Psi_G(\alpha) = i^{\Omega_G(\alpha)}\cdot\alpha` (`0.144 s`)
- **100% Injectivity & Triadic Exactness (`N \le 10,000`):** All `7,854` primary elements satisfy the triadic identity (`triadic_rsc_flattening_failures = 0`), produce `7,854` distinct lattice positions (`injective_100pct = true`, `quadrant_decode_failures = 0`), and obey above-$\sqrt{10000}$ `k = 0` composite extinction (`above_sqrt_u_k0_extinction_failures = 0`).
- **Canonical 9-Way Coarse Classifier (`PseudoExactSpeciesDefinitions.presenceCoarse9Of`):** Fixed the initial Python coarse classifier (caught during Astra's independent `SGCounter` audit) so all `ell >= 1` pure-cube contributors map uniformly to `PS_C` (`11` total `PS_C`: `3` in `Q3` and `8` in `Q4`) matching [`PseudoExactSpeciesDefinitions.lean:22`](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.lean#L22), with all `2,943` occupied norm/species/phase cells matching Astra's `SGCounter` cross-check.
- **Quadrant Distribution:** `Q1`: `1,232` (`\Omega_G \equiv 0 (4)`), `Q2`: `1,829` (`\Omega_G \equiv 1 (4)`), `Q3`: `2,655` (`\Omega_G \equiv 2 (4)`), `Q4`: `2,138` (`\Omega_G \equiv 3 (4)`).
- **Carry-Corrected Product Accounting (`21,904` pairs, `N(\alpha), N(\beta) \le 185`):** `mul_failures = 0` (`13,953` independently cross-checked inside `U = 10,000`), with 1-bit `i`-carry rate `9,282 / 21,904 = 42.376%`.
- **Voronoi 4-Coordinate Transport (`W = (-5, 5)`, `N \le 2,000`):** `1,573` positions (`504` coprime), `voronoi_failures = 0`.

### 2.4 `IO4` — Eisenstein `\mu_6` & Non-UFD `D = 23` `ValidIdealHNF` (`0.055 s`)
- **`\mathbb{Z}[\omega]` (`S_6`, `N \le 3,000`):** `1,815 / 1,815` injective (`0` failures), sector counts `(S0..S5) = (10, 426, 699, 445, 186, 49)`, `961` product pairs (`308` 1-bit `z_6` carries, `0` unexpected carries), `667 / 667` `(z_6^{\Omega_E(n)})^3 = (\chi_{-3}(n), 0)`, and `dp_sign_flips = 0` across all `424` primes (`dp_final = 5.87198e-05`).
- **`D = 23` `ValidIdealHNF`:** `192 / 192` integers (`1..200`, `23 \nmid n`) satisfy exact `ideal_mul_hnf` `== (n, 0, n)` AND `(-1)^{\Omega_{23}((n))} = \chi_{-23}(n)` (`0` failures); across `166` prime ideals up to norm `1,000`, `dp_sign_flips = 0` (`dp_final = 0.0001105973`).

---

## 3. Generator-Native Countercases (`IO5`: `IO-GUARD-1`..`IO-GUARD-5`)

1. **`IO-GUARD-1` (Uncarried Multiplication Quadrant Drift):** Omitting the 1-bit `Q1` carry `u_{cof} \in \{1, i\}` (which occurs **iff** `a.re * b.re <= a.im * b.im`, verified across all `6,241` pairs with `N <= 100`) sends `(2+i)(1+2i)` to `(0, -5)` in `Q4` instead of `(-5, 0)` in `Q3` and corrupts **`2,460 / 6,241` (`39.417%`)** of pairwise products.
2. **`IO-GUARD-2` (Mod-4 Quadrant Co-Occupancy / Squarefree `Omega = 5` Leakage):** `\Psi_G` flattens `(k_G, B_G, \ell_G)` onto `\Omega_G \bmod 4` (`P_B` `(5,0)` and `SQ_A` `(3,4)` both land at norm `25` in `Q3`; `P_A` `(1,1)` and `SQ_A_C_A` `(4,4)` both land on `45°` in `Q2`). Up to `N = 10,000`, `Q2` contains `1,232` `P_A` primes, `592` (`32.367%`) square-bearing (`\mu_G = 0`) elements, **AND `5` squarefree composites with `\Omega_G = 5`** (`(15, 75)` and `(75, 15)` at norm `5,850`, `(45, 75)` and `(75, 45)` at norm `7,650`, `(65, 65)` at norm `8,450`)! Thus a `Q2 + squarefree` decoder still leaks all `5`, proving that pure `P_A` decoding after rotor flattening requires explicit `\Omega_G = 1` / `IsGaussLPF \alpha \alpha` certification. (`Q3` also contains `302 / 2,655` = `11.375%` square-bearing elements.)
3. **`IO-GUARD-3` (Unit-Group Order Lock `w_K = |\mathcal{O}_K^\times|`):** `i \notin \mathbb{Z}[\omega]`, `\zeta_6 \notin \mathbb{Z}[i]`, and `|\mathcal{O}_{\mathbb{Q}(\sqrt{-23})}^\times| = 2` (`\{(-1,0), (1,0)\}`), collapsing `(2,0,1)` (`\Omega=1`) and `(2,0,1)^3 = (8,6,1)` (`\Omega=3`, principal generator `\eta - 2` of norm `8`) to identical sign `-1` unless paired with an external `\mu_4` register.
4. **`IO-GUARD-4` (Conjugate-Swap Blindness vs. Physical Placement & Inert Deletion):** Swapping `(2,1) -> (1,2)` preserves all `302` source norms (`norm_trace_dp_diff = 0.0`, `norm_trace_gi_diff = 0.0`), while at `(3, 4)` the linear and square pulses shift from `[1, 1]` to `[0, 0]`, flipping its decoded flattened address from `(-3, -4)` (`Q3`) to `(-4, 3)` (`Q2`, false `P_A`), and the full `\Psi_G` directional lattice probe jumps by `3.28319` (`theta_1` ratios `1.00000` vs. `9.99990`). Deleting inert primes `p \equiv 3 (4)` leaves `(9, 0)` falsely prime under `b_pulse_gauss` and yields `0` divisors on `(3, 0)`.
5. **`IO-GUARD-5` (Dedekind Pole, `s = 1/2` Liouville Residue, Removable Negative Limits & Non-Principal Norm 2):** `\zeta_{\mathbb{Q}(i)}(s)` restores a simple pole at `s = 1` (residue `\pi/4`, `err = 6.462e-11`), creating a simple pole at `s = 1/2` in `L(\lambda_G, s) = \zeta_{\mathbb{Q}(i)}(2s)/\zeta_{\mathbb{Q}(i)}(s)` (`residue = \pi/(8 \zeta_{\mathbb{Q}(i)}(1/2)) = -0.40274093145296114`), and vanishes at all negative integers (`max_abs = 0.0`) with removable limits `-0.6265954722483942` (`s = -1`), `2.6220742269329036` (`s = -2`), `-28.20861747446898` (`s = -3`), and `577.0619419962169` (`s = -4`); at `D = 23`, `(2,0,1)` is a valid HNF prime ideal with no norm-2 element (`d23_element_norm2_exists = false`).

---

## 4. Scoped Run-3 Lean 4.36 Promotion Targets (`LAW-1`–`LAW-5`)

1. **Pure-Discrete Imaginary Native Omega & Ring Flattening (`LAW-4` Zero-`R`/`C`, Under `< 650` Lines):**
   - Lift `#146` `NativeOmegaV4_QuarterTurnRotor` onto `GaussInt` (`Q1`) and `EisenInt` (`S6`): prove `gaussOmega_mul_with_1bit_carry`, `omegaQuarterTurnRotor_gauss_real_sq_eq_chi4`, `psiGauss_injective_on_Q1`, `psiGauss_triadic_eq_rotor_mul`, and `psiGauss_mul_with_carry`.
   - Upgrade `#148` `NativeOmegaV4_QuarterTurnEulerBridge` to pair `G_{i,\mathbb{Z}[i]}(s) G_{-i,\mathbb{Z}[i]}(s) = \zeta_{\mathbb{Q}(i)}(4s)/\zeta_{\mathbb{Q}(i)}(2s)` and positive monotone `D_P^{\mathbb{Z}[i]} > 0` (`IO-GUARD-1..5` encoded as explicit boundary lemmas).
2. **`D = 23` `ValidIdealHNF` Ideal-Omega Seam (`LAW-4` Pure Discrete):**
   - Extend `GaussianSpeciesRSCAndHNFBridge.lean`'s `ValidIdealHNF` API with prime-ideal list Omega modulo `2` (`\chi_{-23}(n)` lock on principal ideals `(n)`) paired with an external `\mu_4` register (`IO-GUARD-3`/`5`).
