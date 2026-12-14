# Findings — Run 8 Track `R8-T1`: Legendre `R11` Dual-Ring Zero-Jump Filter, 3-Channel RSC Shell Energy & Non-Circularity Audit

- **Script & Receipt:** `probe_r8_t1_legendre_r11_3ch.py` $\to$ `receipt_r8_t1.json` (`elapsed_seconds = 4.120 s`, `all_checks_ok = true`, `audit_passed = true`, `total_forbidden_hits = 0` across all 4 owned files).
- **Native Operator Receipts (`> 0` everywhere):** `tdm_endpoint_pulse_calls = 721,034`, `b_pulse_vec_checks = 79,744`, `b_pulse_gauss_checks = 1,401`, `b_pulse_eisen_checks = 726`, `col_lattice_clock_checks = 1,655`, `poisson_bandpass_h_checks = 991`, `wave_shear_coord_checks = 18`, `quarter_turn_rotor_checks = 615,396`, `endpoint_sum_from_to_checks = 1,846,473`, `rsc_3ch_telescope_checks = 615,390`, `parseval_e2q_checks = 36`, `osp06_g269_checks = 12`.

---

## 1. `S >= 4` Sharpness Lock & `#8` Cross-Ordering on `T_{z4}(S)`

Tested across `S in {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 25, 50}`:
- **Parity lock (`S >= 4`):** For `S in {1, 2, 3}`, `z_4 = floor(sqrt(S)) = 1`, so `T_{z4}(S)` admits even elements (`all_odd = false`). For all `S >= 4`, `z_4 >= 2` forces every element of `T_{z4}(S)` to be odd (`all_odd = true`, `0` exceptions).
- **Identity `#8` hyperbola cross-ordering (`p_a < p_c => p_d < p_b`):** Holds with `0` exceptions for odd semiprimes across all `S >= 1`, and for **all** semiprimes including `p = 2` for every `S >= 4`. At `S = 3`, `10 = 2 * 5` and `15 = 3 * 5` exhibit the exact `p = 2` exception (`2 < 3` yet `5 < 5` fails, because `3^2 / 2 < 5 < 4^2 / 3`).
- **Identity `#7` `[S/2, S]` high-band double-hits:** `0` triple hits for all `S >= 4`. Every `Omega = 2` semiprime double-hit gives Twin Prime cofactors `(p_a, p_a + 2)`, and every general `T_{z4}` double-hit for `S >= 4` forces consecutive odd `z_4`-rough cofactors `(c_a, c_a + 2)` — explicitly catching the composite cofactor pair `(9, 11)` (`27 = 3 * 9`, `33 = 3 * 11`) at `S = 5`.

---

## 2. Task 1 — Per-Rail `(DeltaOmega_{Z[i]}, DeltaOmega_{Z[omega]})` Distribution & `R11` Zero-Jump Filter

For any integer $n$ coprime to $6$:
$$\Delta\Omega_{\mathbb{Z}[i]}(n) = \sum_{\substack{p \mid n \\ p \equiv 1 \pmod 4}} v_p(n), \qquad \Delta\Omega_{\mathbb{Z}[\omega]}(n) = \sum_{\substack{p \mid n \\ p \equiv 1 \pmod 3}} v_p(n), \qquad \Delta_{\mathrm{joint}}(n) = \Delta\Omega_{\mathbb{Z}[i]}(n) + \Delta\Omega_{\mathbb{Z}[\omega]}(n).$$
On `R11` ($n \equiv 11 \pmod{12}$), `Delta_joint(n) = 0` forces every prime factor $p \mid n$ to satisfy $p \equiv 11 \pmod{12}$, so $n \equiv (-1)^{\Omega(n)} \equiv 11 \pmod{12}$ requires **$\Omega(n)$ to be odd**. Hence **all semiprimes ($\Omega = 2$) are 100% excluded (`0` exceptions)**.

### 2.1 Legendre Shells `(S^2, (S+1)^2)` for `S in {50, 100, 316, 1000, 3162, 5000}`

| `S` | `|T_{z4}|` | `pi_shell` | `R11` Total | `R11` Semiprimes (`R11_sm*R1_lg` / `R1_sm*R11_lg` / `R5*R7`) | `R11 /\ Delta_joint=0` Total | Primes | Semiprimes | `P-3` / `C_A` / `P_SQ` | `R11` Zero-Jump Purity | `C_asym_split / (A+C)` Full `T_{z4}` | `C_asym_split / (A+C)` `R11` Only |
|---:|---:|---:|---:|---|---:|---:|---:|---|---:|---:|---:|
| `50` | `24` | `11` | `7` | `3` (`2 / 0 / 1`) | `4` | `4` | **`0`** | `0 / 0 / 0` | **`1.000000`** | `0.804683` | `1.073213` |
| `100` | `46` | `23` | `12` | `2` (`0 / 1 / 1`) | `9` | `8` | **`0`** | `0 / 0 / 1` | **`0.888889`** | `0.764572` | `1.141055` |
| `316` | `114` | `51` | `29` | `17` (`5 / 3 / 9`) | `11` | `11` | **`0`** | `0 / 0 / 0` | **`1.000000`** | `0.863850` | `1.316496` |
| `1000` | `309` | `152` | `77` | `32` (`10 / 5 / 17`) | `41` | `40` | **`0`** | `1 / 0 / 0` | **`0.975610`** | `0.876336` | `1.316680` |
| `3162` | `867` | `384` | `218` | `101` (`30 / 26 / 45`) | `103` | `102` | **`0`** | `1 / 0 / 0` | **`0.990291`** | `0.922610` | `1.353931` |
| `5000` | `1297` | `613` | `324` | `154` (`40 / 33 / 81`) | `151` | `149` | **`0`** | `2 / 0 / 0` | **`0.986755`** | `0.930942` | `1.344158` |

At `S = 5000`, prime-location `(Delta_i, Delta_w)` peaks separate cleanly by rail:
- `R1`: `(1,1)` = `169`, `(2,0)` = `41`, `(0,0)` = `35`, `(0,2)` = `35`, `(2,2)` = `33`, `(3,1)` = `5`, `(1,3)` = `2`, `(3,3)` = `1` (`(0,0)` is 100% `R11*R11` composites).
- `R5`: `(1,0)` = `153`, `(0,1)` = `79`, `(2,1)` = `76`, `(1,2)` = `10`, `(3,2)` = `4`, `(3,0)` = `2`.
- `R7`: `(0,1)` = `162`, `(1,0)` = `78`, `(1,2)` = `74`, `(2,1)` = `10`, `(0,3)` = `2`, `(2,3)` = `2`.
- `R11`: `(1,1)` = `154` (all semiprimes), `(0,0)` = `151` (`149` primes + `2` `P-3` triprimes, `0` semiprimes), `(2,2)` = `13`, `(0,2)` = `4`, `(2,0)` = `2`.

### 2.2 Prime-Square Shells `[P_n^2, P_{n+1}^2)` for `P_n <= 2,000` (`303` Shells, `[4, 4,012,009)`)

- **Total `T_{z4}` elements:** `612,739` (`R1 = 153,184`, `R5 = 153,173`, `R7 = 153,178`, `R11 = 153,174`, `other = 30` from `P_n in {2, 3, 5, 7}`).
- **`R11` semiprimes:** `73,117` total (`(1,1)`), with **`0` semiprimes in `R11 /\ Delta_joint = 0`** (`0` exceptions across all `303` shells).
- **`R11 /\ Delta_joint = 0` composition (`71,805` survivors):**
  - Primes (`P_A`): `71,024` (**`98.9123%` purity**)
  - `P-3` triprimes (`P_B`, $\Omega = 3$): `523` (`0.7284%`)
  - `P_SQ` semicubes (`p_1^2 p_2`, $\Omega = 3$): `250` (`0.3482%`)
  - `C_A` prime cubes (`p^3`, $\Omega = 3$): `8` (`0.0111%`)
  - Higher odd ($\Omega \ge 5$): `0`

---

## 3. Task 2 — 3-Channel Cross-Species RSC Telescoping `(tR, tS, tC)`

- **Identity `#131` `#2` & Shell-Span Check:** Across all `303` prime-square shells (`P_n <= 2,000`), `P_{n+1}^2 - P_n^2 = 2 * endpointSumFromTo(P_n, P_{n+1}) - (P_n + P_{n+1})` holds identically with zero `N`-underflow, matching the shell-endpoint `(1, P_n, 1) -> (1, P_{n+1}, 1)` RSC step `(tR, tS, tC) = (0, P_{n+1}^2 - P_n^2, 0)`.
- **Consecutive `T_{z4}` Telescoping (`N_B - N_A = tR + tS + tC`):** Verified `615,390 / 615,390` times with zero discrepancy and zero `N`-underflow.
- **Bipolar Square/Cube Spike Phenomenon:** Whenever a consecutive `T_{z4}` step enters or exits a non-squarefree element (`S > 1` or `C > 1`), `tR` and `tS` (or `tC`) undergo near-exact `O(N_B)` cancellation: e.g. at `S = 5000`, `steps_tS_nonzero = 8 / 1296` (`0.617%`), `steps_tC_nonzero = 0`, yet `L1_share_tR = 0.500000`, `L1_share_tS = 0.500000`, and `bipolar_amp_ratio = sum(|tR|+|tS|+|tC|) / sum(dN) = 1.366e9`!
- **Prime-Rich vs. Wide-Gap Sub-Windows (`P_n <= 2,000`):**
  - *Uncontrolled (`P_n >= 11`):* Raw `top_quartile_prime_density` (`mean_prime_density = 0.091924`) shows `frac_steps_tS_nonzero = 0.032467` vs. `0.009794` in `bottom_quartile_prime_density` (`0.066874`), but this is confounded by scale (`P_n` smaller $\implies$ higher `1/log(P_n^2)` and higher `1/P_n` square density + fixed `P_n^2` shell-start anchor).
  - *Scale-controlled (`P_n >= 500`):* Comparing `twin_gap_2` (`37` shells) vs. `wide_gap_ge_16` (`14` shells) and `bottom_quartile_Tz4_prime_frac` (`52` shells, `0.452684`) vs. `top_quartile_Tz4_prime_frac` (`52` shells, `0.474404`):

| Scale-Controlled Group (`P_n >= 500`) | Shells | `mean_prime_density` | `mean_prime_frac_Tz4` | `frac(tS != 0)` | `frac(tC != 0)` | `L1_share_tR` | `L1_share_tS` | `L1_share_tC` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `twin_gap_2` | `37` | `0.069471` | `0.462433` | `0.012437` | `0.000000` | `0.500000` | `0.500000` | `0.000000` |
| `wide_gap_ge_16` | `14` | `0.068557` | `0.462048` | `0.010649` | `0.000049` | `0.500000` | `0.415145` | `0.084855` |
| `bottom_quartile_Tz4_prime_frac` | `52` | `0.068439` | `0.452684` | `0.011820` | `0.000029` | `0.500000` | `0.477698` | `0.022302` |
| `top_quartile_Tz4_prime_frac` | `52` | `0.071958` | `0.474404` | `0.012681` | `0.000074` | `0.500000` | `0.495379` | `0.004621` |

  **Conclusion on Task 2:** Once $1/\log(P_n)$ scale drift is controlled (`P_n >= 500`), `(tR, tS, tC)` channel concentration **does not robustly separate** prime-rich vs. wide-gap sub-windows (`frac(tS != 0) ~ 1.1%–1.3%` across all groups, `L1_share_tR = 0.500` everywhere, and `L1_share_tC` simply reflects rare isolated `C_A` cube spikes).

---

## 4. Task 3 — Non-Circularity Audit (`R8-GUARD-MIG1`)

Can `Delta_joint(n) = 0` on `T_{z4}(S) /\ R11` be detected or bounded **non-circularly** (without reading unknown prime factorizations inside `(S^2, (S+1)^2)`)?

1. **Exact Jacobi / `#146` Rotor Parity Lock (`0` exceptions across all `S` and all `303` shells):**
   On `R11`, quadratic reciprocity locks $\left(\frac{-1}{n}\right) = -1$ and $\left(\frac{-3}{n}\right) = -1$, forcing:
   $$\Delta\Omega_{\mathbb{Z}[i]}(n) \equiv \Delta\Omega_{\mathbb{Z}[\omega]}(n) \equiv \Omega(n) - 1 \pmod 2 \implies \Delta_{\mathrm{joint}}(n) \equiv 0 \pmod 2 \quad \text{identically.}$$
   Therefore, `#146` `omegaQuarterTurnRotor` (`i^Omega`) and `Delta_joint(n)` carry the **exact same parity bit** on `R11`: distinguishing `Delta_joint(n) = 0` (primes / `R11`-only `Omega=3`) from `Delta_joint(n) = 2` (`Omega=2` semiprimes) point-by-point without factoring `n` is **strictly equivalent to resolving Liouville parity $(-1)^{\Omega(n)}$** (`R8-GUARD-MIG1`).
2. **2D `H_{pi,e}` Bandpass & `ColumnLatticeClock` Test (`S = 316`, `29` `R11` elements):**
   - `prefix_b_pulse_nonzero_hits_on_R11 = 0`: For all prefix split primes $N(\pi) \le z_4$, `b_pulse_gauss` and `b_pulse_eisen` vanish identically on `T_{z4} /\ R11`, making `H_{pi,1}((n, 0)) == -1` and `H_{pi,2}((n, 0)) == 0` constant everywhere (`0` separation).
   - Over `Q_band = (z_4, S]`, `ColumnLatticeClock` matches split-prime divisibility `29 / 29` (`5 / 5` `DC = 0` 2D cell checks), yet screening ONLY `{R1, R5, R7}` primes in `Q_band` STILL misses **`R11_small * R1_large` (`> S`) semiprimes**: `2 / 3` (`66.7%`) at `S=50`, `5 / 17` (`29.4%`) at `S=316`, `10 / 32` (`31.25%`) at `S=1000`, `30 / 101` (`29.7%`) at `S=3162`, and `40 / 154` (`26.0%`) at `S=5000`.
3. **Aggregate `#125` `parsevalE2Q` + `G2.69` `OSP-06` Status:**
   While full `T_{z4}(S)` satisfies `C_asym_parseval_split / (A_supply + C_credit) = 0.765..0.931 < 1` across `S = 50..5000`, restricting `OSP-06` to `T_{z4}(S) /\ R11` alone degrades `C_asym_parseval_split / (A_supply + C_credit)` to `1.073..1.354 > 1` (since `A_supply` shrinks by `4x` while `sqrt(|Q| * E2)` shrinks only by `~1.7x`).
4. **Honest Verdict (`R8-GUARD-MIG1`):** `R11 /\ Delta_joint = 0` is an exact, zero-exception **structural** semiprime-exclusion theorem (`0 / 73,117` exceptions) suitable for a pure-discrete Lean 4.36 module (`LAW-4`), **not** a non-circular pointwise prime detector bypassing `Q_band` divisibility or `R7-GUARD-L2`.
