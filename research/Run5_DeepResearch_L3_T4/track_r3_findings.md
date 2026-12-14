# Track `R3` Deep Research Findings: Legendre `Gate G6` & Piggybacked Goldbach `#128`

> **Execution & Hygiene Receipt:**
> - **Manifest:** [MANIFEST_R3.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/MANIFEST_R3.md)
> - **Script:** [track_r3_legendre_goldbach_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_legendre_goldbach_probes.py)
> - **Receipt:** [track_r3_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_receipt.json) (`all_checks_ok: true`, elapsed `1.172 s`, `0` forbidden token hits in Python code, `0` `.lean` edits, `0` `lake`/`lean` calls).

---

## 1. `R3.1`: `T_{z4}` Quadratic Shadow Floor × `G2.53` `κ_+` × `G2.40` Regime-3 × `G2.63` `mixedTriprimeCap` × Pven-Burau (`S ∈ [100..50,000]`)

Using pure integer-division interval marking (`q * ((a + q - 1) // q)` for primes `q ≤ S`, Square Cutoff only), we evaluated the fourth-root rough carrier `T_{z4}` (`z_4 = ⌊√S⌋`, `z_3 = ⌊B^{1/3}⌋`) across `S ∈ {100, 316, 1000, 3162, 10000, 25000, 50000}`:

| `S` | `z_4` | `|T_{z4}|` | `S_1` | `E_pairs` (`bip`/`mid`/`hi`) | `H_1` | `H_2` | `quad_floor` | `\pi_{\mathrm{shell}}` | Capture | `G2.40` Reg-3 Rate | `κ_+` (`cof` / `pairs`) | `κ_g` (`cof`) | `mixed` / `cap_h1_p` |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---|---:|---|
| `100` | `10` | `46` | `31` | `11` (`8/3/0`) | `15` | `37` | `23` | `23` | `100.00%` | `100.00%` | `1.124` / `1.000` | `2.950` | `2 / 6` |
| `316` | `17` | `114` | `73` | `14` (`10/3/1`) | `41` | `69` | `51` | `51` | `100.00%` | `100.00%` | `1.122` / `1.000` | `5.918` | `2 / 14` |
| `1000` | `31` | `309` | `184` | `39` (`27/6/6`) | `125` | `203` | `151` | `152` | `99.34%` | `100.00%` | `1.296` / `1.000` | `7.535` | `3 / 29` |
| `3162` | `56` | `867` | `590` | `159` (`107/39/13`) | `277` | `595` | `383` | `384` | `99.74%` | `100.00%` | `1.584` / `1.000` | `8.011` | `3 / 64` |
| `10000` | `100` | `2408` | `1649` | `481` (`322/103/56`) | `759` | `1721` | `1080` | `1081` | `99.91%` | `100.00%` | `1.840` / `1.000` | `9.757` | `4 / 142` |
| `25000` | `158` | `5460` | `3652` | `997` (`667/221/109`) | `1808` | `3802` | `2473` | `2475` | `99.92%` | `100.00%` | `2.142` / `1.000` | `13.452` | `7 / 262` |
| `50000` | `223` | `10269` | `7004` | `2006` (`1340/439/227`) | `3265` | `7277` | `4603` | `4605` | `99.96%` | `100.00%` | `2.594` / `1.000` | `16.344` | `8 / 422` |

### Key `R3.1` Structural Findings
1. **Intrinsic `T_{z4}` Linear Surplus + `99.34%–99.96%` Quadratic Floor:** Because $\sum_{z_4 < q \le S} 1/q \approx \log 2 \approx 0.693 < 1$, we already observe `S_1 < |T_{z4}|` (`H_1 = |T_{z4}| - S_1 > 0`, `E_pairs_to_break_even_ratio = Infinity`) across ALL 7 scales up to `S = 50,000` (`(S+1)^2 \approx 2.5 \times 10^9`). Adding `+(2/3) E_pairs` via `ShellShadowMoments` (`⌈(H_2 + 2 H_1)/3⌉`) annihilates all `m = -2` triples (`666` triples at `S = 50,000`, which caused naive linear+pair IE to overshoot `pi_shell` by `+666`) and loses only `⌈k_hist[2]/3⌉` (`8` -> `2` primes out of `4,605` at `S = 50,000`, capture `99.9566%`).
2. **`100%` Exact `G2.40` Regime-3 Equivalence on `E_pairs(T_{z4})`:** Every pair `{p < q} ⊆ (z_4, S]` dividing `n ∈ T_{z4}` satisfies `p q ≥ (z_4 + 1)^2 > S`, hence `k_cof = n / (pq) ≤ S < (z_4 + 1)^2`. Since `n` is `z_4`-rough and `p q ≤ S^2 < n`, `k_cof` lies strictly in `G2.40` Regime 3 (`z_4 < k_cof < (z_4 + 1)^2`), forcing **`k_cof` to be prime `100.00%` of the time** (`2,006 / 2,006` at `S = 50,000`).
3. **`LEG-GUARD-03/04` Immunity (`G2.53`):**
   - On active `(p, q)` pairs, **`max_pair_weight = 1`** and **`κ_+(pairs) = 1.0000`** identically at every scale `S = 100..50,000`.
   - On Regime-3 cofactors `k ∈ (z_4, S]`, stripping empty geometric slots keeps `κ_+(cof) ∈ [1.124, 2.594]`, whereas `κ_g(cof) = (C_g / C_+) κ_+` inflates to `16.344` (`C_g / C_+ = 5085 / 807 = 6.30×` at `S = 50,000`).
4. **Pven-Burau Conservation & Gap Envelope:** Across all 7 scales, `pi_shell + sum(odd_pven_counts) == S` identically (`2,318` active odd Pven owners at `S = 50,000`; `max_odd_composite_gap = 73` vs `max_tz4_gap = 13`).

---

## 2. `R3.2`: `GRH33` `L^2 / L^4 / L^6` Fejér & `C¹` Hann (`GRH28`) Moments × `ShellIndexSlack` `S^{1/20}`

Evaluated across `S ∈ [100..4000]` (`n_max = 16,008,001`) at anchors `S_0 ∈ {256, 512, 1024, 2000}` over `H = ⌊S_0^θ⌋` (`θ ∈ {0.25, 0.50, 0.75}`) and dyadic blocks (`θ = 1.0`):

- **Global `L^2`, `L^4`, `L^6` Hann / Fejér Ratios (`S = 100..4000`):**
  `L^2_hann / L^2_fej = 1.1456` (matching the analytic window norm ratio `(3/8)/(1/3) = 9/8 = 1.125`), `L^4_hann / L^4_fej = 1.2829`, `L^6_hann / L^6_fej = 1.3670`. (Both kernels have integral `S + 1/2`; Hann's $C^1$ cubic Mellin decay `(1 + |γ|δ)^{-3}` suppresses high-frequency zero tails while increasing low-frequency $L^2$ mass by `9/8`.)
- **Selected Window Table (`S_0 = 1024` & `S_0 = 2000`, `S_0^{1/20} = 1.4142` & `1.4624`):**

| `S_0` | Block (`θ`, `H`) | Kernel | `L^2 / (S log S)` | Kurtosis `L^4 / L^{2,2}` | Hyper-flatness `L^6 / L^{2,3}` | `N_exc` (`L^2`) | `N_exc` (`L^4`) | `N_exc` (`L^6`) | Clears `S^{1/20}` (`L^2 / L^4 / L^6`) |
|---:|---|---|---:|---:|---:|---:|---:|---:|:---:|
| `1024` | `0.25` (`H=5`) | Fejér | `0.1004` | `1.758` | `3.515` | `0.0035` | `4.31e-6` | `6.03e-9` | `T / T / T` |
| `1024` | `0.50` (`H=32`) | Fejér | `0.5018` | `3.319` | `16.497` | `0.1120` | `0.00130` | `2.26e-5` | `T / T / T` |
| `1024` | `0.75` (`H=181`) | Fejér | `0.5841` | `3.227` | `18.073` | `0.7374` | `0.00969` | `2.21e-4` | `T / T / T` |
| `1024` | `dyadic` (`H=1024`) | Fejér | `0.8174` | `3.073` | `16.473` | **`5.8376`** | `0.10228` | `0.00313` | **`F` / `T` / `T`** |
| `1024` | `dyadic` (`H=1024`) | `C¹` Hann | `0.9360` | `3.142` | `17.114` | **`6.6852`** | `0.13715` | `0.00488` | **`F` / `T` / `T`** |
| `2000` | `0.50` (`H=44`) | Fejér | `0.5434` | `2.298` | `7.238` | `0.0925` | `0.00045` | `2.96e-6` | `T / T / T` |
| `2000` | `0.75` (`H=299`) | Fejér | `0.4792` | `2.731` | `11.137` | `0.5542` | `0.00281` | `2.12e-5` | `T / T / T` |
| `2000` | `dyadic` (`H=2000`) | Fejér | `0.7504` | `3.387` | `23.213` | **`5.8043`** | `0.05705` | `0.00113` | **`F` / `T` / `T`** |
| `2000` | `dyadic` (`H=2000`) | `C¹` Hann | `0.8597` | `3.293` | `20.964` | **`6.6499`** | `0.07281` | `0.00154` | **`F` / `T` / `T`** |

### Honest Guardrail Assessment (`RH-GUARD-24`, `R5-GUARD-L1`, `R5-GUARD-L1-L4`)
- **Dyadic `L^4`/`L^6` vs `RH-GUARD-24`:** Empirically, `L^4` (`N_exc_L4 = 0.057–0.383`) and `L^6` (`N_exc_L6 = 0.001–0.047`) clear BOTH `1.0` and `ShellIndexSlack` `S^{1/20}` on every tested dyadic and short window (`0` empirical exceptional shells), whereas dyadic `L^2` fails both (`N_exc_L2 = 4.67–6.69 > S^{1/20}`), matching `RH-GUARD-24`.
- **Locked Guardrail `R5-GUARD-L1-L4`:** On dyadic windows (`H = S`), GUE/Gaussian `L^4` (and even RH + Selberg clustering) yields `N_exc_L4 = O((log S)^4 / S) → 0` (clearing `S^{1/20}` and `1`!). However, on short windows `H = S^θ` with `θ < 1/3`, without off-diagonal / pair-correlation cancellation, uncancelled coherent bins of width `S / H` still permit worst-case `L^4` growth exceeding `S^4`. Thus **dyadic `L^4`/`L^6` + `ShellIndexSlack` `S^{1/20}`** is a viable conditional/analytic target (closing `N_exc < 1` via `L^4`), whereas bare short-window `L^4` (`θ < 1/3`) hits `R5-GUARD-L1-L4`.

---

## 3. `R3.3`: Piggybacked Goldbach `#128` Reflected Square Shells Across All 6 Mod-12 Rails

Tested across 18 even targets (`base_e ∈ {10008, 100008, 1000008}`, stepping `+2` across all 6 Mod-12 rails `E00, E02, E04, E06, E08, E10`) on reflected square shells `S = ⌊√(0.75 · base_e)⌋` (`S ∈ {86, 273, 866}`), strictly pure `PA-PA`:

- **`18 / 18` Reflected Shells Strictly Certified with `100.00%` Capture:** Across every single Mod-12 rail and all 3 scales, the `T_{z4}` `m = -2` quadratic triple-annihilating shadow floor `⌈|T_E| - S_1(T_E) + (2/3) E_pairs(T_E)⌉` recovered **`100.00%`** (`min_quad_capture_ratio_across_18_shells = 1.0000`) of all `PA-PA` pairs `G_shell`, annihilating every `m = -2` triple (up to `3` triples in `E04` at `E = 1,000,012`) and matching `#128.8` `z_3`-linear budgets `18 / 18`.
- **Signed Mirror Borrow & Reduced `F37`:** `3,440 / 3,440` signed mirror borrow triples `(q_e - q_n - b, r_e - r_n + d·b)` matched `pure_divmod(E - n, d)` identically; `5,438 / 5,438` `G2.56` reduced `F37` congruence and `k`-step lift checks passed identically.
- **Honest Guardrail `R5-GUARD-GB1` (`+2` Shift Mod-3 Rail Flip):** Across the `15` `+2` transitions (`E -> E + 2`), `all_15_plus2_shifts_positive_retention` was **`false`** because **`E02 -> E04`** (`2 → 1 mod 3`) and **`E08 -> E10`** (`2 → 1 mod 3`) invert the surviving `mod 3` residue class (`n ≡ 1 mod 3` vs `n ≡ 2 mod 3`), causing `100%` of `W0` winners to be blocked by `q = 3` (`B_head_le_z4 == blocked_B_set`, `retained_survivors = 0`). Meanwhile, `E00 -> E02`, `E04 -> E06` (at `10^5, 10^6`), and `E06 -> E08` retain positive old winners (`1–4` pairs), and `+6` shifts preserve `E mod 3` universally.

---

## 4. Concrete Run-6 Lean-Ready Candidate Specs (`LAW-4`/`LAW-5` Compliant)

1. **Candidate Spec `L3-A` (`T_{z4}` Quadratic Shadow Floor + `G2.40` Regime-3 + `G2.53` `κ_+` Unification — Pure Discrete `ℕ`/`ℤ`/`ℚ`):**
   - **File target:** `Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndRegime3.lean` (`< 500` lines, `0` `ℝ`/`ℂ`).
   - **Core theorems:**
     1. Prove on `legendreFourthRootCarrier S` (`S ≥ 1`) that every `n ∈ T_{z4}` has `k(n) ≤ 3` (`BP_2` prime factors in `(⌊√S⌋, S]`) and `((H_2 + 2 H_1) / 3) ≤ |primes|`, i.e. `3 * (|T_{z4}| - S_1) + 2 * E_pairs ≤ 3 * π((S^2, (S+1)^2))` (annihilating `m = -2` triples without losing `hCube` generality, unifying `ShellShadowMoments.lean` + `FourthRootBipartiteLegendreIdentity.lean`).
     2. Prove **all-`S` `G2.40` Regime-3 Pair-Cofactor Primality Theorem**: for every `(p, q)` with `⌊√S⌋ < p < q ≤ S` dividing `n ∈ T_{z4}`, `k_cof = n / (p * q)` satisfies `⌊√S⌋ < k_cof < (⌊√S⌋ + 1)^2` and `Nat.Prime k_cof`.
     3. Wire `G2.53`'s `active_support_kappa_decoupling_and_leg_guard_03_04` to `E_pairs(T_{z4})` over active Regime-3 cofactors `C_pos` (`LEG-GUARD-03/04` immune).
2. **Candidate Spec `L3-B` (Reflected Square-Shell Goldbach `#128` Quadratic Floor + Signed Mirror Borrow + `G2.56` Mod-6 Rail Shift — Pure Discrete `ℕ`/`ℤ`):**
   - **File target:** `Goldbach/Research/PairedContinuation/GoldbachReflectedFourthRootShadowBridge.lean` (`< 450` lines, `0` `ℝ`/`ℂ`).
   - **Core theorems:**
     1. Specialize `L3-A`'s `T_{z4}` quadratic shadow floor to `T_E = {n ∈ T_{z4} : n < E ∧ Nat.Prime (E - n)}`, yielding `HasGoldbachPair E` whenever `0 < 3 * (|T_E| - S_1(T_E)) + 2 * E_pairs(T_E)` (strictly stronger than `z3`-linear `#128.8` when `m = -2` triples exist).
     2. Connect `mkReflectedWaveAddress` (`Mod12SquareImmunityAndF37.lean`) to `G2.56`'s `goldbach_reduced_f37_shift_congruence_exact` and formalize the exact **Mod-3 Disjointness Obstruction (`R5-GUARD-GB1`)** on `E02 -> E04` / `E08 -> E10` `+2` shifts vs `+6` same-rail retention.
3. **Candidate Spec `R3-C` (`GRH33` + `GRH28` Dyadic `L^4` Moment & `ShellIndexSlack` `S^{1/20}` Bridge — Analytic `RiemannHypothesis/Research/`):**
   - **File target:** `RiemannHypothesis/Research/SmoothedLegendreL4MomentAndShellSlackBridge.lean` (`< 650` lines).
   - **Core theorems:**
     1. Formalize the `L^4` Markov exceptional-shell bound `Bad.card ≤ (∑_{S ∈ S_set} err(S)^4) / margin_min^4` (`GRH33.4a` upgrade), showing `∑_{S ∈ [X, 2X)} err(S)^4 < margin_min^4` clears `RH-GUARD-24` and discharges `Legendre` on `[X, 2X)` (`Bad = ∅`).
     2. Connect `N_exc < S^{1/20}` (`ShellIndexSlack.shell_slack_twentieth_power`) to guarantee at least one occupied shell in every BHP-admissible `[S, S + S^{1/20}]` window, while explicitly guarding `θ < 1/3` (`R5-GUARD-L1-L4`).
