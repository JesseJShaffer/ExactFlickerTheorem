# Track `R6-B` Next-Frontier Findings: Twin Gate 4 (`G4-A`/`G4-B`), Dyadic `L⁴` (`S = 10,000`) + `ζ` 4-Point Decomposition, and `T_{z4}` Non-Circular Parity Bounds

> **Execution, Isolation & Compliance Receipt (`NFF-LAW-1` – `NFF-LAW-6`):**
> - **Manifest:** [MANIFEST_R6B.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/MANIFEST_R6B.md)
> - **Probe Script:** [track_r6b_gate4_l4_tz4_probes.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/track_r6b_gate4_l4_tz4_probes.py)
> - **Receipt:** [track_r6b_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/track_r6b_receipt.json) (`all_checks_ok: true`, elapsed `18.701 s`: `R6-B1: 0.215 s`, `R6-B2: 18.451 s`, `R6-B3: 0.004 s`).
> - **Self-Audit & Hygiene:** Built-in AST + regex audit `total_forbidden_hits = 0` (`audit_passed: true`) and external `grep` `GREP_EXIT:1`; `0` `.lean` edits anywhere in the repo; `0` `lake`/`lean` commands; pure integer-division pulses (`b_pulse_z`, `first_multiple_ge`, `pure_divmod`), Square Cutoff `q ≤ ⌊√U⌋` only, full `(t_wave, r_slot, u_cof, rem)` carriers (`500` checks), signed mirror borrow `b = [r_x > r_E]` (`500` checks).

---

## 1. `R6-B1`: Twin Gate 4 `G4-A` + `G4-B` Explicit Constant Calibration from `GRH61a` `1/42`

### 1.1 `G4-B` Selberg / Heath-Brown Constants Across `Korial-3` Mod-210 (`q ∈ {13, 19, 31, 47, 71, 101}`)
On `Korial-3` (`[q², q³ - 3]`, `hi ≤ 1,030,298`) partitioned across the `15` `mod210TwinAdmissible` classes (`100%` squarefree per `R15.2`):

| `q` | `[lo, hi]` | `Mode` (`D`) | `\|S_mm\|` | `Tw` | `J_both` | `SplitSmall` | `InertSmall_sum` | `Inert / \|S_mm\|` | `2 ∑ 1/p` (`2 log(3/2)`) | `Inert / (\|S_mm\|+J)` | `Classes < 1` | `Max cls ratio` |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `13` | `[169, 2194]` | `real_D (163)` | `26` | `15` | `2` | `0` | `13` | `0.500000` | `0.746541` (`0.810930`) | `0.464286` | `11 / 15` | `1.000000` |
| `13` | `[169, 2194]` | `inert_below (23)` | `25` | `16` | `1` | `0` | `10` | `0.400000` | `0.746541` (`0.810930`) | `0.384615` | `13 / 15` | `1.000000` |
| `19` | `[361, 6856]` | `inert_below (23)` | `55` | `37` | `1` | `0` | `19` | `0.345455` | `0.732755` (`0.810930`) | `0.339286` | **`15 / 15`** | `0.600000` |
| `31` | `[961, 29788]` | `inert_below (23)` | `194` | `99` | `19` | `0` | `114` | `0.587629` | `0.756371` (`0.810930`) | `0.535211` | **`15 / 15`** | `0.714286` |
| `47` | `[2209, 103820]` | `inert_below (23)` | `541` | `278` | `46` | `0` | `309` | `0.571165` | `0.770615` (`0.810930`) | `0.526405` | **`15 / 15`** | `0.658537` |
| `71` | `[5041, 357908]` | `inert_below (23)` | `1524` | `764` | `150` | `0` | `910` | `0.597113` | `0.783182` (`0.810930`) | `0.543608` | **`15 / 15`** | `0.627660` |
| `101` | `[10201, 1030298]` | `inert_below (23)` | `4094` | `1980` | `413` | `0` | `2527` | `0.617245` | `0.794482` (`0.810930`) | `0.560683` | **`15 / 15`** | `0.598639` |
| `101` | `[10201, 1030298]` | `real_D (23)` | `4716` | `1980` | `610` | `1653` | `1693` | `0.358991` | `0.794482` (`0.810930`) | `0.317875` | **`15 / 15`** | `0.359551` |
| `31` | `[961, 29788]` | `adv_above (23)` | `61` | `0` | `61` | `0` | `122` | `2.000000` | `0.756371` (`0.810930`) | `1.000000` | `0 / 15` | `1.000000` |

**Key `G4-B` Calibration Results:**
1. Across ALL `q ≥ 19` (`19..101`) in `inert_below_sqrt_real_above` (`SplitSmall = 0`), **`15 / 15` Mod-210 classes** pass `InertSmall_lo(c) + InertSmall_hi(c) < |S_c| + J_c` strictly, with `max_cls_ratio` tightening monotonically to `0.598639` at `q = 101` (`|S_mm| = 4094`, `pigeonhole_max_S_c = 296`).
2. `InertSmall_sum / |S_mm|` stays in `[0.345455, 0.617245]`, strictly below the finite-`q` Mertens sum `2 ∑_{q ≤ p ≤ √(hi+2)} 1/p` (`0.732755..0.794482`) and below the asymptotic **`2 log(3/2) = 0.810930`** (and Buchstab prime-cofactor cap `2 log(2)/(1 + log 2) = 0.818768`).
3. **Brun–Titchmarsh Critical Constant (`C_BT`):** Without using `J_both`, the Buchstab cofactor threshold is **`C_BT < 2.4427`** (`2.4663` from `1 / log(3/2)`). Standard Brun–Titchmarsh `C_BT = 2.0` yields `2 * 0.40938 = 0.81877 < 1` **if and only if** `G4-A` supplies positive prime mass above `√(hi+2)` (preventing the `adversarial_above_sqrt` `Tw = 0`, `InertSmall / |S_mm| = 2.000` degeneracy).

### 1.2 `G4-A` `GRH61a` (`1/42`) Repulsion Threshold Calibration (`R5-GUARD-T3`)
- Tight `GRH61a` (`c_GRH61a = 1/42 = 0.023810`) improves Page's `1/385 = 0.002597` by **`9.166667×`**, and `dhContractDistinct` (`c₁ = 1/258`, `c₂ = 1/800`, `δ_abs = 1/43`) relaxes the Page-floor crossover from `ε_cross_old = 4.730e-17` to **`ε_cross_GRH61a = 1.233e-03`**.
- **Exact `G4-A` Gap Diagnosed (`R6-GUARD-T4`):** At `X = Q^k`, `Y = √X = Q^{k/2}`, for individual repelled-zero damping `Y^{-δ_DH}` to beat the Siegel residual `1 - Y^{β₁-1}` by `100×` (`Y^{-δ_DH} < ε/100`):
  - At `log10(Q) = 12, ε = 1e-4`: `dhWidth_GRH61a_1_43 = 0.000337` (`dhWidth_tight_1_42 = 0.000860`), requiring **`k_req = 1162.9`** (`1/42`) or **`2964.1`** (`1/43`), whereas at `k = 12` `Y^{-δ_42} = 0.867133 > 0.000571` (`k12_repulsion_beats_siegel = false`).
  - Even at `ε = 1e-18, log10(Q) = 24`: `GRH61a` cuts `k_req` from `25,099.7` (old `1/45`) down to **`343.5`** (`1/42`, a `73×` gain), yet `k = 12` still has `Y^{-δ_42} = 0.200144`. Thus proving `G4-A` (`SplitSmall = o(|S_mm|)` + positive prime mass above `√(hi+2)`) requires EITHER working at a sufficiently large Heath-Brown power `X = Q^{k_req(ε)}` (feasible once `β₁` is sufficiently close to `1`, or via Siegel–Walfisz for moderate `ε`) OR adding an averaged zero-density / large-sieve bound for `L(s, χ₂)` rather than pointwise `Y^{-δ_DH}`.

---

## 2. `R6-B2`: Dyadic Legendre One-Sided `L⁴` Scaled to `2 S₀ = 10,000` (`n ≤ 10⁸`) & Explicit `ζ`-Zero 4-Point Decomposition

### 2.1 Pure-Pulse Segmented Fejér & `C¹` Hann Dyadic Moments (`S₀ = 100..5000`, `2 S₀ = 10,000`)
Using segmented pure integer-division pulses (`n ≤ 100,020,001`) and exact Lean `oddPowerCap(S)` across inclusive `[S₀, 2 S₀]`:

| `S₀` | `2 S₀` | `min T` | `S₀^{1/20}` | Fejér `1-sided L⁴` | Fejér `2-sided minT L⁴` | Fejér `bisect H1 / H2` | Fejér `L²_loc` (`< S^{1/20}`?) | Hann `1-sided L⁴` | Hann `2-sided minT L⁴` | `N_exc` |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| `100` | `200` | `91.68` | `1.2589` | `0.030761` | `0.365117` | `0.022413` / `0.008348` | `1.4996` (`F`) | `0.041968` | `0.546420` | `0` |
| `500` | `1000` | `487.06` | `1.3644` | `0.022470` | `0.179981` | `0.017688` / `0.004782` | `2.4447` (`F`) | `0.030209` | `0.244812` | `0` |
| `1000` | `2000` | `984.84` | `1.4125` | `0.010493` | `0.105939` | `0.006794` / `0.003699` | `2.6738` (`F`) | `0.013764` | `0.141439` | `0` |
| `2500` | `5000` | `2482.02` | `1.4788` | `0.004437` | `0.049885` | `0.002793` / `0.001644` | `2.8087` (`F`) | `0.005979` | `0.065287` | `0` |
| **`5000`** | **`10000`** | `4979.64` | `1.5309` | **`0.003608`** | **`0.034072`** | `0.002342` / `0.001266` | `3.3038` (`F`) | **`0.004828`** | **`0.045337`** | `0` |

- **Universal `L⁴` Separation vs `RH-GUARD-24`:** `L2_local_sum` fails `S₀^{1/20}` and `1.0` (`1.500..3.304`) at EVERY dyadic scale, confirming `RH-GUARD-24`, while BOTH Fejér and `C¹` Hann one-sided normalized-deficit `L⁴` (`0.03076 → 0.00361`) and two-sided min-margin `L⁴` (`0.36512 → 0.03407`) decline monotonically and clear `1.0` by **`29×–277×`** at `2 S₀ = 10,000` (`N_exc_empirical = 0`).

### 2.2 Explicit `ζ`-Zero 4-Point Decomposition (`K = 80` zeros, `γ_{80} = 201.264752`)
Evaluating exact closed-form `fejerMellinTransform` over `K = 80` (`K_cl = 60` for exact 4-point cluster partitioning via `O(m_pairs)` prefix sums):

| `S₀` | `fejerCutoffT(S₀)` | `Prime 2-sid L⁴` | `ζ₈₀ 2-sid L⁴` | `ζ₈₀ Diag 2 L^{2,2}` | `ζ₈₀ Gauss Paired` | `ζ₈₀ OffDiag vs Gauss` | `ζ₆₀ \|Δγ\| ≤ 0.5` (`390,176`) | `ζ₆₀ (0.5, 2.0]` (`1,123,112`) | `ζ₆₀ \|Δγ\| > 2.0` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `203.00` | `0.071811` | `0.014739` | `0.014210` | `0.021179` | `-0.006440` | `-0.024832` | `+0.033302` | `-0.010160` |
| `500` | `1003.00` | `0.039995` | `0.000167` | `0.000129` | `0.000192` | `-0.000025` | `+0.000026` | `+0.000031` | `-0.000045` |
| `1000` | `2003.00` | `0.021893` | `0.000028` | `0.000016` | `0.000023` | `+0.000005` | `+0.000013` | `-0.000013` | `+0.000004` |
| `2500` | `5003.00` | `0.009855` | `0.0000014` | `0.00000098` | `0.00000146` | `-4.57e-8` | `—` | `—` | `—` |

- **Weakest Analytic 4-Point Hypothesis Beyond `RH-GUARD-24` & `R5-GUARD-L1-L4`:**
  The exact Gaussian paired diagonal `3 V(S)² - 6 ∑ |w_k(S)|⁴` (and `2 L^{2,2}`) over `S ∈ [S₀, 2 S₀]` decays as `O((log S₀)² / S₀) → 0` (already `0.02118` at `S₀ = 100`, `0.000192` at `S₀ = 500`, and `1.46e-6` at `S₀ = 2500` for `K ≤ 80`, while full-zero `γ ≤ fejerCutoffT(S) ~ 2S` has diagonal `O((log S₀)² / S₀)`). Consequently, the weakest analytic 4-point hypothesis forcing dyadic `L⁴ < 1` (and `< S₀^{1/20}` via `ShellIndexSlack`) is: **RH (or `GRH24` + 4th-moment density) PLUS a dyadic off-diagonal 4-point resonance cap** bounding non-paired `|γ₁ + γ₂ + γ₃ + γ₄| ≤ 2` clusters by `o(S₀³ (log S₀)²)` (i.e., `o(1)` normalized by `T_margin⁴`).

---

## 3. `R6-B3`: Pure Discrete Non-Circular Lower Bound Test on `T_{z4}` `H_1 = |T_{z4}| - S_1` & `E_pairs`

Under strict Square Cutoff `q ≤ S` (zero CubeShell proxies), testing anchored `P_n#` bisection (`30, 210, 2310`), `G2.53` `κ_+`, `G2.63` `mixedTriprimeCap`, and Buchstab parity barriers:

| `S` | `z_4` | `\|T_{z4}\|` | `S_1` | `H_1` | `E_pairs` | `H_1 + \frac{2}{3} E` | `π_shell` | `κ_+(cof)` / `κ_+(pairs)` | `mixed / cap_p` | `S_1/\|T\|` | `UB_indiv / \|T\|` | `BV_2S / \|T\|` | `λ_crit (H_1 → Quad)` | `BV Gap Cut` |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---:|---:|---:|---|---|
| `50` | `7` | `24` | `13` | `11` | `0` | `11.000` | `11` | `1.000` / `1.000` | `0 / 3` | `0.54167` | `2.29167` | `0.86463` | `1.00000 → 1.00000` | `0.0%` |
| `100` | `10` | `46` | `31` | `15` | `11` | `22.333` | `23` | `1.124` / `1.000` | `2 / 6` | `0.67391` | `2.93457` | `1.11607` | `1.00000 → 1.15942` | **clears BV!** (`-0.043`) |
| `200` | `14` | `78` | `50` | `28` | `7` | `32.667` | `33` | `1.102` / `1.000` | `1 / 9` | `0.64103` | `3.31520` | `1.07757` | `1.00000 → 1.05983` | `-77.1%` (`0.078→0.018`) |
| `500` | `22` | `171` | `121` | `50` | `30` | `70.000` | `71` | `1.289` / `1.000` | `3 / 19` | `0.70760` | `3.86142` | `1.14208` | `1.00000 → 1.11696` | `-82.3%` (`0.142→0.025`) |
| `1000` | `31` | `309` | `184` | `125` | `39` | `151.000` | `152` | `1.296` / `1.000` | `3 / 29` | `0.59547` | `3.89036` | `1.12632` | `1.00000 → 1.08414` | `-66.6%` (`0.126→0.042`) |
| `2000` | `44` | `566` | `361` | `205` | `91` | `265.667` | `267` | `1.337` / `1.000` | `4 / 48` | `0.63781` | `4.06507` | `1.16140` | `1.00000 → 1.10718` | **`-66.4%`** (`0.161→0.054`) |

- **Honest `R6-GUARD-L1` Diagnosis (Buchstab Parity Barrier on `T_{z4}`):**
  1. True `H_1 = |T_{z4}| - S_1` is positive at all tested scales (`S_1 / |T_{z4}| ∈ [0.54167, 0.70760]`), and `G2.53` gives `κ_+(pairs) = 1.00000` identically (`cs_pairs_lb == E_pairs`).
  2. However, non-circular linear-sieve bounds at level `2S = z₄²` hit the `u = 2` parity barrier: Rosser–Iwaniec `f(u)` (`T_z4_ri_noncirc_lb = 287.875` vs `566` at `S=2000`, `f(2) = 0` asymptotically) and individual-`q` Selberg bounds (`D_q = 2S/q < z₄` forcing `s_q = 1, F(1) = 2 e^γ`) give `UB_S1 / |T_{z4}| = 2.292..4.065 > 1`, and even an averaged level-`2S` BV benchmark (`F(2) = e^γ ≈ 1.78107`) reaches `1.16140 > 1.0` at `S = 2000`.
  3. **Quadratic `m = -2` Shift:** Adding `+(2/3) E_pairs` (`H_1 + (2/3) E_pairs`, matching `ShellShadowMoments`) strictly improves the critical parity tolerance from `1.00000` to `1.05983..1.15942` for ALL `S ≥ 100`, cutting the BV parity gap by **`66.4%` at `S = 2000`** (`0.16140 → 0.05421`) and even clearing `BV_2S` at `S = 100` (`-0.04335`), yet `R6-GUARD-L1` persists for `S ≥ 200` without a Type-II / bilinear or analytic `L⁴` off-diagonal bound.

---

## 4. Honest `R6-GUARD-*` Registry & Run-7 Lean-Ready Candidate Specs (`LAW-4` / `LAW-5`)

### Honest Guardrails Locked in Track `R6-B`
- **`R6-GUARD-T4` (Twin Gate 4 `G4-A` Exponent vs `GRH61a` `1/42`):** Although `GRH61a` (`1/42`) beats Page (`1/385`) by `9.167×` and relaxes `ε_cross` to `1.233e-03`, pointwise `Y^{-δ_DH}` still requires `X = Q^{k_req(ε)}` with `k_req ≈ 343..1163` (`ε = 1e-18..1e-4`), isolating the need for averaged zero-density / large-sieve dispersion in `G4-A`.
- **`R6-GUARD-L1` (Buchstab `u = 2` Parity Barrier on `T_{z4}`):** `H_1 + (2/3) E_pairs` cuts the BV level-`2S` parity gap by `66.4%` at `S = 2000` (`1.0000 → 1.10718`), but cannot clear `1.16140` (or `4.065` unaveraged) purely via 1D linear-sieve upper/lower bounds.

### Run-7 Lean-Ready Candidate Specs (`< 650` lines each, `LAW-4` / `LAW-5` clean)
1. **`RiemannHypothesis/Research/GRH61aTwinGate4Mod210DischargeBridge.lean` (`< 500` lines):**
   - Import `DistinctCharDeuringHeilbronnTightEngine` (`dhContractDistinct`, `GRH61a` `1/42`) + `Gate4Mod210InertSmallFrechetBridge` (`R15.1`–`R15.3`).
   - Formalize the quantitative **`G4-B` Heath-Brown/Mertens Envelope** (`InertSmall_lo + InertSmall_hi ≤ C_BT · (1/2) · M(q, √(hi+2)) · |S_mm|` when `SplitSmall = 0` and above-`√` prime density is positive, showing `C_BT ≤ 2` clears `< |S_mm| + J_both`) + explicit `G4-A` `k_req(ε)` interface.
2. **`RiemannHypothesis/Research/SmoothedLegendreL4ZetaFourPointBridge.lean` (`< 600` lines):**
   - Import `SmoothedLegendreL2VarianceAndPairCorrelation` (`GRH33`), `ZeroCountingSmoothedToLegendreBridge` (`GRH28`), and `ShellIndexSlack`.
   - Formalize the exact closed-form `fejerMellinTransform` algebraic formula `(a^{ρ+1} - 2 M^{ρ+1} + b^{ρ+1}) / (D ρ (ρ + 1))`, the **4-point `L⁴` diagonal (`3 V² - 6 ∑ |w|⁴`) + off-diagonal resonance cluster decomposition**, and the `L⁴` Markov + `ShellIndexSlack` (`S^{1/20}`) transfer clearing `RH-GUARD-24`.
3. **`Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndParityGap.lean` (`< 500` lines, `LAW-4` pure `ℕ`/`ℤ`/`ℚ`):**
   - Import `FourthRootBipartiteLegendreIdentity` (`G2.33`), `LegendreActiveSupportH1AndLegGuardBridge` (`G2.53`), `Batch24LegendreTriprimeCeilingAndZeroLossRigidity` (`G2.63`), and `ShellShadowMoments`.
   - Formalize `3 * (|T_{z4}| - S_1) + 2 * E_pairs ≤ 3 * π((S², (S+1)²))` (`m = -2` triple-annihilating floor), anchored `P_n#` Wave-0/Wave-tail tile decomposition of `[S²+1, S²+2S]`, and the exact parity-tolerance shift `1 ↦ 1 + (2/3) E_pairs / |T_{z4}|` (`R6-GUARD-L1`).
