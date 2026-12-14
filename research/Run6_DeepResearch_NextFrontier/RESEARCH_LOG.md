# Run 6 Deep Research Log — Next Frontier (`R6-A` & `R6-B`)

> **Compliance Summary (`NFF-LAW-1`–`NFF-LAW-6`):** Both research tracks executed strictly inside `research/Run6_DeepResearch_NextFrontier/` with zero `.lean` modifications, zero `lake`/`lean` invocations, zero forbidden shortcuts (`0` AST/regex hits), pure integer-division pulses (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`), Square Cutoff `q ≤ ⌊√U⌋` only, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`, anchored prefix/tail bisection, and signed mirror borrow `b = [r_x > r_E]`.

---

## 1. Track Execution Receipts

| Track | Script & Manifest | Receipt & Elapsed | Native Anchors Reused (`NFF-LAW-1`) |
|---|---|---|---|
| **`R6-A`** (RH/GRH: Waxman `α > 1`, Eisenstein `6k`, Moving-Prime `LDL†`, `50k` `5UP` Clock) | [track_r6a_waxman_eisenstein_ldl_probes.py](track_r6a_waxman_eisenstein_ldl_probes.py), [MANIFEST_R6A.md](MANIFEST_R6A.md), [track_r6a_findings.md](track_r6a_findings.md) | [track_r6a_receipt.json](track_r6a_receipt.json) — **`all_checks_ok: true`**, `15.047 s` (`precompute: 1.704 s`, `R6-A1: 7.367 s`, `R6-A2: 1.907 s`, `R6-A3: 4.069 s`) | `hecke_three_four_one_logDeriv_nonneg`, `GuinandWeilHorizontalCapDecayBridge`, `ColumnLatticeClock`, `AllKPowerAbsorberEulerAndLogFreeRatioBridge`, `GRH8`, `ImaginaryPvenWellOrderAndBurauGapBridge`, `SignedFTDMGaussBurauBridge`, `GaussianNineChannelFPSKAndHRegBridge` |
| **`R6-B`** (Twin Gate 4 `1/42`, Dyadic `L⁴` `S=10k` + `ζ` 4-pt, `T_{z4}` `m=-2` Parity) | [track_r6b_gate4_l4_tz4_probes.py](track_r6b_gate4_l4_tz4_probes.py), [MANIFEST_R6B.md](MANIFEST_R6B.md), [track_r6b_findings.md](track_r6b_findings.md) | [track_r6b_receipt.json](track_r6b_receipt.json) — **`all_checks_ok: true`**, `18.701 s` (`R6-B1: 0.215 s`, `R6-B2: 18.451 s`, `R6-B3: 0.004 s`) | `dhContractDistinct` (`GRH61a`), `mod210TwinAdmissible` (`R15`), `Gate4CharacterFTDMOriginWeld` (`R13`), `SmoothedLegendreL2VarianceAndPairCorrelation` (`GRH33`), `ZeroCountingSmoothedToLegendreBridge` (`GRH28`), `ShellIndexSlack`, `G2.33`/`G2.40`/`G2.53`/`G2.63`, `ShellShadowMoments` |

---

## 2. Verbatim Quantitative Highlights

### Track `R6-A` (Spectral / Eisenstein / Moving-Prime Burau / Cayley–Clock Coupling)
- **`R6-A1` (Beyond-Waxman `α > 1` & Eisenstein Weight-`6k` Smooth-Hann Family, `n_req ≤ 29,897,749`):**
  - Cross-checked `5,098 / 5,098` `ℤ[i]` and `5,112 / 5,112` `ℤ[ω]` pure-pulse split primes (`≤ 50,000`), and verified `ψ_k(2+ω) = (-1)^k` (`k = 1..6`).
  - On `ℤ[i]` (`K = 150, 300`), smooth-Hann split `p¹` lifts from `-5.05e-07` (`α = 0.50`) / `-4.61e-05` (`α = 0.90`) at `K=150` (`-2.71e-07` / `+9.78e-07` at `K=300`) to `+0.03650` (`α = 1.50`) and `+0.17472` (`α = 1.90`, total `0.25737` vs `USp` `0.26316`) at `K=150`, and `+0.00271` (`α = 1.25`), `+0.04726` (`α = 1.50`), `+0.17459` (`α = 1.90`, total `0.24398`) at `K=300`.
  - Pair-collision decomposition at `K = 300, α = 1.90` (`367,159` split primes, `1,787,029,601` pairs): `Var(S_split) = 0.30071` (`2nd Mom 0.33119`) vs diagonal `1.06316`, cancelled by opposite-sign near-resonant `FPSK` bands `[0, π/K] = +73.36925` and `(π/K, 3π/K] = -76.43287` (`(3π/K, 4π/K] = +3.49095`, `near-sum = -0.23910`, `bulk = -0.92021`).
  - On Eisenstein `ℤ[ω]` weight `6k` (`K = 150, 300`), `p¹` lifts from `+6.22e-08` (`α = 0.50`) / `+1.34e-06` (`α = 0.90`) at `K=150` (`-2.34e-08` / `+1.08e-05` at `K=300`) to `+0.00195` (`α = 1.25`), `+0.06169` (`α = 1.50`), `+0.21002` (`α = 1.90`) at `K=150` and `+0.00416`, `+0.06054`, `+0.19844` at `K=300` (vs target `(α-1)²/(2α) = 0.02500, 0.08333, 0.21316`).
- **`R6-A2` (Moving-Prime `LDL^†` `T_{12}` Spectra, `2,522` Squier-Cone Primes, `N ∈ {20..500}`):**
  - Unit-circle lock across all `300` closed moving-prime words: `max ||λ| - 1| ≤ 1.12e-14` (`3.11e-15` at `N=20`, `1.12e-14` at `50`, `4.00e-15` at `100`, `5.77e-15` at `250`, `9.77e-15` at `500`), `max_H0_inv_metric_err ≤ 3.84e-13`, `max_det_hecke_prod_err ≤ 1.69e-14`.
  - Mandatory owner-erasure controls strongly separate true Pven-tagged words from erased controls: `mean_op_delta` `3.574–3.749` (`t=1`) and `3.941–4.404` (`owner=1`), `mean_spec_delta` `2.415–2.611` (`t=1`) and `1.518–1.922` (`owner=1`).
  - At `N = 250`, spacing ratio `0.60133` matches `U(3)` Haar `0.59866` and `M_3(2k)/[4, 50, 980] = [0.9886, 0.9908, 1.0277]`; fixed-seed `m=3` determinant resonance (`0.697`) drops to `0.038–0.230`; multi-letter trace correlations decay (`[-0.063, -0.015, +0.028]` at `N=500`) while single-letter `(-1)^m (Tr(M_j^m) - 2) = ψ_m(π)` holds to `2.22e-16`.
- **`R6-A3` (Large-Norm Hybrid `5UP` `F_sq` & `ColumnLatticeClock`, `N ≤ 50,000`):**
  - `ℤ[i]` (`Q1`): `39,272` `N ≥ 2` addresses, `34,147/34,147` `2D-C05` exact, `5,125` primes, `173` `F_sq` algebraic squares (`0.004405`, `173/173` `ColumnLatticeClock` exact), `105` conjugate-only (`R6-GUARD-P1` samples e.g. `25, 50, 100`), `5,098` split primes on Cayley unit circle.
  - `ℤ[ω]` (`S6`): `30,235` `N ≥ 2` addresses, `25,098/25,098` `2D-C05` exact, `5,137` primes, `135` `F_sq` algebraic squares (`0.004465`, `135/135` clock exact), `70` conjugate-only, `5,112` split primes on Cayley unit circle.

### Track `R6-B` (Twin Gate 4 `G4-A/B`, Dyadic `L⁴` `2S₀ = 10,000` + `ζ` 4-Pt, `T_{z4}` `m = -2`)
- **`R6-B1` (Twin Gate 4 `G4-A` + `G4-B` on `Korial-3`, `q ∈ {13..101}`, `hi ≤ 1,030,298`):**
  - Under `inert_below_sqrt_real_above` (`SplitSmall = 0`), `13/15` Mod-210 classes pass `< 1` at `q=13` and **`15/15` classes pass for all `q ∈ {19, 31, 47, 71, 101}`**, with `max_cls_ratio` tightening to `0.598639` at `q=101` (`|S_mm|=4094`, `Tw=1980`, `J_both=413`, `InertSmall_sum=2527`).
  - `InertSmall / |S_mm| ∈ [0.345455, 0.617245]` (`/< (|S_mm|+J_both) ∈ [0.339286, 0.560683]`), strictly below `2 log(3/2) = 0.810930` (`2·Buchstab = 0.818768`), yielding critical Buchstab threshold `C_BT < 2.4427` once `G4-A` provides positive above-`√` prime density.
  - `GRH61a` (`1/42`) delivers `9.166667×` repulsion gain over Page (`1/385`) and shifts `ε_cross` from `4.730e-17` to `1.23290e-03`.
- **`R6-B2` (Dyadic Legendre `L⁴` up to `2S₀ = 10,000` & `ζ` 4-Point Decomposition):**
  - Across `[S₀, 2S₀]` (`S₀ ∈ {100, 500, 1000, 2500, 5000}`), Fejér `one_sided_deficit_L4` decreases monotonically `0.030761 → 0.022470 → 0.010493 → 0.004437 → 0.003608` (Hann: `0.041968 → 0.004828`; Fejér two-sided min-margin `L⁴`: `0.365117 → 0.034072`) with `N_exc_empirical = 0`, while `L2_local_sum ∈ [1.4996, 3.3038]` still fails `S₀^{1/20}` (`1.2589..1.5309`).
  - Explicit `K = 80` `ζ`-zero 4-point decomposition at `S₀ = 100` gives `zeta80_2sided_local_L4 = 0.014739`, `diag_2L22 = 0.014210`, `gaussian_paired_diag = 0.021179`, `offdiag_4pt_vs_gauss = -0.006440` (`K = 60` cluster bands: `[-0.024832, +0.033302, -0.010160]`); `gaussian_paired_diag` decays cleanly (`0.021179 → 1.922e-4 → 2.338e-5 → 1.460e-6` at `S₀ = 100..2500`).
- **`R6-B3` (Pure Discrete `T_{z4}` `m = -2` Quadratic Floor & Parity Barrier, `S ∈ {50..2000}`):**
  - `H_1 > 0` across all scales (`11..205`, `S_1 / |T_{z4}| ∈ [0.54167, 0.70760]`), `G2.53` gives `κ_+(pairs) = 1.00000`, `mixed_triprimes ≤ mixedTriprimeCap` (`4 ≤ 48` at `S = 2000`).
  - `+(2/3) E_pairs` (`H_1 + (2/3) E_pairs`) lifts critical parity tolerance `λ_crit` from `1.0000` to `1.05983..1.15942` (`1.10718` at `S = 2000`), clearing Bombieri–Vinogradov level-`2S` at `S = 100` (`-0.04335`) and cutting the BV parity gap by `66.41%` at `S = 2000` (`0.16140 → 0.05421` against `1.16140`).

---

## 3. Honest Guardrail Registry (`R6-GUARD-*`)

1. **`R6-GUARD-KS2` (Finite-`K` Poisson Onset & Angular Bilinear Obstruction for `α > 1`):** Smooth Hann (`w(0) = 0`) eliminates `R6-GUARD-KS1`'s `-1/K` boxcar pole sidelobe, yet finite-`K` Poisson onset sits at `α_thresh ≈ 1 + 2/L_avg` (`1.2696`/`1.2301` in `ℤ[i]`, `1.2523`/`1.2172` in `ℤ[ω]` for `K=150, 300`), Eisenstein inert `q=2` adds an `O(1/L_avg)` negative offset, and proving `1 < α < 2` unconditionally requires narrow-cone (`θ_p ≪ 1/K`) Bateman–Horn / bilinear Type-II prime control.
2. **`R6-GUARD-T4` (Twin Gate 4 `G4-A` Pointwise `Y^{-δ_DH}` Scaling vs `GRH61a` `1/42`):** Despite `9.167×` gain over Page, pointwise damping `Y^{-δ_DH} < ε/100` at `log10(Q) = 12, ε = 1e-4` requires `k_req = 1162.9` (`1/42`) or `2964.1` (`1/43`) (`Y^{-δ_42} = 0.867133 > 0.000571` at `k = 12`), isolating the need for averaged zero-density / large-sieve dispersion in `G4-A`.
3. **`R6-GUARD-L1` (Buchstab `u = 2` Parity Barrier on `T_{z4}`):** `H_1 + (2/3) E_pairs` improves `λ_crit` to `1.10718` (`-66.41%` BV gap at `S = 2000`), but 1D linear-sieve upper/lower bounds alone still hit `ub / |T_{z4}| = 2.29167..4.06507` (unaveraged Selberg) and `1.16140` (BV `2S`) for `S ≥ 200` without Type-II / bilinear or analytic `L⁴` off-diagonal input.

---

## 4. Run-7 Lean-Ready Candidate Module Specs (`< 650`L Target, `LAW-4` / `LAW-5` Clean)

1. **`RiemannHypothesis/Research/SquierLDLTransportUnitarityBridge.lean`** *(Spectral `R6-A2` + `V2-A`)*: Analytic/`ℂ` lift of `H_3(s) = L(s) D(s) L(s)^†` (`d₁ = a, d₂ = (a²-1)/a, d₃ = a(a²-2)/(a²-1)`), `T_{12}^† H₂⁻¹ T_{12} = H₁⁻¹`, and closed moving-prime word `‖v‖_{H₁⁻¹}²` conservation (`det(W_N) = (-1)^N ∏ ψ₁(π_r)`).
2. **`RiemannHypothesis/Research/Hybrid5UPFiberSquareAndCayleyTrichotomyBridge.lean`** *(`LAW-4` Pure Discrete, `R6-A3`)*: Conjugation-symmetric `F_sq(α)` (`fiber_exact_square_iff`) eliminating `R6-GUARD-P1` multi-balanced misses (`50 = 2·5²`, `147 = 3·7²`), coupled to `ColumnLatticeClock` (`row_step = 1` vs `row_step = p`).
3. **`RiemannHypothesis/Research/SmoothHannHeckeFamilyPoissonBridge.lean`** *(Analytic `R6-A1`)*: `hannAvg_zero_mode_vanishes` eliminating `R6-GUARD-KS1`, Eisenstein weight-`6k` (`ψ_k(2+ω) = (-1)^k`), and `R6-GUARD-KS2` onset `1 + 2/L_avg`.
4. **`RiemannHypothesis/Research/GRH61aTwinGate4Mod210DischargeBridge.lean`** *(Analytic `R6-B1`)*: `G4-B` Heath-Brown/Mertens envelope (`C_BT ≤ 2 < 2.4427` clears `< |S_mm| + J_both` conditional on `G4-A`) + explicit `k_req(ε)` dispersion interface.
5. **`RiemannHypothesis/Research/SmoothedLegendreL4ZetaFourPointBridge.lean`** *(Analytic `R6-B2`)*: Closed-form `fejerMellinTransform`, 4-point `L⁴` diagonal (`3 V² - 6 ∑ |w|⁴`) + off-diagonal resonance cluster decomposition, and `ShellIndexSlack` `S^{1/20}` transfer clearing `RH-GUARD-24`.
6. **`Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndParityGap.lean`** *(`LAW-4` Pure Discrete `ℕ`/`ℤ`/`ℚ`, `R6-B3`)*: `3·(|T_{z4}| - S_1) + 2·E_pairs ≤ 3·π_shell`, anchored `P_n#` tile decomposition of `[S²+1, S²+2S]`, and exact parity-tolerance shift `1 ↦ 1 + (2/3) E_pairs / |T_{z4}|` (`R6-GUARD-L1`).
