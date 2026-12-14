# ExactFlickerTheorem Hardening & Codex Batch 14 Reboot-Safe Scaffolding

> **Purpose:** Persistent, reboot-safe engineering blueprint uniting (1) completed pre-hardening & `G2.47`/`R13a→R13b` baselines, (2) live background Stage 10 orchestrator `task-22105` (`GRH36`–`GRH39` + `Slack_Ledger_v1.md`), (3) the three evaluated conversation PDFs (`Polygonal_Goldbach_Carriers.pdf`, `SmoothFlicker.pdf`, `SpecificSolutions-EF.pdf`), and (4) the verified Codex Batch 14 `G2.48` arithmetic handoff (`ARITHMETIC_IDENTITIES_Batch14.md`).
>
> **Lock Rule While `task-22105` Is Running:** Touch **ZERO `.lean` files**, **ZERO Tier-1 ledgers / `Slack_Ledger_v1.md`**, and run **ZERO `lake` commands** until background task `0c337664-412d-42c4-9654-8d4259f3497f/task-22105` finishes cleanly.

---

## 1. Live Checkpoint & Custody Inventory

### 1.1 Already Done & Verified Before Scaffolding
- **Phase H0 (Pre-Submission Hygiene & Module Upgrades):**
  - Synced 4 doc/specsheet mismatches (`Legendre_Unconditional_Theory_Tracker.md`, `Stage09_TwinPrimes_Specsheet.md`, `Stage11_LegendreClosure_Specsheet.md`, `TwinPrimes_Research_Running_Log.md`).
  - Refreshed `Tracking/Build_Audits/baseline_audit_v1.json` (`passed=True`, `152/152`, `rc_quarantine_verified=True`, `errors=[]`, `warnings=[]`).
  - Upgraded all `6` remaining non-`module` files in `RiemannHypothesis/Research/` (`BetaOctupoleContinuationArchiveImport`, `Chi4CofactorShellsAndAbelArchiveImport`, `LcmAnchorChebyshevPsiBridge`, `EFTWeilLcmAnchorAndMultipoleBridge`, `HemisphereZeroDensityToLegendreBridge`, `ZeroCountingSmoothedToLegendreBridge`) to `module` + `public import` (`0` non-`module` files left across `169` RH research files).
- **Step 2 (`G2.47` + `R13a→R13b`, `task-22087`, exit `0`):**
  - Authored [`Goldbach/Research/PairedContinuation/Batch13HeadHullSparsityAndLiftedVetoTransfers.lean`](../Goldbach/Research/PairedContinuation/Batch13HeadHullSparsityAndLiftedVetoTransfers.lean) (`752` lines on disk; `G2.47`), verified with `-D warningAsError=true` (`14/14` theorems `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).
  - Refactored and upgraded [`TwinPrimes/Research/Gate4CharacterFTDMOriginWeld.lean`](../TwinPrimes/Research/Gate4CharacterFTDMOriginWeld.lean) (`890` lines `< 900`, `4/4` theorems `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`), adding `gate4_character_ftdm_exponential_chernoff_origin_weld` (`R13a→R13b`).
  - Verified unified `lake build GoldbachResearch TwinPrimesResearch` (`8,403` jobs, exit `0`).

### 1.2 Active Background Workflow (`task-22105`, Running Undisturbed)
- **Task ID:** `0c337664-412d-42c4-9654-8d4259f3497f/task-22105`
- **Orchestrator script:** `/home/nothideokuze/.gemini/antigravity/brain/0c337664-412d-42c4-9654-8d4259f3497f/scratch/grh_hardening_option3_orchestrator.py`
- **Scopes assigned to `task-22105` (do NOT duplicate or collide):**
  - **Phase 1 (`W1`–`W4`, done):** Parallel high-precision falsification, Mathlib/EFT recon, and FTDM-FFT Slack Audit.
  - **Phase 2 `W1` (`GRH36`, done):** In-place Cascade C native Chebyshev upgrades across `LcmAnchorChebyshevPsiBridge.lean`, `EFTGlobalWeilBasisAndTailEngine.lean`, and `AllDimWeilToeplitzSpectralAndSquarorialEngine.lean` (`0` new files).
  - **Phase 2 `W2` (`GRH37`, actively running):** `WalkupBinomialTuranAndCyclotomicBridge.lean` and `G3GuardDiscriminantsAllNTuran.lean`.
  - **Phase 2 `W3` (`GRH38`, pending in workflow):** Upgrades to `ZetaZeroFreeStrip.lean` (`1/8000 → 1/3698`) & `UnconditionalHemisphereZeroFreeRegion.lean` (`c_Page = 1/385`, `29` certified discriminants) + new one-way `DeuringHeilbronnToTwinGate4Bridge.lean`.
  - **Phase 2 `W4` (`GRH39`, pending in workflow):** Clean-room `NativeSpeciesEulerDecouplingBridge.lean` (`0` `ES_Zeros`/`FiberSpace`/`FiveUP` imports) discharging `#120` `globalOddSquareBackbone` `h_fac` on `1 < s.re`.
  - **Phase 3 (pending in workflow):** Unified `lake build RiemannHypothesisResearch`, `audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib`, `Tracking/Slack_Ledger_v1.md`, and initial sync of the 6 Tier-1 ledgers + `TwinPrimes_Research_Running_Log.md`.

### 1.3 Corrected Exact Provenance of the Three Uploaded Conversation PDFs
1. **`Polygonal_Goldbach_Carriers.pdf` (`23` pp.):**
   - Polygonal Goldbach routing identity `P_p(b + L) - P_p(b) = L U ⟺ (p - 2)(b + (L - 1)/2) = U - 1` (with `U = E - L`), triangular complete coverage (`p = 3`), diagonal congruence `p - 2 ∣ E - 3`, and paired unit apertures.
2. **`SmoothFlicker.pdf` (`27` pp., conversation export pp. 24–50):**
   - Exact Lean 4.36 draft for `EvenOmegaSquareAndPBExactFlicker.lean` (Sections 1–7: Group 1 `SQ-A`/`PS_SQ` & Group 2 `P-2`/`EvenΩ-PB`/`MixedEvenΩ` predicates, Exact ↔ PseudoSpecies coincidence, 5-marker Walsh–Hadamard parity separation, Ring-generic Euler/Catalan/Model-B factorization, dual Pulse-Grid = Disjoint Quotient-Zone equality, and sub-cubic rough collapse).
   - Smooth Square-Dilated Convolution Law (`S_{EvenΩ}^{Model B}(X; φ, -1) + S_{EvenΩ}(X; φ) = 2 S_{EvenΩ-PB}(X; φ)`).
   - Pure-`ℤ` finite-horizon `q`-smooth cutoff recurrences (`Φ_{SQ-A}^{(q')}`, `Φ_{P-2}^{(q')}`, `Φ_{PS_SQ}^{(q')}`, coupled `Φ_{EvenPB}^{(q')}` / `Φ_{OddPB}^{(q')}`, coupled `Φ_{Even}^{(q')}` / `Φ_{Odd}^{(q')}`).
3. **`SpecificSolutions-EF.pdf` (`20` pp., conversation export pp. 51–68):**
   - Log-free 5-marker replacement for `log ζ(s)`: `Z_EFT`, prime generator `P_EFT`, squarefree spine `H_{P,W}`, even-depth square backbone `H_{Q,W}`, algebraic reconstitution `(1 + z)(1 - z^2)^{-1} = (1 - z)^{-1}`.
   - Pure-`ℕ/ℚ` multiplicative flicker pulse `Λ_N(At + r)`, `L_W(X) = lcmAnchor_W(X) ∈ ℕ_+`, rational character ratio `R_χ(X) ∈ ℚ_{>0}` with `GRH8` 3-way multiplicative depth split, and the Shifted `+D` additive periodicity collision vs non-periodic `λ(n) = (-1)^{Ω(n)}` (`probe_siegel_mimicry_vs_lambda.py`).
   - WaveSet–Lambert Transform `W_D(x) = ∑ r_D(n) x^n = ∑ F_D(x^m)/(1 - x^{Dm})`, Epstein theta involution `Θ_{Q_D}(1/t) = t Θ_{Q_D}(t)`, WaveSet–Modular Kernel `F_D^{EFT}(u)`, Critical-Line Positivity Function `M_D(v)`, Zero-Slack `L(σ, χ_{-D})` integral identity, scale-invariant `D^{1/4}` law, and `verify_exact_flicker_epstein_MD.py`.

---

## 2. Mandatory `LAW-1`–`LAW-5` & 3-Way Epistemic Separation Contract

Every post-`task-22105` Lean module and ledger entry MUST preserve **three non-overlapping epistemic tiers** without ever conflating computational script cutoffs with mathematical guardrails:

| Tier | Meaning | Examples in This Pass |
| --- | --- | --- |
| **(A) Universal All-Scale Exact Identities** | Unconditionally true across all admissible parameters to `∞`; never restricted to script bounds. | `W = F - U`, `(p-2)(b+(L-1)/2) = U-1`, `(1+z)(1-z^2)^{-1} = (1-z)^{-1}`, `targetPulseGridFlickerPoly = targetQuotientZoneFlickerPoly`, Model-B `r = -1` pure-squarefree cancellation, exact `q`-smooth recurrences, `r_D(n) = (1 * χ_{-D})(n) ∈ ℕ` nonnegativity, exact `M_D(v)` zero-slack identity for all `σ ∈ [1/2, 1)` & all fundamental `-D < 0`. |
| **(B) Mathematical Scope of Sufficient Conditions** | Exact arithmetic/analytic hypothesis delimiting when a *sufficient* positivity or survival test applies (dipping/vacuity does **not** falsify tier A). | `D > 64π²` with `L(1, χ_{-D}) < (√π/4)(erfc(1/2) + (1/2)erfc(1)) ≈ 0.24732` where `M_D(8π/√D)` can dip while `L(σ, χ_{-D}) > 0`; `4`-distinct-root hypothesis for R13 contraction (`q = 5, d = 5` counterexample); active-support inclusion hypothesis; `(z+1)^3 > max U` cubic horizon; polygonal divisibility & `b ≥ 0`. |
| **(C) Verified Finite Computational Domains** | Empirical probe ranges & verified finite receipts (doc-only or finite witnesses, NEVER disguised as universal theorems or mathematical axioms). | `D ∈ {3, 19, 43, 67, 163}` (`M_D` relative error `1.13e-16..1.71e-14`), `2,030/2,030` fundamental negative discriminants `D ≤ 10,000` + `D = 10,343` (`min M = +6.08111`), Batch 14 `112` Legendre shells through `10^9`, `48` twin windows, `128` H1 shells through `3×10^8`, `21,772,803` Goldbach slides across `10!..12!`. |

### Hard Lean 4.36 Constraints (`LAW-1`–`LAW-5`)
- **Line budget (`LAW-5`):** Strictly `< 900` lines per new/edited `.lean` file (target `≤ 850`L).
- **Zero forbidden tokens (even in comments or identifiers):** `sorry`, `admit`, `omega`, `decide`, `native_decide`, `bv_decide`, `maxRecDepth`, `maxHeartbeats`, `unsafe`, `implemented_by`, custom `axiom `.
- **Zero deprecated warnings under `-D warningAsError=true`:** No `if_pos`, no `if_neg`, no `push_neg`.
- **Module discipline in `RiemannHypothesis/Research/**`:** `module` on line 1, `public import ...`, `set_option autoImplicit false`, `@[expose] public section`, explicit `end` closing `@[expose] public section` BEFORE `#print axioms` and `end <Namespace>`.
- **Axiom & import quarantine (`LAW-4`):** `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` on every public theorem; `0` `ℝ`/`ℂ` imports in `Goldbach/Research/**`, `TwinPrimes/**`, `LegendreClosure/**`, and `EvenOmegaSquareAndPBExactFlicker.lean`; `0` imports of `ES_Zeros`, `FiberSpace`, or `FiveUP` anywhere; `0` edits to canonical `#001`–`#152`, `lakefile.toml`, or `LegendreClosure/**`; `0` concurrent `lake` builds; `0` `git commit`/`push`; all tracked files `< 25 MB`.

---

## 3. Post-`task-22105` Hygiene Gate Before Authoring `GRH40`–`GRH41` & `G2.48`

Once `task-22105` wakes up and finishes:
1. Inspect `phase1`, `phase2`, and `phase3` outputs in `.system_generated/tasks/task-22105.log`.
2. Run a strict hygiene scan on every file touched or created in `RiemannHypothesis/Research/` (`< 900`L, `module` on line 1, zero forbidden tokens including case-insensitive substring and word checks — specifically re-checking earlier `'omega'` substring hits in `EFTGlobalWeilBasisAndTailEngine.lean`, `AllDimWeilToeplitzSpectralAndSquarorialEngine.lean`, and `UnconditionalHemisphereZeroFreeRegion.lean` so zero forbidden token words survive even inside comments!).
3. Confirm `audit_eft_skeleton_and_hygiene.py --strict-mathlib` passes cleanly with `0` errors and `0` warnings.

---

## 4. `GRH40` Scaffold: `RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean`

- **Target path:** `ExactFlickerTheorem/RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean` (`≤ 850`L, `module`, **100% pure discrete `ℕ/ℤ/ℚ`**, `0` `ℝ`/`ℂ` imports).
- **Pre-verified canonical `module` imports (`13/13` confirmed `line1 = 'module'` on disk):**
  - `Topologies.Domains.NaturalNumbers`
  - `Topologies.Domains.ExactExponentDomains_PrimeEx`
  - `ExactSpecies.PrimeEX.PrimeExDefinitions`
  - `ExactSpecies.PrimeEX.DehydratingPrimeEx`
  - `ExactSpecies.RSC_canonicalDefinitions`
  - `ExactSpecies.ExactSpecies_canonicalDefinitions`
  - `ExactSpecies.PseudoRSC_canonicalDefinitions`
  - `ExactSpecies.PseudoExactSpeciesDefinitions`
  - `FlickerWaveform.PrefixCoset_Definition`
  - `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`
  - `FlickerWaveform.NumberLine_ObstructionDensity_Bisection`
  - `FlickerWaveform.ExactSpeciesBridge`
  - `FlickerWaveform.ExactFlicker`

### Theorem & Definition Blueprint
1. **Sections 1–7 from `SmoothFlicker.pdf` (pp. 34–44, ~710 raw Lean lines):**
   - `natMin_one_succ`, `eq_zero_of_natMin_one_eq_zero`, `zero_pow_eq_ite_int`, `neg_one_pow_eq_ite_mod_two`, `indexedRSC5_j_eq_zero_iff_B_eq_zero`.
   - Group predicates & `DecidablePred` instances: `isGroup1SQA`, `isGroup1PureSquareBackbone`, `isGroup1PseudoSquare`, `isGroup2PureP2`, `isGroup2EvenOmegaPB`, `isGroup2PseudoEvenPB`, `isGroup2AllEvenOmegaComp`, `isGroup2MixedEvenOmega`.
   - Coincidence theorems: `classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ`, `classify5Tuple_PB_iff_presenceCoarse9_PSPB`, `group1_and_group2b_exact_iff_pseudo`.
   - Walsh–Hadamard selectors & conservation: `evOmegaParity`, `evPureSquareSpine`, `evSquarefreeSpine`, `evMobiusSpine`, `liouvilleParityZ`, `pseudoModelBParityZ`, `flickerGroup1SQA`, `flickerGroup1PseudoSquare`, `flickerGroup2PureP2`, `flickerGroup2EvenOmegaPB`, `flickerGroup2AllEvenOmega`, `wavesetFlicker_walshHadamard_and_evenOmega_partition`.
   - Ring-generic Euler & Pseudo-Model B identity: `euler_exact_and_pseudoModelB_evenOmega_factorization` (`CommRing R`, `D_B_neg + H_P_neg * H_Q = 2 * H_P_neg`).
   - Dual Positional WaveSet Flicker: `maskWeight`, `targetPulseGridFlickerPoly`, `targetQuotientZoneFlickerPoly`, `targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly`, `dual_positional_flicker_for_groups_1_and_2`.
   - Sub-cubic rough collapse: `sub_cubic_rough_composite_pure_group1_or_group2a`.
2. **Fold-Ins from `SmoothFlicker.pdf` (pp. 49–50) & `SpecificSolutions-EF.pdf` (pp. 51–55), keeping total `< 885`L:**
   - **Ring-generic Square-Dilated Convolution / Model-B `r = -1` cancellation:** Finite-window ring-generic form `(H_P_pos + H_P_neg) * H_Q` and `r = -1` Model-B specialization canceling mixed powered terms to isolate twice the pure-squarefree even-`Ω` spine.
   - **Discrete `q`-Smooth Finite-Window Recurrences (`#025`/`#033` pure-`ℤ/ℚ` polynomials on `[1, U]`):** Define finite-degree `q`-smooth polynomial step operators for `SQ-A`, `P-2`, `PS_SQ`, paired `EvenPB`/`OddPB`, and paired `Even`/`Odd` under advancing prime `q' ∤ W`.
   - **Log-Free `Z_EFT` & Pure-`ℕ/ℚ` Flicker Ratio `R_χ(X)`:** Algebraic ring identity `(1 + z) * (1 - z^2)⁻¹ = (1 - z)⁻¹` (at unit denominator) and pure-`ℕ/ℚ` pulse `Λ_N(X)` + positive rational character ratio `R_χ(X) = ∏_{χ=+1} Λ_N(n) / ∏_{χ=-1} Λ_N(n)` with multiplicative split along Group 1 (`lcmAnchor_{χ₀}(⌊√X⌋)` numerator-only) vs `P-A` & higher odd powers.
   - *(Line-budget safety: if adding all discrete fold-ins exceeds `860`L, place the extra `R_χ` / `q`-smooth recurrences cleanly in a tiny companion or trim verbose local `have` wrappers by extracting shared helper lemmas per `<code_quality>` — never exceed `900`L!)*

### Mandatory 4 Hardening Fixes on `SmoothFlicker.pdf` Draft
1. Remove forbidden token words `omega` and `decide` from Section 1 header comment (`(0 omega, 0 decide)`) and ensure zero occurrences anywhere in comments/identifiers.
2. Replace all 6 deprecated tactic calls in Section 6 (`if_pos hmem` at draft lines `2463`, `2514` and `if_neg ...` at draft lines `2473`, `2475`, `2523`, `2524`) with `split_ifs` / `simp` so `-D warningAsError=true` passes cleanly.
3. Explicitly close `@[expose] public section` with `end` BEFORE `end ExactFlickerTheorem...` and before `#print axioms`.
4. Add `#print axioms` checks for every public theorem verifying `⊆ {propext, Classical.choice, Quot.sound}`.

---

## 5. `GRH41` Scaffold: `RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean`

- **Target path:** `ExactFlickerTheorem/RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean` (`≤ 750`L, `module`, Stage 10 analytic bridge).
- **Exact Formal Separation Across Tiers `(A)`, `(B)`, `(C)`:**
  - **(A) Universal All-Scale Identities (Formalized Propositions & Theorems):**
    - Arithmetic convolution coefficient `r_D(n) := ∑ d ∈ Nat.divisors n, χ(d)` (`ℤ`) and universal Euler-factor / group-filter properties for quadratic characters `χ`:
      - `r_D(T^2) ≥ 1` on Group 1 pure squares `PS_SQ` (`gcd(T, D) = 1`, every prime exponent even),
      - `r_D(n) = 0` whenever any inert prime (`χ(p) = -1`) divides `n` to an odd power,
      - Multiplicative split-prime factor `e + 1 ≥ 2` when `χ(p_s) = +1`, yielding `r_D(n) ≥ 0` globally for every `n ≥ 1` and every `D`.
    - WaveSet–Lambert Positivity (`W_D(x) > 0` for `x ∈ (0, 1)`), WaveSet–Modular Kernel `F_D^{EFT}(u) = h u - w_D W_D(exp(-2π / (u √D)))`, and Critical-Line Integrated Function `M_D(v) = 2 h √v - (w_D D^{1/4}/√2) ∑' (r_D(n)/√n) erfc(√(2π n / (v √D)))` on `v ∈ (0, 1]`.
    - Zero-Slack Siegel-Zero Identity (`∀ σ ∈ [1/2, 1)`):
      `w_D (√D/(2π))^σ Γ(σ) (-ζ(σ)) L(σ, χ) = 2 M_D(1) + 2 (σ - 1/2) ∫ u in (0, 1], sinh((σ - 1/2) log(1/u)) * M_D(u) / u`.
    - Positivity Receiver: given the exact integral representation + `(∀ v ∈ (0, 1], 0 < M_D(v))` + `0 < -ζ(σ)` + `0 < Γ(σ)`, conclude `0 < L(σ, χ)` (hence `# {β ∈ [1/2, 1) : L(β, χ) = 0} = 0`) cleanly without any rough inequality!
    - Scale-invariant `D^{1/4}` cancellation algebra at `v = λ · 2π / √D`.
  - **(B) Mathematical Scope of Sufficient Positivity Test:**
    - Explicitly prove/document the algebraic lower-dip scope: at `v = 8π / √D` (`λ = 4`, requiring `D > 64π²` so `v < 1`), if `L(1, χ_{-D}) < (√π/4)(erfc(1/2) + (1/2) erfc(1)) ≈ 0.24732`, then the `n = 1` + `n = 4` (`SQ-A`) lower terms alone make the truncated/single-integrated sufficient test `M_D(v)` dip negative at `v = 8π/√D`, while the universal integral identity for `L(σ, χ_{-D})` still holds identically and `L(σ, χ_{-D})` itself may stay positive (`epstein_MD_interior_dip_scope`).
  - **(C) Verified Finite Numerical Checks (Comments / Ledger Only — NOT Axioms):**
    - Relative error `1.13e-16..1.71e-14` for `M_D(v)` integral identity across `D ∈ {3, 19, 43, 67, 163}` (`σ = 0.5`).
    - All `2,030/2,030` fundamental negative discriminants `D ≤ 10,000` pass `min M_D > 0` (worst `+0.15116` at `D = 1,411`); `D = 10,343` gives `min M_D = +6.08111 > 0` (beating odd-theta `RH-GUARD-10`'s `-1,032.76`).
    - **Documented PDF p. 65 Table Erratum:** `F_43(x)/x` actually turns negative to `-0.010296` with `2` roots on `(0, 1)` (while `M_43(v)` genuinely has `0` roots).

---

## 6. `G2.48` Scaffold: `Goldbach/Research/PairedContinuation/Batch14ActiveSupportFrechetAndCatalanProductTransfers.lean`

- **Target path:** `ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Batch14ActiveSupportFrechetAndCatalanProductTransfers.lean` (`≤ 750`L, **100% pure discrete `ℕ/ℤ/ℚ`**, `0` `ℝ`/`ℂ` imports, standard `import` style matching `Batch13`).
- **Pre-verified Safe Imports:**
  - `Goldbach.Research.PairedContinuation.Batch13HeadHullSparsityAndLiftedVetoTransfers` (`G2.47`, `752`L)
  - `ExactSpecies.Catalan.CatalanWeightingFunctions` (verified `module`, `285`L, pure `ℚ`: `catalanWeightQ`, `catalanWeightQ_mul`, `markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries`)
  - `ExactSpecies.ExactSpecies_canonicalDefinitions` (`ExactSpecies14`, `classify5Tuple`)
  - `Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37` (E04/E10 & paired unit rail square extinction)
  - Canonical `#017`/`#125` quotient-clock / depth-band helpers (`0` `ℝ`/`ℂ`) as needed after quick header check.

### Four-Track Theorem Plan (`ARITHMETIC_IDENTITIES_Batch14.md` §§A.1–A.5 & `G2.48` Handoff 1–4)
1. **Track T1 — Clipped Quotient Clocks, Complete-Period Depth Cancellation & LPF Physical-Block Transfers:**
   - `#017` `gcd`-reduced quotient clock (`x = t A + r`, `g = gcd(A, p^e)`, `T = p^e/g`, `g ∣ r ∧ t ≡ -(r/g)(A/g)^{-1} mod T`) intersected with half-open wave seam `[a, b)` = disjoint union of clipped sub-intervals + proper-square onset guard `p^2 ≤ x`.
   - `#125` nested depth pulses `H_e(x) = p D_e(x) - D_{e-1}(x)`: complete-period zero-sum whenever `p^e ∣ W` and pairwise orthogonality `f < e`, composed with `G2.47` (`ordinal_block_physical_hull_le`, `lastCutGroupedCap_le_chain`, `dimensionless_spend_factorization_and_decay`, `batch13_balanced_stagewise_survival_transfer`).
2. **Track T2 — Physical Quotient Fréchet Cells & Guarded Two-Prime Single-Hit Moment Distribution:**
   - Instantiate `G2.47`'s `bilateral_frechet_partition_and_jSmall_twin_survival` and `two_level_grouped_occupancy_bounds` with physical quotient cells `⌊x / 210⌋` (including refinement monotonicity under partition refinement).
   - Guarded two-prime phase-pair distribution over `N` live sites (`q_1, q_2` with explicit 4-distinct-root hypothesis across frame sites, noting `q > 6(L - 1) + 2` sufficient guard and `q = 5, d = 5` Tier-B counterexample): zero-kill `(q₁ - 2N)(q₂ - 2N)`, one-kill `2N(q₁ + q₂ - 4N) + 4N` (diagonal + off-diagonal), two-kill `4N(N - 1)`, exact sum identity `q₁ q₂`, and moment link into `Gate4CharacterFTDMOriginWeld` (`R13a→R13b`).
3. **Track T3 — H1 Quotient-Zone Interval, Active-Support Cauchy–Schwarz Floors & Fine-14 Register Partition:**
   - Exact H1 guarded product `pqk ∈ [L, R]` membership characterization by the two endpoint inequalities on `q` in `[max(c+1, ⌈L/(pk)⌉), min(⌊R/(pk)⌋, ⌊B_dense/p⌋, pk)]`.
   - Zero-hit support stripping invariance (`C_feas = C_+`, fixed `Q` and `L_C`), composed with `G2.47`'s `active_support_kappa_factorization_and_equality` + both pure-`ℕ` prime-hit Cauchy–Schwarz lower bounds:
     `N - ⌊√((a - G) L₂)⌋ ≤ G'` (uncentered) and `⌈(G N - ⌊√(G(a - G)(a L₂ - N²))⌋) / a⌉` (centered).
   - Fine-14 prime exponent decomposition `e = ρ + 2s + 3c` (`ρ = [e = 1]`, `c = [e ≥ 3 odd]`, `s = ⌊e/2⌋ - c`) with LPF/GPF disjointness and square vs distinct-semiprime vs parity-of-`Ω` separation.
4. **Track T4 — Cubic Goldbach Debit `W = F - U`, Squarefree CRT Fiber Lift, Polygonal Carrier & Finite Catalan Projection:**
   - Strict cubic horizon `(z + 1)^3 > max U` (`W = F - U` pointwise on the PA donor carrier vs disjoint semiprime bank `U`), squarefree CRT fiber-complement lift preserving complete physical residues (`coordFiberComplement_comm`, `exact_divisor_inclusion_exclusion_and_fiber_step`) + unit donor-self exception (`E - x = t`).
   - Prime-gonal carrier identity `P_p(b + L) - P_p(b) = L U ⟺ (p - 2)(b + (L - 1)/2) = U - 1` (`U = E - L`, `L` positive odd, `b ≥ 0`, `p ≥ 3`) + diagonal `L = p` specialization `p - 2 ∣ E - 3`, linked to chiral counts `(W ± χ_4)/2` and `E04/E10` (`(R5,R7)`, `(R7,R11)`, `(R7,R7)`) square extinction.
   - **Pure-`ℚ` Catalan Raster Projection & Abel Summation:** Species-masked Catalan sum `C_s(X) = ∑_{n ≤ X} R(n)[τ(n) = s] · catalanWeightQ n`, mirrored pair product `catalanWeightQ a * catalanWeightQ (E - a) = catalanWeightQ (a * (E - a))` via `catalanWeightQ_mul`, consistency with `markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries`, and finite-carrier Abel summation by parts (`∑_{n=1}^N w(n) χ_4(n)/n² = A(N)/N² + ∑_{n=1}^{N-1} A(n)(1/n² - 1/(n+1)²)`).
   - **Scope Boundary (`LAW-4` Pure Discrete vs. External Infinite-Series Formalization):** `REPORT_Codex_GapPlacement_Batch14.md` & `ARITHMETIC_IDENTITIES_Batch14.md` cite OpenAI's September 2026 `openai/math` Lean formalization (`github.com/openai/math/blob/main/lean/docs/005.md` / `Catalan.lean`) for the full odd-address infinite series `G = β(2)`. Because `Goldbach/Research/**` enforces strict pure-discrete `LAW-4` quarantine (`0` `ℝ`/`ℂ` imports), `G2.48` formalizes strictly the exact finite pure-`ℚ` Catalan weights (`catalanWeightQ`, `catalanWeightQ_mul`), species projections, and finite-carrier Abel summation, leaving any analytic infinite-series comparison strictly in Stage 10 (`RiemannHypothesis/Research/**`).

---

## 7. Post-Reboot / Post-`task-22105` Sequential Execution & Verification Order

When resuming after `task-22105` finishes (or after a system reboot):
1. Check `manage_task` / `.system_generated/tasks/task-22105.log` to verify `task-22105` state (`GRH36`–`GRH39` + `Slack_Ledger_v1.md`).
2. Run Python hygiene check across `RiemannHypothesis/Research/**` (`< 900`L, `module` line 1, `0` forbidden tokens even in comments/identifiers, specifically stripping any `\bomega\b`/`\bdecide\b`/comment forbidden words in `GRH36`–`GRH39` files).
3. Author and check `RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean` (`GRH40`) sequentially with `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem env lean -D warningAsError=true ...`.
4. Author and check `RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean` (`GRH41`) sequentially with `lake ... env lean -D warningAsError=true ...`.
5. Author and check `Goldbach/Research/PairedContinuation/Batch14ActiveSupportFrechetAndCatalanProductTransfers.lean` (`G2.48`) sequentially with `lake ... env lean -D warningAsError=true ...`.
6. Run ONE unified build gate (never concurrent):
   `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build GoldbachResearch TwinPrimesResearch RiemannHypothesisResearch`
7. Refresh the strict audit:
   `python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib`
   confirming `passed=True`, `errors=[]`, `warnings=[]`, `152/152`, `rc_quarantine_verified=True`.
8. Sync `Tracking/Slack_Ledger_v1.md`, all 6 Tier-1 tracking files (`00_Tracking_Index.md`, `Closures.MD`, `GRH_Stage10_Research_Running_Log.md`, `Goldbach_Unconditional_Theory_Tracker.md`, `Goldbach_Proof_Path_Scoreboard.md`, `Legendre_Unconditional_Theory_Tracker.md`), and `TwinPrimes/Research/TwinPrimes_Research_Running_Log.md` with verified `G2.47`, `G2.48`, `R13a→R13b`, and `GRH36`–`GRH41` metrics + three-tier `(A)`/`(B)`/`(C)` labels.
9. Verify `git status --short` shows `0` edits to `#001`–`#152`, `lakefile.toml`, or `LegendreClosure/**`, `0` files `≥ 25 MB`, and `0` `git commit`/`push`.

---

## 8. Clean Pause Checkpoint Before System Reboot (`2026-11-26 02:22 -07:00`)

- **Background Tasks & Processes:** `task-22105` (Stage 10 orchestrator) and `task-22407` (watcher schedule) were cleanly cancelled (`manage_task list`: zero background tasks running; `ps`: zero `lean` or `lake` processes running).
- **Verified Saved State on Disk (`git status --short`, 0 edits to `#001`–`#152`, `lakefile.toml`, or `LegendreClosure/**`):**
  - **Phase H0 + Step 2 (`G2.47` + `R13a→R13b`):** Complete and verified (`lake build GoldbachResearch TwinPrimesResearch` `8,403` jobs exit `0`, `#print axioms` clean).
  - **Phase 2 `W1` (`GRH36`, completed by `task-22105`):**
    - [`RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean`](../RiemannHypothesis/Research/LcmAnchorChebyshevPsiBridge.lean) (`884` lines)
    - [`RiemannHypothesis/Research/EFTGlobalWeilBasisAndTailEngine.lean`](../RiemannHypothesis/Research/EFTGlobalWeilBasisAndTailEngine.lean) (`882` lines)
    - [`RiemannHypothesis/Research/AllDimWeilToeplitzSpectralAndSquarorialEngine.lean`](../RiemannHypothesis/Research/AllDimWeilToeplitzSpectralAndSquarorialEngine.lean) (`877` lines)
  - **Phase 2 `W2` (`GRH37`, partial on disk prior to pause):**
    - [`RiemannHypothesis/Research/WalkupBinomialTuranAndCyclotomicBridge.lean`](../RiemannHypothesis/Research/WalkupBinomialTuranAndCyclotomicBridge.lean) (`866` lines, `module` on line 1, `0` forbidden tokens, all 8 `#print axioms` present — **pending `-D warningAsError=true` Lean check upon resume**)
    - `RiemannHypothesis/Research/G3GuardDiscriminantsAllNTuran.lean` (not yet written)
  - **Untouched Queue Ready for Post-Reboot Execution:**
    - `Phase 2 W3` (`GRH38`: `ZetaZeroFreeStrip.lean`, `UnconditionalHemisphereZeroFreeRegion.lean`, `DeuringHeilbronnToTwinGate4Bridge.lean`) — untouched
    - `Phase 2 W4` (`GRH39`: `NativeSpeciesEulerDecouplingBridge.lean`) — untouched
    - `GRH40` (`EvenOmegaSquareAndPBExactFlicker.lean`) — scaffolded in §4
    - `GRH41` (`ExactFlickerEpsteinSiegelPositivityBridge.lean`) — scaffolded in §5
    - `G2.48` (`Batch14ActiveSupportFrechetAndCatalanProductTransfers.lean`) — scaffolded in §6
    - `Tracking/Slack_Ledger_v1.md` + 6 Tier-1 ledger sync — pending final unified build & audit
- **Post-Reboot Resume Sequence (just say `"resume from Hardening_And_Batch14_Scaffolding_Plan.md"`):**
  1. Audit hygiene (`< 900`L, `module`, `0` forbidden tokens even in comments) on `W1` files + `WalkupBinomialTuranAndCyclotomicBridge.lean` and run `lake env lean -D warningAsError=true` on `WalkupBinomialTuranAndCyclotomicBridge.lean`.
  2. Author & `-D warningAsError=true` verify `G3GuardDiscriminantsAllNTuran.lean` (`GRH37` completion).
  3. Execute `Phase 2 W3` (`GRH38`), `Phase 2 W4` (`GRH39`), `GRH40` (§4), `GRH41` (§5), and `G2.48` (§6) sequentially (`< 900`L, `LAW-1`–`LAW-5`, strict 3-way `(A)`/`(B)`/`(C)` separation).
  4. Run ONE unified `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build GoldbachResearch TwinPrimesResearch RiemannHypothesisResearch`, refresh `audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib`, write `Tracking/Slack_Ledger_v1.md`, and sync all 6 Tier-1 ledgers + `TwinPrimes_Research_Running_Log.md`.

---

## 9. Completion Receipt (`2026-11-26`)

- **All Targets Built & Verified:**
  - `GRH36`–`GRH41` (`RiemannHypothesis/Research/`, `176/176` `< 900`L, max `898`L, `hits={}`, `0` overrides), `G2.47` (`752`L) & `G2.48` (`682`L) (`0` `ℝ`/`ℂ` imports `LAW-4`), and `R13a→R13b` (`Gate4CharacterFTDMOriginWeld.lean`, `890`L) all verified under `-D warningAsError=true` (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).
  - Unified build `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem build GoldbachResearch TwinPrimesResearch RiemannHypothesisResearch`: **PASS (`8,910` jobs, exit `0`)**.
  - Strict audit `audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib`: **`passed=True` (`152/152`, `rc_quarantine_verified=True`, `errors=[]`, `warnings=[]`)**.
  - `Slack_Ledger_v1.md` authored and all 6 Tier-1 ledgers + `TwinPrimes_Research_Running_Log.md` synced.
