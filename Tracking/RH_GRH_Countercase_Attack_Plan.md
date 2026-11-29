# `ExactFlickerTheorem` — RH / GRH Countercase Attack Plan (`C1` / `C2` / `C3`)

**Created:** `2026-11-28` (`ExactFlickerTheorem v1.15.3` + `G2.67` / `GRH62a` / `GRH62b`)  
**Master Directory:** [00_Tracking_Index.md](00_Tracking_Index.md) · [Closures.MD](Closures.MD) · [Slack_Ledger_v1.md](Slack_Ledger_v1.md) · [GRH_Stage10_Research_Running_Log.md](GRH_Stage10_Research_Running_Log.md)

> [!IMPORTANT]
> **Goal — Global Countercase Contradiction (`Assume ∃ ρ₀ with 1/2 < Re(ρ₀) < 1 and ζ(ρ₀) = 0 (or L(ρ₀, χ) = 0) → derive ⊥`):**  
> Do **not** grind degree-by-degree (`d → d + 1`) or single-discriminant certificates. `ExactFlickerTheorem v1.15.3` already machine-checks ~80% of the Countercase translation layer, narrowing any hypothetical off-line zero down to **3 global attack lanes (`C1`, `C2`, `C3`)** governed strictly by our **4-Step Bisection-to-Symbolic Discipline** (`Python falsification first → Carrier Lock → Bisection Identity → Symbolic Lean 4.36 < 900L LAW-5`).

---

## 0. Mandatory Core Invariants & Hard Gates (Never Drop or Downgrade)

Every probe, formalization, and theorem along `C1`/`C2`/`C3` MUST preserve both `GEMINI.md` invariant frameworks:

1. **8-Point Core Mathematical Invariants:**
   - Pure `PA-PA` channel from exact $\Phi_{0 \to t}$ (`A.1` + `A.3` + `A.4`, zero `gcd`, zero black-box prime filters);
   - Disjoint LPF/GPF first-ownership ($\sum_{q \le \sqrt{E}} |H_q^{\mathrm{LPF}}| = |A_{\mathrm{miss}}|$, zero raw-strike double-counting);
   - Full OMC 6-cardinality conservation + Subset-2 tensor slice / `F37` phase-shift / chiral $\eta^{\chi_4(x_L)}$ (never cancel $\chi_4(x_L)\chi_4(E - x_L)$);
   - One-Arm Ratchet Repeating Middle Core (`A.7`, inside-out & outside-in $\mathbb{N}$-safe Reverse-Step Transpose);
   - Master Factorial Anchor $A = N!$ + K-orial $K(a, L)$ + Squarorial-Factorial $(N!)^2$ (`#037`/`#038`) + `#151` `lcmAnchor`;
   - 3-Pair Mod-12 split & progressive $M_N = 4 W_N$ square extinction (`A.8`);
   - Mirrored OMC Void-Cardinality Polynomial $F_{P_E}^{\mathrm{OMC}}$ & Combined Shadow Band $\Phi_E^{\mathrm{Sh}}$;
   - Strict separation of routes and neutral scientific framing (preserve all `RH-GUARD-*`, `GB-GUARD-*`, `Q*-OBS` guardrails).
2. **4 Hard Coordinate & Cutoff Gates (`CurrentInstructions-FromJesse.txt`):**
   - **Full `(t_wave, r_slot, u_cof, rem)` Carrier (Zero Naked CRT):** Lift moduli onto `#010` `GridCoord A` + `#013` `WaveShearQuotientWitness` ($A \cdot t_{\mathrm{wave}} + r_{\mathrm{slot}} = d \cdot u_{\mathrm{cof}} + \mathrm{rem}$); never drop `u_cof` into bare 1D congruence proxies.
   - **Anchored Prefix/Tail Bisection (Not Binary Halving):** Freeze Wave 0 $[1, A)$ at anchor $H$ (or $A$) without resetting it and propagate symbolic Wave Tails $\bigsqcup_{t \ge 1} [tA, (t+1)A)$ before Catalan/Dirichlet evaluation.
   - **Square Cutoff Only:** Keep $q \le \lfloor \sqrt{U} \rfloor$ as the sole primary composite boundary (zero CubeShell sieve proxies).
   - **Disjoint Pvens $q > 2$ & Chiral Split $W^\pm$:** Replace bare odd/modulus-2 approximations with disjoint Pven owners $q > 2$ and chiral-split $W^\pm$ lanes while honoring `RH-GUARD-28` Mellin collars and `RH-GUARD-16b` dynamic anchor scaling.

---

## 1. Live Machine-Checked Countercase Infrastructure (`v1.15.3` + `G2.67` / `GRH62a` / `GRH62b`)

### 1.1 Countercase Translation & Existing Zero-Exclusion Engines

| Layer | Module | Verified Theorem(s) | Countercase Role |
|---|---|---|---|
| **`#085` Open Unit Disk** | [UnitCircleLiLaguerreAndFlickerBridge.lean](../RiemannHypothesis/Research/UnitCircleLiLaguerreAndFlickerBridge.lean#L112) | `riemannHypothesisTarget_iff_unitDisk_nonzero`, `dirichlet_grh_iff_charUnitDiskH_nonzero` | Maps any off-line zero $\rho_0$ ($\beta_0 > \frac12$) bijectively to a countercase root $u_0 = 1 - 1/\rho_0$ strictly inside `‖u₀‖ < 1`. |
| **Li Blowup Equivalence** | [UnitCircleLiGrowthCriterion.lean](../RiemannHypothesis/Research/UnitCircleLiGrowthCriterion.lean#L267) | `riemannHypothesisTarget_iff_xi_li_limsup_le_one`, `lighthouse_bisection_conservation_and_contraction` | Any zero `‖u₀‖ < 1` forces exponential blowup $\limsup_{n\to\infty} |\lambda_n|^{1/n} = 1/\|u_0\| > 1$, linked directly to FTDM lighthouse bisection + Laguerre–Li generating function. |
| **Pólya–Jensen Credits** | [PhysicalThetaJensenEquivalenceBridge.lean](../RiemannHypothesis/Research/PhysicalThetaJensenEquivalenceBridge.lean#L526-L583) | `all_jensen_of_transverse_credits`, `all_jensen_of_annular_angular_credits` | Reduces eliminating every countercase zero to uniform annular or transverse phase credits on the physical theta waveform. |
| **High-Shift & Low-Deg** | [ConstructiveHighShiftGORZBridge.lean](../RiemannHypothesis/Research/ConstructiveHighShiftGORZBridge.lean#L179-L331) | `constructive_highShift_zeroFree_and_tail_concentration`, `q3_obs5_finite_prefix_residual_decomposition` | **Already eliminates** every non-real countercase root in the constructive Kim–Lee high-shift regime $n \ge N_*(d)$ (joining unconditional $d \le 4$ for all $n$ via `GRH17b`/`18`/`18b` and $d + n \le 13$ via `GRH58b` [XiDegree13AndDedekindTriangleTheorem.lean](../RiemannHypothesis/Research/XiDegree13AndDedekindTriangleTheorem.lean)). |
| **Sector & Offset IBP** | [ChasseSectorAndQuarticWalshRestorationEngine.lean](../RiemannHypothesis/Research/ChasseSectorAndQuarticWalshRestorationEngine.lean#L114), [OffsetAwareLaguerreIBPAndGuard40Bridge.lean](../RiemannHypothesis/Research/OffsetAwareLaguerreIBPAndGuard40Bridge.lean) | Chasse sector $d \le \lfloor 1/\sin^2\delta\rfloor$, `GRH61d` `assocLaguerreQ_critical_point_ibp_offset_excess_split` | Traps remaining Jensen countercase strictly in `0 ≤ n < N_*(d)` (`d ≥ 5`), with offset-aware IBP (`RH-GUARD-40`) separating origin vs. excess channels. |
| **Stechkin & `ProjRat`** | [StechkinHigherCosineStripWideningEngine.lean](../RiemannHypothesis/Research/StechkinHigherCosineStripWideningEngine.lean), [ProjRatHemisphereBridge.lean](../RiemannHypothesis/Research/ProjRatHemisphereBridge.lean#L214) | `riemannZeta_stechkin_k4_zero_free_1820`, `w_south` (`GRH61c`) | Excludes every countercase zero in the `1/1820` Stechkin strip and `1/2500` `#085` South-Pole ball (`1/1410`, `1/2700`, `1/15000` for Dirichlet $L$). |
| **DH & Pven Dipole** | [DistinctCharDeuringHeilbronnTightEngine.lean](../RiemannHypothesis/Research/DistinctCharDeuringHeilbronnTightEngine.lean), [PvenDipoleAbelGainAndHybridCollarEngine.lean](../RiemannHypothesis/Research/PvenDipoleAbelGainAndHybridCollarEngine.lean) | `GRH61a` (`1/42` DH), `GRH61b` (`#010`/`#013` dipole), [ExternalMathStage10CrossWiringBridge.lean](../RiemannHypothesis/Research/ExternalMathStage10CrossWiringBridge.lean) | Unconditional distinct-character `1/42` Deuring–Heilbronn repulsion, Pven chiral mod-4 antipodal cancellation, & hybrid `SD2/2^k` collar. |
| **Euler-Tail Bridges** | [ZetaEulerTailStabilizationBridge.lean](../RiemannHypothesis/Research/ZetaEulerTailStabilizationBridge.lean), [DirichletEulerTailGRHBridge.lean](../RiemannHypothesis/Research/DirichletEulerTailGRHBridge.lean) | `GRH62a` (`RH-GUARD-41` disproof), `GRH62b` `dirichletEulerTailGRHContract_iff_unitDisk` | Exact `ζ_{>B}(s)` & `L_{>B}(s, χ)` zero preservation on `Re(s) > 0` and `#085` `‖u‖ < 1`, explicit `σ > 1` tail bounds, and non-vacuous non-principal (`χ ≠ 1`) GRH bridge. |
| **`lcmAnchor` & Chebyshev** | [MultiplicativeChebyshevLogFreeEngine.lean](../Goldbach/Research/PairedContinuation/MultiplicativeChebyshevLogFreeEngine.lean), [MultiplicativeChebyshevRealBridge.lean](../RiemannHypothesis/Research/MultiplicativeChebyshevRealBridge.lean) | `G2.66` / `GRH62` `chebyshevPsi_exp_eq_lcmAnchorUpTo`, `eulerPincer_real_sound` | Pure-discrete `lcmAnchorUpTo = e^{\psi(B)}` & `#150` Euler pincer bridged cleanly to real Chebyshev $\vartheta, \psi$. |

### 1.2 Bridge Health Audit (`ComplexBridge/` & `#150`/`#151` Euclidean Fractions)

Direct source inspection across `ExactFlickerTheorem v1.15.3` confirms **neither `RiemannHypothesis/ComplexBridge/` nor `#150`/`#151` Euclidean Fractions has any bug or structural defect preventing calculations**:

- **Complex Bridge (`RiemannHypothesis/ComplexBridge/` — `9` Modules, `3,362`L, Healthy):**
  - [ClockToThetaMellinAbsorber.lean](../RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean) (`831`L) & [DirichletMellinAbsorberBridge.lean](../RiemannHypothesis/ComplexBridge/DirichletMellinAbsorberBridge.lean) (`650`L) prove exact identity of FTDM Mellin absorbers with Mathlib's `completedRiemannZeta` and `completedLFunction` for all even/odd primitive characters.
  - [LighthouseQuadrupoleContinuation.lean](../RiemannHypothesis/ComplexBridge/LighthouseQuadrupoleContinuation.lean) (`607`L) proves `screenedWaveBlock_summable_of_neg_one_lt_re` ($\operatorname{Re}(s) > -1$) and `signedLighthouseWaveBlock_summable_of_pos_re` ($\operatorname{Re}(s) > 0$).
  - [DualChannelSQABackbone.lean](../RiemannHypothesis/ComplexBridge/DualChannelSQABackbone.lean) & [NativeOmegaV4_QuarterTurnEulerBridge.lean](../RiemannHypothesis/ComplexBridge/NativeOmegaV4_QuarterTurnEulerBridge.lean) prove exact Euler-channel decoupling and quarter-turn anchor orthogonality.
- **Euclidean Fractions (`#150` & `#151` — Healthy, Pure Discrete):**
  - `#150` [EuclideanFractionSignatures.lean](../Topologies/EuclideanFractionSignatures.lean) (`877`L, `41` defs, `32` thms) and `#151` [EuclideanAnchorBridge.lean](../FlickerWaveform/EuclideanAnchorBridge.lean) (`800`L, `10` defs, `21` thms) provide verified `FractionPair`, `ConvergentMatrix`, `ef25_factorial_tail_pincer`, `primorialAnchor`, `korialAnchor`, `squareorialAnchor`, and `lcmAnchorNat`.
- **Two Real Analytic / Wiring Boundaries (Not Bugs):**
  1. **Mathlib `v4.36.0` Hadamard / Explicit-Formula Boundary:** Mathlib `v4.36.0` does not yet ship Hadamard product factorization of $\xi(s)$ or contour-shifted Perron / Guinand–Weil Explicit Formula. Consequently, `6` Weil-positivity modules (`UnitCircleLiLaguerreAndFlickerBridge`, `GuinandWeilExplicitFormulaBridge`, `AllDimWeilToeplitzSpectralAndSquarorialEngine`, `CompactSupportZeroTailWeilPositivityBridge`, `EFTGlobalWeilOperatorBisectionEngine`, `HyperbolicPoleFilterCompactWeilEngine`) take `TrueWeilExplicitFormulaContract` as an explicit hypothesis. **Pólya–Jensen (`C2`), Stechkin/DH/non-principal strips (`C3`), and `#085` Li growth run unconditionally today without this boundary.**
  2. **`#150`/`#151` Stage-10 Under-Wiring:** Currently `0/283` modules in `RiemannHypothesis/Research/` import `#150` directly and only `2/283` import `#151` (`AllKPowerAbsorberEulerAndLogFreeRatioBridge`, `LcmAnchorChebyshevPsiBridge`). Wiring `#150` exact rational pincers + `#151` `primorialAnchor`/`lcmAnchorNat` directly onto `LighthouseQuadrupoleContinuation.screenedWaveBlock_summable_of_neg_one_lt_re` ($\operatorname{Re}(s) > -1$) will replace ad-hoc `P = 10^5` integer-scaled interval code and attach dynamic Option A + Option B anchor scaling (`W_B ≈ √x`) directly inside the critical strip.

---

## 2. Formalized Obstruction Boundaries (What Cannot Trigger the Countercase Alone)

Before committing Lean effort to any countercase route, honor all empirical & analytic obstructions established alongside `v1.15.3`:

1. **Beurling-Prime Test (Why Purely Multiplicative Bounds Cannot Imply RH):**
   - Generic Euler products and abstract disjoint LPF first-ownership counts depend only on a formal prime sequence $\{p_k\}$ and never distinguish $\mathbb{N}$ from generalized Beurling prime systems (which can have off-line zeros inside the critical strip).
   - **Rule:** Any valid countercase mechanism **must** invoke arithmetic properties unique to $\mathbb{Z}$'s additive lattice: **FTDM Prime Pulse Generator (`A.1`–`A.4`)** + **`#010`/`#013` Quotient-Shear ($A t_{\mathrm{wave}} + r_{\mathrm{slot}} = d u_{\mathrm{cof}} + \mathrm{rem}$)** + **additive–multiplicative functional symmetry** ($\theta(1/t) = \sqrt{t}\,\theta(t)$, $\xi(s) = \xi(1-s)$, Guinand–Weil Explicit Formula, or Pólya–Jensen integral transforms).
2. **Option A + Option B Dynamic Scaling (`W_B ≈ √x`) & Disjoint Band-3 LPF Sign Cancellation:**
   - Even with 100% disjoint LPF first-ownership (`0` overlap, `0` PIE), even with dynamic `W_B ≈ √x`, and even assuming an inductive error bound $|\Delta(y)| \le y^\Theta$ ($\frac12 \le \Theta < 1$), summing **unsigned** absolute values across disjoint Band-3 LPF owners $q \in (x^{1/3}, \sqrt{x}]$ overshoots the target order $x^\Theta$:
     $$\sum_{x^{1/3} < q \le \sqrt{x}} \left(\frac{x}{q}\right)^\Theta \sim \frac{2\, x^{(1+\Theta)/2}}{(1 - \Theta)\log x} \gg x^\Theta \qquad (\Theta = 0.5 \mapsto 0.75,\;\; 0.8 \mapsto 0.90,\;\; 0.9 \mapsto 0.95).$$
   - **Live Exact Benchmark (`x = 10^6`, `143` disjoint LPF owners $q \in (100, 1000]$, `42,286` composites):** Signed $\sum_q (\psi(\lfloor x/q \rfloor) - \lfloor x/q \rfloor) = +65.31$ (`75` positive / `68` negative) vs. unsigned $= 1,084.21$ (**`16.6×` cross-prime sign cancellation**); meanwhile bare $\pi(y) - \operatorname{li}(y)$ without `SQ-A` prime-square correction is negative on `143/143` fibers (summing to `-1,966.96`).
   - **Rule:** Never aggregate Band-2/Band-3 LPF residuals via unsigned triangle inequality; preserve signed / Fourier / Pven dipole phase cancellation.
3. **$P_8\# = 9,699,690$ Exponent Trichotomy:**
   - Finite primorial filtering removes `82.90%` of integers (`91.08%` of composites $\le 200{,}000$), captures **`99.79%`** of Goldbach modular variance ($(p-1)^{-3}$, $\alpha = 3$), and captures **`97.72%`** of $\sum p^{-2}$ ($\alpha = 2$), yet removes **`0%`** of the asymptotic critical-line tail ($\alpha = 1/2$, $\sum_{p > 19} p^{-1/2} = +\infty$) and removes **`0`** nontrivial zeta zeros (`GRH62a`).
   - **Rule:** Never treat fixed primorials/wheels as asymptotically RH-closing (`RH-GUARD-16b`, `GB-GUARD-01`, `GB-GUARD-22`).
4. **`RH-GUARD-41` Pole Trap & Optional Akatsuka (`2017`) Variant:**
   - Proved unconditionally in `GRH62a` ([ZetaEulerTailStabilizationBridge.lean](../RiemannHypothesis/Research/ZetaEulerTailStabilizationBridge.lean)): raw $\zeta_{>B}(s) \to 1$ fails on $\operatorname{Re}(s) > 1/2$ ($\zeta(3/4) \approx -3.441285 < 0 \implies \zeta_{>B}(3/4) \to 0^-$; Gate `G0` `g2_end_tail = -0.000034`; off-axis $s = 0.75 + 2i$ rebounds `0.26207@B=59 → 1.10180@B=200k` under the $s = 1$ pole).
   - **Two Clean Ways Past `RH-GUARD-41`:** (i) move to **non-principal entire $L(s, \chi)$ (`GRH62b`, Lane `C3`)** which has zero $s = 1$ pole, or (ii) optionally test Akatsuka's (`2017`) pole-corrected zeta tail $\exp(\operatorname{li}(B^{1-s}))\,\zeta_{>B}(s)$ (`Probe CC-3b`).
5. **`Wantzel–Hölder` / `Viète` Guardrail (`Cauchy and Negative Numbers.pdf` pp. 1–9):**
   - Purely algebraic real-radical identities (`casus irreducibilis`, Cardano/Bombelli) cannot bypass Wantzel–Hölder impossibility or discharge analytic RH, though Viète's triple-angle cubic discriminant $4p^3 \ge 27q^2$ aligns directly with our degree-3 Jensen criterion (`GRH7c`) and `#150` `RationalPincer` root bracketing.

---

## 3. The Three Global Countercase Attack Lanes

### Lane `C1` — `#085` Unit-Disk Li / Dynamic `W_B ≈ √x` Signed Schur–Weil Positivity
- **Countercase Trigger:** Assume $\exists u_0$ with $\|u_0\| < 1$ and $H_\xi(u_0) = 0$. By [UnitCircleLiGrowthCriterion.lean](../RiemannHypothesis/Research/UnitCircleLiGrowthCriterion.lean), $1/\bar{u}_0$ lies outside the disk, forcing $|\lambda_n|$ to blow up exponentially ($\limsup |c_n|^{1/n} = 1/\|u_0\| > 1$) and forcing the Weil/Schur/Toeplitz quadratic form $W(g * \tilde{g})$ to take a strictly negative eigenvalue on some finite-support test vector $g$.
- **Exact Open Wall (`Q2-OBS`, `RH-GUARD-36`, + `TrueWeilExplicitFormulaContract`):** [SchurContractionAndGrenanderSzegoLimitEngine.lean](../RiemannHypothesis/Research/SchurContractionAndGrenanderSzegoLimitEngine.lean#L731) and [Batch23CoerciveMetricNestingAndSchurPivotEngine.lean](../RiemannHypothesis/Research/Batch23CoerciveMetricNestingAndSchurPivotEngine.lean#L482) already formalize Schur contraction, Pick PSD, and principal Schur-pivot nesting, while `RH-GUARD-36` blocks fixed-width (`H = 27720`) constant-step Fejér matrices via non-monotone Rayleigh collapse. The missing link is a **dynamically anchored (`W_B ≈ √x`), signed** basis avoiding fixed-anchor `RH-GUARD-16b` dilution and unsigned LPF blowup.
- **ExactFlicker Mechanism:** Couple [EFTGlobalWeilBasisAndTailEngine.lean](../RiemannHypothesis/Research/EFTGlobalWeilBasisAndTailEngine.lean) + `G2.66`/`GRH62` (`lcmAnchor` $\leftrightarrow e^\psi$) + `#010`/`#013` anchored wave-tail bisection directly into the signed FTDM/Laguerre–Li Gram matrix so prime-side sums retain cross-prime cancellation instead of triangle-inequality bounds (and optionally connect `#150`/`#151` to `LighthouseQuadrupoleContinuation` on $\operatorname{Re}(s) > -1$).

### Lane `C2` — Pólya–Jensen `0 ≤ n < N_*(d)` Wedge Closure (`∀ d ≥ 5`)
- **Countercase Trigger:** Assume $\exists \rho_0$ with $\beta_0 \neq \frac12$. By `GRH7a`, some Jensen polynomial $J^{d,n}$ has a non-real root. Because `GRH17b`/`18`/`18b` close $d \le 4$ ($\forall n$), `GRH58b` closes $d + n \le 13$, and `GRH59c` (`ConstructiveHighShiftGORZBridge`) constructively closes all $n \ge N_*(d)$ ($\forall d \ge 1$), **any countercase non-real root is trapped inside the finite-shift wedge $0 \le n < N_*(d)$ for $d \ge 5$**.
- **Exact Open Wall (`Q3-OBS`):** Closing the gap between Chasse's Sector Theorem ($d \le \lfloor 1/\sin^2\delta\rfloor$, [ChasseSectorTheoremEngine.lean](../RiemannHypothesis/Research/ChasseSectorTheoremEngine.lean)) and Kim–Lee's constructive $N_*(d)$ ([KimLeeBesselPhaseConcentrationEngine.lean](../RiemannHypothesis/Research/KimLeeBesselPhaseConcentrationEngine.lean)) via a **uniform all-$d$ annular angular credit** ([PhysicalThetaJensenEquivalenceBridge.lean](../RiemannHypothesis/Research/PhysicalThetaJensenEquivalenceBridge.lean#L526-L583)), without case-by-case $d \to d + 1$ grinding.
- **ExactFlicker Mechanism:** Apply anchored prefix/tail bisection on the physical theta / PrimeEX waveform (`GRH8` even-depth cancellation + `GRH61d` offset-aware IBP `RH-GUARD-40` split) to test whether `0 ≤ n < N_*(d)` admits a uniform annular angular credit lower bound as a function of $d$ and $n$.

### Lane `C3` — Non-Principal Entire $L(s, \chi)$ Countercase (Zero $s = 1$ Pole)
- **Countercase Trigger:** Assume $\exists \rho_0$ with $\frac12 < \operatorname{Re}(\rho_0) < 1$ and $L(\rho_0, \chi) = 0$ for a primitive non-principal character $\chi \neq \chi_0$ (starting with $\chi_{-4}$). Because $L(s, \chi)$ is **entire** (no $s = 1$ pole), **`RH-GUARD-41` does not apply** and `GRH62b` proves direct equivalence on `Re(s) > 0` and `#085` `‖u‖ < 1`.
- **ExactFlicker Mechanism:** Combine `GRH62b` (`DirichletEulerTailGRHBridge`), `GRH61b` (`#010`/`#013` Pven chiral mod-4 antipodal dipole cancellation + hybrid `SD2/2^k` collar), and `GRH61a` (`1/42` distinct-char DH) to test zero-free strip widening past `GRH60b`'s `1/15000` real-character constant and stabilized $L_{>B}(s, \chi_{-4})$ convergence inside $\frac12 < \sigma < 1$.

---

## 4. Mandatory 4-Step Bisection-to-Symbolic Execution Protocol (`Step 0`–`Step 4`)

### Step 0 — Clean `v1.15.3` Baseline *(Completed)*
- Canonical kernel `152/152` active (`0` stubs, `0` `maxHeartbeats`, `0` forbidden tokens, `AxiomAudit.lean` `726/726` clean), unified 4-research-lib build PASS (`9,283` jobs), `G2.67` (`GB-GUARD-22`), `GRH62a` (`RH-GUARD-41`), `GRH62b`, and Gate `G0` verified, plus strict audit **`passed=True, errors=[], warnings=[]`**.

### Step 1 — Parallel Python Empirical Bisection & Falsification Sprint (`CC-G0`) & Lean 4.36 Shortlist *(Completed)*

Executed [run_cc_g0_lab.py](../Python/run_cc_g0_lab.py) → [cc_g0_lab_summary.json](../Python/cc_g0_lab_summary.json) (`all_probes_ok=true`, `45.462s`, `317.98 MB + 23.71 MB < 1 GB`) and formalized the surviving results + guardrails **`RH-GUARD-42/43/44`** across 4 `LAW-5`-clean modules (`AxiomAudit.lean` `753/753` clean, `9,291`-job unified build PASS, `audit_eft_skeleton_and_hygiene.py --strict-mathlib --audit-research` `passed=True`, `research_files=527 (zero_debt=256, baselined=271)`):

1. **`GRH63a` (`RH-GUARD-42`, `208`L, `5/5` clean — [WeilDynamicAnchorGuard42AndSchurBridge.lean](../RiemannHypothesis/Research/WeilDynamicAnchorGuard42AndSchurBridge.lean)):** Dynamic `w = 1/√x` scaling forces `576 x²` Toeplitz conditioning; `#085` Cayley pole breaks Schur-1917 `‖γ_k‖ < 1` (explicit depth-2 quartet `24/7 > 1`).
2. **`GRH63b` (`RH-GUARD-43`, `254`L, `7/7` clean — [JensenWedgeExactMuCutoffAndGuard43Bridge.lean](../RiemannHypothesis/Research/JensenWedgeExactMuCutoffAndGuard43Bridge.lean)):** Exact `d/dx J^{d+1,n} = (d+1) J^{d,n+1}`, `d=64, n=15` `20×` exact-`μ_n` compression (`79 ≤ 91` vs. `296`), Chasse Dirichlet first-zero ceiling (`χ_{+12}` `< 16`, `χ_{-4}` `< 37`), & fixed-`H` annular collapse.
3. **`GRH63c` (`RH-GUARD-44`, `154`L, `4/4` clean — [SiegelParityMD4AndLogCrestGuard44Bridge.lean](../RiemannHypothesis/Research/SiegelParityMD4AndLogCrestGuard44Bridge.lean)) + `G2.68` (`394`L, `11/11` clean, pure `LAW-4` — [ShiftParitySplitCollisionAndFibGearBridge.lean](../Goldbach/Research/PairedContinuation/ShiftParitySplitCollisionAndFibGearBridge.lean)):** `+D` shift-parity split-prime `r_D^{PX} = 2`, `M_D^{PX,(4)}` `2⁴ = 16` tower, discrete crest floor `≥ 1`, `ℤ` Cassini + `PseudoLucasLimiters`, & ring-generic NTT Parseval.

### Steps 2–4 — Carrier Lock, Bisection Formalization & Symbolic Lean 4.36
Only after `CC-G0` identifies surviving bounds (or sharp negative guardrails):
- **Step 2 (Carrier):** Lock `#010`/`#013` `(t_wave, r_slot, u_cof, rem)` + `#150`/`#151` `lcmAnchor` / `FractionPair` + `#085` disk (`u(s) = 1 - 1/s`) / `GRH62b` non-principal carrier; optionally bridge `#150`/`#151` into `LighthouseQuadrupoleContinuation`.
- **Step 3 (Bisection):** Formalize the exact empirical bisection threshold from `CC-1`/`CC-2`/`CC-3` as a closed identity / inequality without finite hardcodes.
- **Step 4 (Symbolic Lean 4.36):** Author strictly `< 900`-line `LAW-5`-clean modules inside `RiemannHypothesis/Research/`, register all public theorems in [AxiomAudit.lean](Build_Audits/AxiomAudit.lean), pass `-D warningAsError=true` + unified `lake build` + `audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib --audit-research` (`passed=True`), and log every new positive OR negative finding honestly in [Closures.MD](Closures.MD) & [GRH_Stage10_Research_Running_Log.md](GRH_Stage10_Research_Running_Log.md).

---

## 5. Ready-to-Plan Next `/teamwork` Run Checklist

When kicking off the next `/teamwork` session, select:
1. **Scope of `CC-G0` (Step 1 Parallel Python Probes):**
   - **Option A (Recommended):** Run all 3 probes in parallel (`CC-1` Dynamic Weil/Schur + `CC-2` Jensen Wedge + `CC-3`/`CC-3b` Non-Principal $\chi_{-4}$ Dipole & Akatsuka) before touching any `.lean` file.
   - **Option B:** Focus `CC-G0` deeply on one primary lane first (`C1`, `C2`, or `C3`).
2. **Optional Engineering Clean-Up Alongside `CC-G0`:**
   - Wire `#150` [EuclideanFractionSignatures.lean](../Topologies/EuclideanFractionSignatures.lean) + `#151` [EuclideanAnchorBridge.lean](../FlickerWaveform/EuclideanAnchorBridge.lean) onto `LighthouseQuadrupoleContinuation` in a dedicated `< 450`L opt-in `RiemannHypothesis/Research/` adapter (zero canonical `#001`–`#152` edits).
