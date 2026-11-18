# `ES_Zeros` Allow & Quarantine Triage Ledger (`v1.0` — Three-Tier Governance)

- **Version:** `v1.0`
- **Date:** `2026-11-17`
- **Audited Source Repository:** [ES_Zeros](file:///home/nothideokuze/NewMagik/ES_Zeros) (`leanprover/lean4:v4.36.0-rc1`, `338` root `.lean` files scanned via comment- & string-masked lexer + `ES_Zeros/logs/Theory_Tracker_v8_1.md`)
- **Target Clean-Room Kernel:** [ExactFlickerTheorem](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem) (`leanprover/lean4:v4.36.0`)
- **Aligned Ledgers:** [Theory_Tracker_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Theory_Tracker_v1.md), [Crosswalk_Ledger_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.md), [FiberSpace_Module_Triage_Ledger.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/FiberSpace_Module_Triage_Ledger.md)

---

## 0. Comment-Masked Hygiene Census of `ES_Zeros/` Root (`338` `.lean` Files)

| Metric (Comment- & String-Masked Code Scan) | File Count | Triage Routing |
|:---|---:|:---|
| Total root `.lean` files in `ES_Zeros/` | **`338`** | Full `Step1`–`Step256b` + `ESRH` snapshot *(for `ES_Zeros/compute/`, see `FiberSpace_Module_Triage_Ledger.md` §1A)* |
| Zero forbidden tokens (`omega=0, decide=0, sorry=0, axiom=0`) | **`56`** | Split between **Tier 1 (Allowlist)** and **Tier 3 (Hard Block)** where interface/circularity traps exist |
| Executable `omega` occurrences | **`282`** | Routed to **Tier 2 (Clean-Room Rewrite)** if mathematically aligned, or **Tier 3** if quarantined |
| Executable `decide` / `native_decide` / `sorry` / `admit` / `axiom` in current root `.lean` | **`0`** | *(Non-root `ES_Zeros/Python/` Lean sketches with unbound identifiers/`decide` remain Hard Blocked per `GUARD-23`)* |

---

## Tier 1 — Allowlist (`0` Forbidden Tokens & Architecturally Compliant)

These `ES_Zeros` root modules already satisfy `Lean 4.36` `module` + `@[expose] public section` and `0` `omega`/`decide`/`sorry`/`axiom` in executable code, and implement verified mechanics mapped into `ExactFlickerTheorem` (re-pointed onto the single `FTDMPrimeSourceGenerator` carrier and `< 900`-line modular splits):

| `ES_Zeros/` Module | Target `ExactFlickerTheorem` Stage & Module(s) | Verified Mechanics Available |
|:---|:---|:---|
| [PrefixWaveRecurrence.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/PrefixWaveRecurrence.lean), [PrefixWaveAndSegmentGenerator.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/PrefixWaveAndSegmentGenerator.lean) | Stage 1 (`ModularTopologies`), Stage 2 (`PrimeWavePulseGeneratorSource`), Stage 4 (`PrefixCoset_Definition`) | $W \to qW$ unique-struck-copy recurrence & coprime unit rail generation (`0` `omega`) |
| [Step22_FirstOwnerFiberDisjointness_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step22_FirstOwnerFiberDisjointness_v1.lean), [Step238_SetTheoreticPVenEratosthenesAndK2ExactSpeciesClosure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step238_SetTheoreticPVenEratosthenesAndK2ExactSpeciesClosure_v1.lean), [Step239_PVenDiophantineOnsetsAndWheelSingleHitClosure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step239_PVenDiophantineOnsetsAndWheelSingleHitClosure_v1.lean) | Stage 1 (`Domains.PvenDomains`), Stage 3 (`PvenDefinitions`), Stage 6 (`LPFownershipRules`) | Disjoint P-ven partition $\mathbb{N}_{\ge 2} = \bigsqcup_{q \in \mathbb{P}} V_q$, $p^2$ square-onset floors & single-hit wheel caps (`0` `omega`) |
| [Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step225_NativeFlickerClockAndPrimeEXPlacement_v1.lean), [Step240_GeneralizedNativeOmegaLighthouseAndPn1Closure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step240_GeneralizedNativeOmegaLighthouseAndPn1Closure_v1.lean) | Stage 2 (`FTDMPrimeSourceGenerator`, `PrimeKnowledgeRules`), Stage 4 (`PrimeFlicker_Definitions`, `PrimeWavePulseFlickerBridge`) | `tdmEndpointPulse`, $(p_n, p_{n+1}^2)$ zero-leakage primality & Wave/Shear/Lighthouse hierarchy (`0` `omega`) |
| [Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step243_ThreePrimeHorizonBertrandAndCoalescedPincerWeld_v1.lean), [Step253c_HorizonCardinalityLocalizedBracketAndCoprimePincer_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253c_HorizonCardinalityLocalizedBracketAndCoprimePincer_v1.lean) | Stage 6 (`Shield_AntiShield.ThreePrimeHorizonPincer`), Stage 8 (`OtherLocalLawsAndLimits`, `CountercaseGoldbachRules`) | Correct $H_3(M) = \min(q_1^2, q_0 q_2)$ $\le 2$-exception horizon, short-wave $\gcd(jA+u, h)$, `MCE-PIN-01`, predecessor blocking at $M_{\min}-1$ (`0` `omega`) |
| [Step245_ExactNumberLinePlacementAndDisjointOwnerFibers_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step245_ExactNumberLinePlacementAndDisjointOwnerFibers_v1.lean), [Step246_SquarorialSublatticeSQAAnnihilationAndOwnerTranspose_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step246_SquarorialSublatticeSQAAnnihilationAndOwnerTranspose_v1.lean), [Step248_ClippedLaneSupplyBoundaryCertificatesAndReverseArm_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step248_ClippedLaneSupplyBoundaryCertificatesAndReverseArm_v1.lean) | Stage 4 (`SquariorialCuborial_Anchor_Lighthouse`), Stage 6 (`UniversalModularRestrictions`), Stage 7 (`MURmaxWindowRules`) | Exact clipped lane supply, Squareorial `SQ-A = ∅` sublattices, owner/partner Fubini & birth-horizon extinction (`0` `omega`) |
| [Step250](file:///home/nothideokuze/NewMagik/ES_Zeros/Step250_CardinalCoordinateLedgerAndCommonTargetPredecessorCap_v1.lean) *(6D address & solved-phase sections only — exclude `.commonPredecessorTarget` `2 ∣ W_s` per `GUARD-34`)* & [Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253a_OddWheelFubiniDLocalCofactorAndResonantDeletion_v1.lean) | Stage 1 (`CoordinateGridTopology`), Stage 6 (`BilateralShieldCoalescence`), Stage 7 (`MURVariableWindowRules`), Stage 8 (`FubiniCellTranspose6dPlacement`) | 6D Squarorial $\alpha(r)$, pre-clipped odd-wheel $2q_{\mathrm{up}}$ Fubini bijection, $2b_{\mathrm{hi}} < M \implies 0$ resonant $d \mid 2M$ hits, decoupled `(L_up d, L_low)`, guarded $\max(M, 2M - q_E^2) < g$ shield (`0` `omega`) |
| [Step252b_FourPullbackMultiPrimePartnerAndFullSpeciesExtinction_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step252b_FourPullbackMultiPrimePartnerAndFullSpeciesExtinction_v1.lean), [Step253b_SplitRailTruncatedSieveAndPivotBandPortfolio_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step253b_SplitRailTruncatedSieveAndPivotBandPortfolio_v1.lean) | Stage 6 (`UniversalExactSpeciesDensities`), Stage 8 (`limits.PrimeToPrimeComplementRelationships`) | All-scale $\Omega = 2$ post-cube-root collapse, split-rail product law & `KF-01` `(-1)^(E.card - 1)` pivot-band identity (`0` `omega`) |
| [Step255a_KummerValuationErdosTwoThirdsAndPrimeFreeDyadicFloor_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step255a_KummerValuationErdosTwoThirdsAndPrimeFreeDyadicFloor_v1.lean), [Step255b_StepEnergyCauchySchwarzMod420AndSquareorialRepair_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step255b_StepEnergyCauchySchwarzMod420AndSquareorialRepair_v1.lean) | Stage 6 (`UniversalModularRestrictions`), Stage 8 (`PureNDyadicPrimeSupply`, `SecantParabola`, `OtherLocalLawsAndLimits`) | Pure-$\mathbb{N}$ Kummer + Erdős `(2n/3, n]` `erdosDyadicPrimeFloor` (`[propext]` only), list Cauchy–Schwarz step energy, mod-420 48-class cube filter, stage-$s$ Squareorial compression (`0` `omega`) |
| [Step256a_VerifiedSqrtPrimeEvaluatorAndPrefix5550Closure_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step256a_VerifiedSqrtPrimeEvaluatorAndPrefix5550Closure_v1.lean), [Step256b_Prefix34641ClosureAndPureAsymptoticContract_v1.lean](file:///home/nothideokuze/NewMagik/ES_Zeros/Step256b_Prefix34641ClosureAndPureAsymptoticContract_v1.lean) | Stage 1 (`Domains.NaturalNumbers`), Stage 8 (`ValidGoldbachEvenRules`) | Branch-free `minExec`, `isqrtExec = Nat.sqrt`, `isPrime6kExec_eq_true_iff_prime`, $2r < M$ sub-half witness soundness (`0` `Nat.gcd`) & `0`-axiom binary-tree `rfl` prefix evaluators (`0` `omega`) |

---

## Tier 2 — Clean-Room Rewrite (Valid Mechanics Using `omega` in Earlier `ES_Zeros` Steps)

These `ES_Zeros` modules (`among the 282 omega-using root files`) contain core mathematical structures needed by Stages 1–8, **but use `omega` (or legacy multi-carrier prime predicates) and must be rewritten cleanly in pure branch-free $\mathbb{N}$**:
- **Stage 1 (`Topologies`):** `SquareOnsetWaveSumBridge_v1.lean` (`PureBaseN`), `Step83_RaysShearsAndSquareRTReciprocityMasterWeld_v1.lean` (`GeometricTopologies` & `ReciprocityRules`), `SpeciesPhase420AndClassElimination_v1.lean` (`ModularSignatures`), `Step30`/`Step233`/`Step234` *(quarantined strictly inside `Domains.RealNumbers` & `ComplexExtensionTopology`)*.
- **Stage 2 (`PrimePulseGenerator`):** `ArithmeticPulsePrimeSquareGenerator.lean` (`PrimePulseGeneratorSource` — rewrite without `omega`) and `Step76_NativeFirstOwnershipAndDerivedPrimeGenerators_v1.lean` (`FactorialPrimorialGeneratorSource`).
- **Stage 3 (`ExactSpecies`):** `CanonicalRS2C3.lean`, `Step74`, `Step75`, `Step87`, `Step185` — rewrite in `natMin` form with `IdeasConvoContinued.pdf` `(k, j_0, \ell, s; B)` (`j_0 = j - s`).
- **Stage 4 & Stage 5 (`FlickerWaveform` & `FTDM_Orthogonal_WaveModulator`):** `Step34`, `Step141` (`wOrth`, `chiLPF`), `Step178` (`PrefixCoset`), `Step182`, `Step183` (`FibonacciGearTransitions`), `Step186` (`PrimeEX_oscilloscope`), `Step228`, `Step229` (`ExactFlickerOrthogonalBurau`), `Step231` (top-down GPF quotient-shear zero-slack partition), `Step232`.
- **Stage 8 (`Goldbach`):** `Step188_DualCayleyTrianglesPtolemyChannel5DecoderAndBooleanRadiusMasks_v1.lean` (`CayleyTrianglesPyelotomy`), `Step236_PeanoMinimalCountercaseAndBufferedReserve_v1.lean` (`CountercaseGoldbachRules`), `FiveUPTernaryCrossover.lean` (`TernaryCrossover`).

---

## Tier 3 — Hard Block (Permanently Quarantined Out of `ExactFlickerTheorem`)

| Blocked `ES_Zeros` Module / Artifact | Controlling Guardrail | Permanent Exclusion Reason |
|:---|:---|:---|
| `Step18_D4D5_CubicFrontierDualCertificate_v1.lean` (`kb_carrier` $2M = p + qt$), `Step194` (`ChenOnePlusTwoThreshold`), `Step257c` ($s = 2$ sifting) | **`OSP-05/06`**, **`GUARD-17`** | Role-B Chen $1+2$ substitutions; barred by `OvercomingSelbergParity` and `SemiprimeWitnessLock`. |
| `LucasPullbackSquareorialBridge_v1.lean` §4 (`survivorProductAux`) | Stage 2 Carrier Lock | Degraded generator testing composite divisors $2 \le r \le p_n$ with `omega`; keep only non-generator Lucas/Squareorial lemmas if needed in Stage 6/4. |
| `Step235_FiberSpaceNativeMarginTransport_v1.lean` | Crosswalk Quarantine | Superseded legacy margin-transport detour (`2,031` L). |
| `Step244_SaturationCollapseW210SublatticeAndPeanoPredecessorWeld_v1.lean` | [244build.log](file:///home/nothideokuze/NewMagik/ES_Zeros/244build.log) Audit | Logged `6` `sorryAx` failures during `Step244` build; superseded by `Step246`–`Step253a`. |
| `Step252a` (`2 ∣ W_s`, coupled `L_aux(3) = ∅` & per-cell sum stall) & `Step252c` ($M = 18{,}754$ `297 > 274` step bug) | **`GUARD-11`**, **`GUARD-19`**, **`GUARD-25`**, **`GUARD-26`** | Superseded in-place by `Step253a` and `Step253c`. |
| `Step254b`, `Step254c` (`Step254CrossoverContract`), `Step255c` *(1D CRT-only sieve route)*, `P10_UnconditionalGoldbachCapstone.lean` | **`GUARD-37`**, **`GUARD-38`**, **`GUARD-44`** | Circular `slack = 0` full-screen countercase cap (`RV-01`), conditional wrapper (`RV-02`), and barred standalone 1D CRT sieving (`GUARD-44`). |
| `Step21_PrimorialLock*`, `Step28_TrackA_Q01_PrimorialLockPositiveMargin_v1.lean` *(above $M = 288$)* | **`GUARD-03`** | Empty for all $M \ge 289$ ($M - P_n\# < 0$). |
| Non-root files in `ES_Zeros/Python/` (`Step165_..._v1.py`, `FiveUP_Infra_DyadicShift_And_EscapeCrystal.lean`) & `>92`-bit `[BLS-CERTIFIED]` hunter tags | **`GUARD-20`**, **`GUARD-23`** | Disguised/ill-typed sketches (`m_dummy`, `decide`) and `>92`-bit PRP mislabels. |
