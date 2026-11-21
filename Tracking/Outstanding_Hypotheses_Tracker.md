# `ExactFlickerTheorem` — Master Outstanding Hypotheses & Open-Frontier Tracker (`v1.9.0`)

- **Date:** `2026-11-21`
- **Kernel Snapshot:** `142` active `.lean` files (**`123` canonical `MODULES_123`** across Stages 1–10 `#001`–`#123` + **`19` opt-in `Goldbach/Research/`** modules), **`0` `.leanholder` stubs**
- **Kernel Integrity Verified:** **`0` `sorry`**, **`0` `admit`**, **`0` custom `axiom`** across all `142 / 142` `.lean` files (`axioms ⊆ {propext, Classical.choice, Quot.sound}`). Under `LAW-5`, `GUARD-38`, and `GUARD-42`, **every unclosed mathematical obligation lives explicitly as a typed `Prop` contract, certificate structure, or theorem hypothesis**.
- **Companion Ledgers:** [Theory_Tracker_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Theory_Tracker_v1.md), [Crosswalk_Ledger_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.md), [Stage10_Build_And_Axioms.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/Stage10_Build_And_Axioms.md), [Outstanding_Hypotheses_Tracker.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Outstanding_Hypotheses_Tracker.json)

---

## 1. Executive Summary & Status Taxonomy

| Status Tag | Meaning | Count |
|:---|:---|---:|
| **`OPEN_CONJECTURE`** | Genuine open mathematical conjecture or logically equivalent/sufficient global asymptotic frontier (`Goldbach`, `Twin Primes`, `RH`, `Landau–Siegel zeros`) | `16` *(incl. `HYP-RH-02`, which also has a `Q_weil` formalization gap)* |
| **`OPEN_FORMALIZATION_GAP`** | Mathematically proved classical theorem (or direct analytic bridge) currently passed as an explicit hypothesis in Lean, awaiting formalization | `6` |
| **`OPEN_BRIDGE`** | Per-scale / finite-horizon quantitative transfer bridge (`K09-008` density model to physical twin count) | `1` |
| **`PER_TARGET_GATE`** | Local single-target ($M$ or window $[lo, hi]$) certificate / sufficient-margin theorem; unconditional per target once instantiated, unclosed uniformly as $M \to \infty$ | `9` families |
| **`NOGO_PROVEN`** | Formally proved impossibility / obstruction theorem ruling out weak or naive closure routes (`GUARD-43`, fixed lag, fixed source cap, etc.) | `6` |
| **`DISCHARGED_UNCONDITIONALLY`** | Previously open/conditional targets **already closed unconditionally** in the live kernel (listed to prevent duplicate work) | `4` major milestones |

### High-Level Dependency & Equivalence Map

```mermaid
flowchart TD
    subgraph GB["Goldbach Open Frontier (Stages 6–8 + Research)"]
        GB1["HYP-GB-01: FubiniFlickerMarginAbove"]
        GB2["HYP-GB-02: ZeroSlackQuotientShearPeanoMarginAbove"]
        GB3["HYP-GB-03: FiveTermMURMarginAbove"]
        GB4["HYP-GB-04: FTDMFlickerSelectorMarginAbove"]
        GB5["HYP-GB-05: MidpointWaveActivationAbove"]
        GB6["HYP-GB-06..09: Research Cubic / OffsetTiming / TrackFloor / Bitmap"]
        BG["Binary Goldbach (E >= 4 even)"]
        TG["Ternary Goldbach (N >= 7 odd)"]
        GB5 -->|"#113 L326"| GB4
        GB5 <-->|"WaveActivation L80 (iff)"| BG
        GB1 --> BG
        GB2 --> BG
        GB3 --> BG
        GB4 --> BG
        GB6 --> BG
        BG -->|"#114 L22"| TG
    end

    subgraph TP["Twin Primes Open Frontier (Stage 9 + Research)"]
        TP1["HYP-TP-01: AllHUniqueLossBound (#118 R8 Fix2)"]
        TP2["HYP-TP-02: BisectedCollimationLedgerFamily (#118)"]
        TP3["HYP-TP-03: K09-008 Finite Density Bridge (#115)"]
        TP4["HYP-TP-04: Eventual Mod-12 Twin-Bridge (Research)"]
        TWIN["Infinitely Many Twin Primes"]
        TP1 --> TWIN
        TP2 --> TWIN
        TP4 --> TWIN
    end

    subgraph RH["RH / GRH / Siegel Frontier (Stage 10 Quarantined ComplexBridge)"]
        RH1a["HYP-RH-01a: Polya-Jensen Equivalence (Formalization Gap)"]
        RH1b["HYP-RH-01b: AllJensenHyperbolicContract (Open)"]
        RH2["HYP-RH-02: WeilExplicitPositivityContract"]
        RH3a["HYP-RH-03a: CharAbsorber = completedLFunction (Gap)"]
        RH3b["HYP-RH-03b: NoSiegelZeroPositivity for chi != 1 (Open)"]
        RH4a["HYP-RH-04a: Inert-Prime Pileup Bound (Gap)"]
        RH4b["HYP-RH-04b: EffectiveSplitPrimeDensityContract (Open)"]
        RHT["RiemannHypothesisTarget"]
        NOSG["No Real Siegel Zeros for L(s, chi)"]
        RH1a --> RHT
        RH1b --> RHT
        RH2 -.->|"Weil 1952 (Gap)"| RHT
        RH3a --> NOSG
        RH3b --> NOSG
        RH4a --> NOSG
        RH4b --> NOSG
    end
```

---

## 2. Family A — Goldbach Global Asymptotic Hypotheses (`HYP-GB-01` – `HYP-GB-10`)

> [!NOTE]
> **Unconditional Verified Floors Currently Live:**
> - **Canonical Spine (`#111`, pure `rfl`, `0` `decide`):** All even $4 \le E \le 60{,}060$ ($M \le 30{,}030$) via [constructive_small_prefix_goldbach_closure](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/OtherLocalLawsAndLimits.lean#L381); Ternary Goldbach for all odd $7 \le N_{\mathrm{odd}} \le 60{,}063$.
> - **Opt-In Research (`SquareTailCoverage.lean`, `decide +kernel`):** All even $4 \le E \le 4{,}194{,}304 = 2^{22}$ ($M \le 2{,}097{,}152$, summand $\le 751$, sharp at $E = 3{,}807{,}404$) via [goldbach_through_4194304](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/SquareTailCoverage.lean#L233).

### A1. Canonical Backbone Capstones (`#113`–`#114`)

| ID | Lean Identifier & Location | Status | Exact Mathematical Hypothesis | Capstone Consumer & Logical Strength |
|:---|:---|:---:|:---|:---|
| **`HYP-GB-01`** | `FubiniFlickerMarginAbove M_prefix` ([ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L40-L49)) | `OPEN_CONJECTURE` | $\forall M > M_{\mathrm{prefix}}$ residual, $\exists S_{\mathrm{sel}} \subseteq \mathrm{subHalfLowerPrimeRadii}(M)$ and an `#097` `ParityBypassCertificate` with $A_{\mathrm{supply}} = |S_{\mathrm{sel}}|$, $C_{\mathrm{credit}} = 0$, $O_{\mathrm{actual}} = |\{r \in S_{\mathrm{sel}} : \mathrm{Composite}(M+r)\}|$, and $C_{\mathrm{asym}} < A_{\mathrm{supply}}$. | [binary_goldbach_from_prefix_and_fubini_flicker](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L131) (+ prefix $\implies$ Binary Goldbach) |
| **`HYP-GB-02`** | `ZeroSlackQuotientShearPeanoMarginAbove M_prefix s` ([ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L52-L60)) | `OPEN_CONJECTURE` | Fixed $s \ge 1$ ($W_s = P_s\#$, $q_{\mathrm{next}}$): $\forall M > M_{\mathrm{prefix}}$ residual, on $R_s = \{r \in \mathrm{subHalf} : \mathrm{inStageCoset}\;s\;(M+r)\}$, $\sum_{m \in M_{\mathrm{cof}}} |\mathrm{quotientShearUpperFiber}(M, R_s, m)| < |R_s|$. | [binary_goldbach_from_prefix_and_quotient_shear_bisection](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L145) (+ prefix $\implies$ Binary Goldbach) |
| **`HYP-GB-03`** | `FiveTermMURMarginAbove M_prefix` ([ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L63-L72)) | `OPEN_CONJECTURE` | $\forall M > M_{\mathrm{prefix}}$ residual and valid `FiveTermMURLedger M`, $I_{\mathrm{div}} < A_{\ge 7} + P_{\mathrm{self}} + R_{\mathrm{intra}} + R_{\mathrm{bilateral}}$ (strictly positive $G_{\ge 7} \ge 1$ uniformly across all 6 mod-12 even lanes). | [binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L226) (+ prefix $14 \le M \le M_{\mathrm{prefix}} \implies$ Binary Goldbach) |
| **`HYP-GB-04`** | `FTDMFlickerSelectorMarginAbove A M_prefix` ([ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L75-L80)) | `OPEN_CONJECTURE` | $\forall M > M_{\mathrm{prefix}}$ residual, $\sum_{\mathrm{sp} \in S_{13} \setminus \{P_A\}} |\mathrm{primeConditionedReflectedBucket}(\mathrm{sp}, M)| < |\{p \in [3, M] : \mathrm{Prime}\;p\}|$. | [binary_goldbach_from_ftdm_flicker_selector_deconstruction](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L282); **implied by `HYP-GB-05`** ([L326](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L326)) |
| **`HYP-GB-05`** | `MidpointWaveActivationAbove M_prefix` ([ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L83-L86)) | `OPEN_CONJECTURE` | $\forall M > M_{\mathrm{prefix}}$ residual, `Nonempty (MidpointWaveActivationWitness M)` (existence of generating prime $q_{\mathrm{next}}$ activating $M \in \mathrm{midpointGenerationWave}$). | Single-premise capstones at `M_prefix = 30030` ([Binary L376](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean#L376), [Ternary L54](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/TernaryCrossover.lean#L54)) and `2097152` ([SquareTailCoverage L240](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/SquareTailCoverage.lean#L240)). **Exact `↔` equivalence to Binary Goldbach** proved at [WaveActivation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/WaveActivation.lean#L80). |
| **`HYP-GB-10`** | Direct Ternary Goldbach (`hBinary` in [ternary_goldbach_of_binary_goldbach](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/TernaryCrossover.lean#L22-L25)) | `OPEN_FORMALIZATION_GAP` | All odd $N_{\mathrm{odd}} \ge 7$ satisfy `IsThreeUnifiedPrimeSum N_odd`. Currently derived *only* conditionally from Binary Goldbach (`HYP-GB-01..05`). | Mathematically proved unconditionally (Helfgott 2013); formalizing a direct odd-only proof would discharge Ternary Goldbach independently of Binary Goldbach. |

### A2. Opt-In `Goldbach/Research/` Global Open Hypotheses (`4` Active Formulations)

| ID | Lean Identifier & Location | Status | Exact Mathematical Hypothesis | Capstone Consumer & Notes |
|:---|:---|:---:|:---|:---|
| **`HYP-GB-06`** | `CubicSpeciesMarginAbove 30030` ([CubicSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/CubicSpecies.lean#L158-L163)) | `OPEN_CONJECTURE` | $\forall M > 30{,}030$ residual, $\exists z \ge 2$ ($2M < (z+1)^3$) and $\mathrm{credit} \le |C_L \cap C_U|$ with $|C_L| + |C_U| < |R_{\mathrm{rough}}| + \mathrm{credit}$ (sub-cubic `.SQ_A ∪ .P_B` bilateral overlap credit). | [binary_goldbach_of_cubicSpecies_margin_above_30030](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/CubicSpecies.lean#L165) (backbone-clean: `0` `omega`/`decide`/`ℝ`/`ℂ`) |
| **`HYP-GB-07`** | `OffsetTimingMarginAbove 30030` ([OffsetTimingReciprocalWave.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/OffsetTimingReciprocalWave.lean#L410-L416)) | `OPEN_CONJECTURE` | $\forall M > 30{,}030$ residual, $\exists z$ ($2M < (z+1)^3$) and $z$-rough $P_{\mathrm{clear}}$ with $\sum_{d \in \mathrm{hardMiddlePrimes}(2M, z)} |\mathrm{offsetTimedLowerFiber}(2M, P_{\mathrm{clear}}, d)| < |P_{\mathrm{clear}}|$. | [binary_goldbach_of_offsetTiming_margin_above_30030](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/OffsetTimingReciprocalWave.lean#L419); **exact `↔` equivalence to Binary Goldbach** proved at [L430](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/OffsetTimingReciprocalWave.lean#L430) (backbone-clean) |
| **`HYP-GB-08`** | Residual `PositiveTrackFloor` Family ([MURTargetSums.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MURTargetSums.lean#L255-L287)) | `OPEN_CONJECTURE` | $\forall M > 30{,}030$ residual, $\exists L, W, K, N, b, H$ with `PositiveTrackFloor (2*M) L W K N b H` (positive sharp `profileFloor` from separate lower/upper endpoint moments on a cube-screened progression). | [binary_goldbach_of_residual_track_floors](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MURTargetSums.lean#L282) |
| **`HYP-GB-09`** | Composite Forward-Bitmap Step Hits Above $2^{22}$ ([ForwardBitmapStepping.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/ForwardBitmapStepping.lean#L337-L341)) | `OPEN_CONJECTURE` | For every consecutive odd prime pair $(P, Q)$ and step $s$ with $4{,}194{,}304 < P + 3 + 2s \le Q + 1$ where `oddSlot s` is composite (prime offsets already closed unconditionally at `j = 0`), `(shiftedOverlapHits P s).Nonempty`. | [binary_goldbach_of_composite_step_hits](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/ForwardBitmapStepping.lean#L337) |

---

## 3. Family B — Per-Target Local Certificates & Prime-Gap Surplus Gates (`HYP-LOC-01` – `HYP-LOC-09`)

Every item below is **already proved unconditionally as a local implication** (certificate/margin at $M$ or $[lo, hi]$ $\implies$ `GoldbachPrimePair` or next-prime gap bound), leaving **uniform construction across all $M$ or $P$** as the open obligation:

| ID | Certificate / Gate | Location | Layer | Required Local Witness to Discharge |
|:---|:---|:---|:---:|:---|
| **`HYP-LOC-01`** | `AntiShieldRefutationCertificate M` (`6` routes) | [AntiShieldCountercaseCover.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/AntiShieldCountercaseCover.lean#L91) → [L384](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/AntiShieldCountercaseCover.lean#L384) | Stage 6 `#076` | Any 1 of 6 strict inequalities (`directPhysicalCoverage`, `firstMomentHDC`, `bilateralOverlap`, `tailOwnerSlotCapacity`, `upperPrimeSourceBudget`, or parity refutation) |
| **`HYP-LOC-02`** | `TenRouteShieldCertificate M` (`11` routes `0`–`10`) | [ThreePrimeHorizonPincer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/ThreePrimeHorizonPincer.lean#L33) → [L221](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/ThreePrimeHorizonPincer.lean#L221) | Stage 6 `#077` | Any 1 of `route0`–`route10` (three-prime horizon $H_3(M)$, shielded tail, stride ceiling, physical coalescence $\ge 3$, or cofactor-window excess credit) |
| **`HYP-LOC-03`** | `WindowSelectionCertificate M` & Certificate-Sum Gate | [MURsummation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURsummation.lean#L23) → [L102](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURsummation.lean#L102) | Stage 7 `#096` | Window $S \subseteq \mathrm{midpointOddRadiusFinset}\;M$ with $U_{\mathrm{inc}} < |S| + L_{\mathrm{ov}}$, or family $F_{\mathrm{win}}$ with $1 \le \sum_{S \in F_{\mathrm{win}}} B(S)$ |
| **`HYP-LOC-04`** | `OMCPairwiseLedger` Strict Margin | [OMCPairwiseOperations.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCPairwiseOperations.lean#L175) | Stage 7 `#090` | `L.T_lo + L.T_hi < R_adm.card + L.N_CC` (also `MURSummationLedger` at `#096` [L94](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURsummation.lean#L94)) |
| **`HYP-LOC-05`** | `ParityBypassCertificate` & Bilateral FTDM Margin | [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean#L39) → [L297](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean#L297), [L362](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean#L362); [SemiprimeWitnessLock.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitnessLock.lean#L15) | Stage 7 `#097` / Stage 8 `#108` | Asymmetry cap `C_asym < A_supply + C_credit` (`M1`–`M4`) or bilateral `.P_A × ¬.P_A` bound `< |.P_A|` |
| **`HYP-LOC-06`** | Pre-Clipped Fubini & Semiprime+Higher-$\Omega$ Margins | [FubiniCellTranspose6dPlacement.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/FubiniCellTranspose6dPlacement.lean#L204); [SemiprimeWitness.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitness.lean#L151) | Stage 8 `#112` / `#107` | Transposed owner fiber sum $< |S_{\mathrm{sel}}|$, or `|Ω=2| + |Ω≥3| + 1 ≤ |R_low|` |
| **`HYP-LOC-07`** | Local Prime-Gap Surplus Gates (`T_Q < |R_Q|` & Sub-Cubic `.SQ_A + .P_B < |S|`) | [MaxPrimeGapGenerator.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxPrimeGapGenerator.lean#L50); [LocalPrimeGap.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/LocalPrimeGap.lean#L45); [GuardedShield.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/GuardedShield.lean#L44); [ForwardBitmapStepping.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/ForwardBitmapStepping.lean#L308) | Stage 6 `#080` + Research | Proving `rawFutureStrikeBudgetTQ z (P+1) (P+2H) < |smallRootSurvivorSetRQ ...|` or sub-cubic `.SQ_A + .P_B < |carrier|` uniformly for small $H(P)$ (Legendre / Cramér / guarded-shield prime gap frontier!) |
| **`HYP-LOC-08`** | Research Cofactor-Budget, Energy & Track-Moment Gates | [PrimorialContinuation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PrimorialContinuation.lean#L222), [L309](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PrimorialContinuation.lean#L309); [FirstIncidenceCapacity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/FirstIncidenceCapacity.lean#L274); [PairedFTDMWave.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedFTDMWave.lean#L411); [MURTargetSums.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MURTargetSums.lean#L79), [L156](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MURTargetSums.lean#L156) | `Goldbach/Research/` | Clipped cofactor budget `< |T|`, quadratic FTDM channel energy `< slope*(|R|+credit) + offset`, or `0 < trackMomentFloor A B` |
| **`HYP-LOC-09`** | `PrefixWaveHorizonSpec` Extension Above $M_{\max} = 30{,}030$ | [OtherLocalLawsAndLimits.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/OtherLocalLawsAndLimits.lean#L29) | Stage 8 `#111` | Concrete `PrefixWaveHorizonSpec` pairing `M_max` with exact generating-prime ceiling `Q_max ≥ M_max` (not yet instantiated in canonical spine for $M_{\max} = 2{,}097{,}152$ without `decide +kernel`) |

---

## 4. Family C — Twin Primes Open-Frontier Hypotheses (`HYP-TP-01` – `HYP-TP-04`)

| ID | Lean Identifier & Location | Status | Exact Mathematical Hypothesis | Capstone Consumer & Notes |
|:---|:---|:---:|:---|:---|
| **`HYP-TP-01`** | `AllHUniqueLossBound` (`hBeyond`, `hUpper`, `hStrict` in [allH_twin_of_independent_unique_loss_bound](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean#L361-L368)) | `OPEN_CONJECTURE` | Growing sequences `W_fn, lower, upper, bound : ℕ → ℕ` such that $\forall H$, $H < \mathrm{lower}\;H$, `|twinFailed (W_fn H) (lower H) (upper H)| ≤ bound H`, and `bound H < |twinCandidates (W_fn H) (lower H) (upper H)|`. | Proves `∀ H, ∃ p > H, TwinAt p` (`R8 Fix2` generalized beyond fixed $W$ to growing primorial support $W_{\mathrm{fn}}(H)$). |
| **`HYP-TP-02`** | `BisectedCollimationLedgerFamily` (`h_ledger_family` in [unbounded_twin_primes_from_bisected_collimation](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean#L387-L393)) | `OPEN_CONJECTURE` | $\forall K_0 \in \mathbb{N}$, $\exists$ consecutive-prime anchor $A$ ($p_{\mathrm{curr}} \ge 5$), bisection stage $s$, and `BilateralTwinBisectionLedger A K0 s` satisfying `rawActiveStrikes < supply_As + wastedOnWheel_s + J_both + higherOmegaOverlap` (or a `FiveWindowMatchedFilterWitness`, [L55](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean#L55)). | Proves `∀ K0, ∃ k ≥ K0, IsTwinPrimeSlot k` (infinitely many `6k ± 1` twin primes). |
| **`HYP-TP-03`** | `K09-008` Finite Twin Positivity Bridge (`h_bridge` in [k09_008_finite_twin_positivity_bridge_rat](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinWaveFunctions.lean#L464-L468)) | `OPEN_BRIDGE` | For cutoff $N_{\max} \ge 2$, `twinFiniteDensityModelQ N_max ≤ #{x ∈ [2, N_max] : TwinAt x}` (lower-bound transfer from pure-`ℚ` density model to physical twin count). | Note `0 < twinFiniteDensityModelQ N_max` is already proved unconditionally; proving the lower-bound transfer uniformly for growing intervals yields twin primes on every scale. |
| **`HYP-TP-04`** | Eventual Mod-12 Twin-Bridge (`hbridge` in [unbounded_twins_of_eventual_twin_bridge](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MURPlacements.lean#L168-L173)) | `OPEN_CONJECTURE` | For $a \in \{2, 8\}$ and some `start`, every $E \ge \mathrm{start}$ with $E \equiv a \pmod{12}$ equals $(p + 2) + q$ for some twin prime $(p, p+2)$ and prime $q$. | Implies infinitely many twin primes; documents why `#105`'s one-way twin-anchor shortcut cannot be assumed unconditionally. |

---

## 5. Family D — Stage 10 RH, GRH & Siegel-Zero Hypotheses (`HYP-RH-01` – `HYP-RH-06`)

> [!IMPORTANT]
> All Stage 10 analytic hypotheses live strictly inside the **4-wall quarantined opt-in library** `RiemannHypothesisComplexBridge` (`#120`–`#123`, never in `defaultTargets`). The discrete Stage 10 core `#119` ([SingleSourceFlickerAndGaussBurau.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean)) has **`0` open hypotheses** (`14 / 14` unconditional pure `ℕ/ℤ` theorems).

| ID | Lean Identifier & Location | Status | Exact Mathematical Obligation | Notes & Dependencies |
|:---|:---|:---:|:---|:---|
| **`HYP-RH-01a`** | `h_polya_jensen : AllJensenHyperbolicContract γ → RiemannHypothesisTarget` ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L291)) | `OPEN_FORMALIZATION_GAP` | Classical **Pólya (1927) / Jensen (1913)** equivalence: hyperbolicity of all Jensen polynomials $J^{d,n}(X)$ for the Taylor coefficients $\gamma(n)$ of $\Xi(t)$ implies `RiemannHypothesisTarget`. | **Classically proved**; awaiting Lean formalization inside `ComplexBridge`. |
| **`HYP-RH-01b`** | `AllJensenHyperbolicContract γ` ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L39-L40)) | `OPEN_CONJECTURE` | $\forall d \ge 1, \forall n \in \mathbb{N}$, `IsHyperbolicRealPoly (jensenPoly γ d n)` (all complex roots real). | Equivalent to the Riemann Hypothesis (Griffin–Ono–Rolen–Zagier 2019 proved each fixed $d$ for sufficiently large $n$). |
| **`HYP-RH-02`** | `WeilExplicitPositivityContract Q_weil` ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L43-L44)) | `OPEN_CONJECTURE` + `OPEN_FORMALIZATION_GAP` | `∀ f : ℕ → ℂ` supported on `#119`'s `isSingleSourceFlicker n = true` ($n = p^k$), `0 ≤ Q_weil f`. | Contract is defined; constructing the concrete explicit-formula quadratic form `Q_weil` and proving Weil's 1952 equivalence to `RiemannHypothesisTarget` is a formalization gap, while positivity itself is equivalent to RH. |
| **`HYP-RH-03a`** | `completedCharAbsorber` $\leftrightarrow$ Mathlib `completedLFunction` Bridge ([ClockToThetaMellinAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean#L62)) | `OPEN_FORMALIZATION_GAP` | Prove the Mellin functional-equation identity linking `completedCharAbsorber q χ ε (s * (1 - s))` to Mathlib's `DirichletCharacter.completedLFunction` for real primitive $\chi \pmod q$ ($q \ge 3$, root number $+1$). | **Already proved for principal $\zeta$** via [completedXiAbsorber_eq_completedRiemannZeta₀](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean#L700) (`#122`). |
| **`HYP-RH-03b`** | `NoSiegelZeroPositivityContract (completedCharAbsorber q χ ε)` ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L26), [L75](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L75)) | `OPEN_CONJECTURE` | $\forall A \in (0, 1/4)$, `0 < (completedCharAbsorber q χ ε A).re` uniformly for real primitive non-principal characters $\chi$. | **Already discharged unconditionally for $\zeta$** ([completedXiAbsorber_noSiegelZero](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L87)); open for general quadratic $\chi$ (excludes Landau–Siegel zeros). |
| **`HYP-RH-04a`** | `h_inert_pileup : L_at_beta = 0 → splitPrimeCountUpTo χ X < minSplit` ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L299)) | `OPEN_FORMALIZATION_GAP` | Explicit **Deuring–Heilbronn / inert-prime pileup** implication: a real exceptional zero $L(\beta, \chi) = 0$ close to $1$ forces `splitPrimeCountUpTo χ X < minSplit`. | Classically known for $\beta$ near $1$; awaiting analytic formalization inside `ComplexBridge`. |
| **`HYP-RH-04b`** | `EffectiveSplitPrimeDensityContract χ X minSplit` ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L47-L48)) | `OPEN_CONJECTURE` | `minSplit ≤ splitPrimeCountUpTo χ X` (effective lower bound on split primes $\chi(p) = +1$ at $X = q^{O(1)}$), wired directly to `#119`'s discrete `splitPrimeCountUpTo`. | Paired with `HYP-RH-04a` in [conditional_no_siegel_zero_of_split_prime_supply](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L297) to rule out $L(\beta, \chi) = 0$. |
| **`HYP-RH-05`** | `SiegelZeroParityInterface q χ` Instantiation ([SpectralPositivityAndSiegelGate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L51-L56)) | `OPEN_FORMALIZATION_GAP` | Construct an instance of the **Heath-Brown (1983)** dichotomy `noExceptionalZero ∨ parityBypassWitness` linking Siegel zeros to twin-prime / Goldbach parity-bypass witnesses. | Note [discrete_parity_bypass_independent_of_siegel_gate](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L308) proves unconditionally that `#097`'s discrete bypass already closes independently. |
| **`HYP-RH-06`** | Full `GRH` Target Predicate & Conditional `GRH → Goldbach / Twin / Gaps` Analytic Consumers | `OPEN_FORMALIZATION_GAP` | `#123` currently defines `RiemannHypothesisTarget` only for `riemannZeta`; a multi-character `GRHTarget` (`DirichletCharacter.LFunction`) and conditional `GRH`-to-prime-gap/Goldbach consumers remain to be added inside `ComplexBridge` if desired. | Clean future expansion inside `RiemannHypothesis/ComplexBridge/`. |

---

## 6. Already-Discharged Milestones (`DISCHARGED_UNCONDITIONALLY`)

These targets were previously conditional/draft hypotheses and are **100% unconditionally proved in the live kernel** (do not duplicate):

1. **Real Critical-Interval Non-Vanishing of $\zeta(\sigma)$ (`#123`):** [completedXiAbsorber_noSiegelZero](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L87) & [completedXiAbsorber_nonzero_on_real_critical_interval](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L269) prove unconditionally `0 < (completedXiAbsorber A).re` on `(0, 1/4)` and `riemannZeta (σ : ℂ) ≠ 0` for all `σ ∈ (1/2, 1)`.
2. **Global Pole-Cleared `completedXiAbsorber` $\leftrightarrow$ `completedRiemannZeta₀` Identity (`#122`):** [completedXiAbsorber_eq_completedRiemannZeta₀](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean#L700) holds unconditionally for **all** `s : ℂ` (including `s = 0, 1`), with [completedXiAbsorber_eq_completedRiemannZeta](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean#L823) as a 3-line corollary.
3. **Pure-`ℕ` Bertrand / Kummer Central-Binomial Prime Supply (`#073` / `#102`):** [kummer_centralBinomial_bertrand_witness](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeProgressionPnPlusOneRules.lean#L372) proved unconditionally with `0` `ℝ`/`ℂ` imports.
4. **Constructive Binary Goldbach Prefixes:** Unconditional for all even $4 \le E \le 60{,}060$ in canonical `#111` ([OtherLocalLawsAndLimits.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/OtherLocalLawsAndLimits.lean#L381), pure `rfl`) and all even $4 \le E \le 4{,}194{,}304$ ($2^{22}$) in opt-in research ([SquareTailCoverage.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/SquareTailCoverage.lean#L233)).

---

## 7. Formally Proved No-Go Obstructions (`NOGO-01` – `NOGO-06`)

Every future attempt to discharge `HYP-GB-*` or `HYP-TP-*` must respect these **already-proved impossibility theorems**:

| ID | Ruled-Out Route | Proved Witness / Location |
|:---|:---|:---|
| **`NOGO-01`** | Symmetric 1D parity-blind sieves (`CANDIDATE-GUARD-43`, `OSP-01`) | [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean#L20-L51): `Symmetric1DSieveTrap` collapses identically to `B - B = 0` (`selberg_binary_shadow_indistinguishable`). |
| **`NOGO-02`** | Fixed additive lag $q_{\mathrm{next}} \le M + L$ for `MidpointWaveActivationAbove` | [WaveActivation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/WaveActivation.lean#L93): `exists_residualMidpoint_without_wave_within_fixed_lag` constructs arbitrarily large residual $M$ forcing $q_{\mathrm{next}} > M + L$. |
| **`NOGO-03`** | Fixed prime summand cap $p \le K$ for Binary Goldbach | [SquareTailCoverage.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/SquareTailCoverage.lean#L225): `source_floor_at_3807404` proves $p \ge 751$ already required below $2^{22}$ (and `pairMask_false_of_primorial_dvd` shows every finite cap misses arbitrarily large targets). |
| **`NOGO-04`** | Uniform fixed-radius midpoint or upper-window prime guarantee on any coset | [CosetContinuation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/CosetContinuation.lean#L107-L173): `both_windows_composite_of_lcm_dvd`, `prime_pair_outside_both_windows`, and `fixed_multiplier_prime_core_windows`. |
| **`NOGO-05`** | Conflating prefix midpoint horizon `M_max` with wave prime ceiling `Q_max` | [OtherLocalLawsAndLimits.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/OtherLocalLawsAndLimits.lean#L351): `regression_midpoint_30026_requires_prime_above_30030` proves $M = 30{,}026 \le 30{,}030$ requires $q \ge 30{,}293 > 30{,}030$. |
| **`NOGO-06`** | Independent channel energy $\sum_q (h_q - |J|/q)^2$ without multi-owner overlap credit | Verified in [Goldbach_Korial_PDF_Review_2026-11-21.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Goldbach_Korial_PDF_Review_2026-11-21.md#L41): `{42, 43}` (1 survivor) and `{32, 33}` (0 survivors) share identical raw hit vector `(1, 1, 0)` and energy `61/225` over `{2, 3, 5}`. |

---

## 8. Prioritized Actionable Engineering Queue (Non-Conjecture Closures)

1. **`ENG-01` (Close Stage 10 Classical Formalization Gaps inside `ComplexBridge`):** Prove `HYP-RH-03a` (`completedCharAbsorber = completedLFunction` for real primitive $\chi$ via Mathlib `DirichletContinuation`), `HYP-RH-01a` (Pólya–Jensen equivalence), and `HYP-RH-04a` (Deuring–Heilbronn inert-prime pileup).
2. **`ENG-02` (Stage 11 `FirstIncidenceGaps/`, `#124`–`#127`):** Clean discrete extension slot (reconciled cleanly *after* Stage 10 `#119`–`#123`, resolving the ID overlap flagged in [Goldbach_Korial_PDF_Review_2026-11-21.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Goldbach_Korial_PDF_Review_2026-11-21.md#L50)) packaging the remaining discrete first-incidence / `k`-root / `korial` / forward-bitmap stepping laws under `LAW-4` / `LAW-5`.
3. **`ENG-03` (Lift Canonical Goldbach Prefix from $M \le 30{,}030$ to $M \le 2{,}097{,}152$):** Refactor `SquareTailCoverage.lean`'s `decide +kernel` and `omega` calls into pure `rfl` / `linarith` before promoting into canonical `#111`/`#113` (keeping `CosetContinuation.lean` quarantined off the discrete spine).
4. **`ENG-04` (Root-File Audit Hygiene):** Move or pin `CurrentInstructions-FromJesse.txt` so `audit_eft_skeleton_and_hygiene.py --strict-mathlib` reports `passed=True` across all `123 / 123` canonical modules.
