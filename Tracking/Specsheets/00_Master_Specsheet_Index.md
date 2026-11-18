# ExactFlickerTheorem — Master Declaration-Level Specsheet Index (`v1.0`)

- **Date:** `2026-11-17`
- **Toolchain Contract:** `leanprover/lean4:v4.36.0` + pinned Mathlib (`v4.36.0`)
- **Total Specified Modules:** **`118`** (`114` Main Backbone Stages 1–8 + `4` Parked Stage 9 `TwinPrimes`)
- **Authoritative Architecture & Crosswalk:**
  - [Theory_Tracker_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Theory_Tracker_v1.md)
  - [Crosswalk_Ledger_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.md) / [Crosswalk_Ledger_v1.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.json)
  - [FiberSpace_Module_Triage_Ledger.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/FiberSpace_Module_Triage_Ledger.md)
  - [ES_Zeros_Allow_And_Quarantine_Ledger.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/ES_Zeros_Allow_And_Quarantine_Ledger.md)
  - [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (Stage 3–4 authoritative mathematical baseline)

---

## 1. Universal Lean 4.36 Module Header & Hygiene Contract

Every `.lean` file promoted from `.leanholder` in `ExactFlickerTheorem/` **must** obey the following mechanical contract:

```lean
module

public import <ExactUpstreamModule_1>
public import <ExactUpstreamModule_2>

set_option autoImplicit false

namespace <CanonicalModuleNamespace>

@[expose] public section

-- Declarations (< 900 target lines, < 1,200 hard cap)
-- ZERO executable occurrences of: omega, sorry, admit, decide, native_decide, axiom

end <CanonicalModuleNamespace>
```

### Mandatory Proof-Engine Rules (`GUARD-01`–`GUARD-44`)
1. **Zero Forbidden Tactics (`GUARD-01`, `GUARD-39`, `GUARD-42`):** `0` executable occurrences of `omega`, `decide`, `native_decide`, `sorry`, `admit`, or custom `axiom`. Every declaration satisfies `#print axioms decl ⊆ {propext, Classical.choice, Quot.sound}`.
2. **Branch-Free `ℕ` Minimum & Sums (`GUARD-31`, `GUARD-33`):** Use `natMin a b := a - (a - b)` instead of `min`/`ite` inside arithmetic formulas, and linear structural recursion (`sumFromTo` / `trapezoidWaveSum`) instead of polynomial `^ 2` expansion where linear bounds suffice.
3. **`ℝ` / `ℂ` Analytic Quarantine (`GUARD-06`, `GUARD-30`):** Only three quarantined leaf/isolated modules (`Topologies.Domains.RealNumbers`, `Topologies.ComplexExtensionTopology`, `Operations.ReciprocityRules.ComplexReciprocalRules`) may import `ℝ` or `ℂ`. All `111` remaining Main Backbone modules and all `4` `TwinPrimes` modules live strictly in `ℕ` / `ℤ` / `ℚ`.
4. **No CRT-Alone / No 1D Sieves (`GUARD-44`):** Every congruence predicate carries its wave quotient $k$ (or $t$), zero-fiber phase $t_{\mathrm{zero}}$, and physical cardinal coordinate $n = A t + r$ via `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` and `Operations.OMC.QuotientWaveShearCRT`.
5. **Prime-Pair vs. Divisor Identifier Discipline (`GUARD-24`):** Identifiers `p₁, p₂` (`p_1, p_2`) are reserved strictly for prime–prime targets; composite P-ven divisors use `d` or `q` with cofactor `u` (`n = d * u`).

---

## 2. Canonical Cross-Stage Type Dictionary (Single Source of Truth)

To prevent duplicate structures or type-coercion friction across folders, the following core types are defined **once** at their producer module and re-exported down the DAG via `public import`:

| Canonical Type / Function | Producer Module | Mathematical Meaning | Primary Downstream Consumers |
|---|---|---|---|
| `natMin`, `isqrtExec`, `sumFromTo`, `NatPosCarrier`, `DiscreteFiberChart` | `Topologies.Domains.NaturalNumbers` (`#001`) | `a - (a - b)`, fuel-bounded integer square root, linear interval sum, positive `ℕ⁺` carrier, discrete clopen chart | All Stages 1–9 |
| `PvenCarrier`, `IsFirstOwner`, `firstOwnerLayer`, `pvenStream` | `Topologies.Domains.PvenDomains` (`#002`) | Relational first-ownership $d = \mathrm{LPF}(n)$ without pre-assumed prime lists; `P_p = {p * k \| k ≥ 1}` | Stage 2 `PrimePulseGenerator`, Stage 3 `PvenDefinitions`, Stage 6 `LPFownershipRules` |
| `ExpVal`, `PrimePowerTower`, `eDepthExec`, `eMaxExec` | `Topologies.Domains.ExactExponentDomains_PrimeEx` (`#003`) | Exact $p$-adic exponent valuation $v_p(n)$ and prime-power tower threshold $p^e \mid n \land p^{e+1} \nmid n$ | Stage 3 `PrimeEX.*`, Stage 4 `PrimeFlicker_Definitions`, Stage 8 `PureNDyadicPrimeSupply` |
| `AffineScaleRel`, `quotientIter`, `baseNDigit` | `Topologies.PureBaseN` (`#005`) | Canonical base-$B$ relation $N = M B^e + C$ (`1 < B`, `C < B`, `¬ B ∣ M`) and recursive quotient tower $Q_k(N)$ | Stage 1 `ArithmeticTopologies`, Stage 4 `LucasLimiters`, Stage 7 `MURWaveSymmetricSumRules`, Stage 8 `SemiprimeWitness` |
| `CoordinateGridChart`, `waveIndex`, `residueSlot`, `alpha6D` | `Topologies.CoordinateGridTopology` (`#010`) | Prefix $[1, A) \sqcup \bigsqcup_{t \ge 1}[tA, (t+1)A)$ chart and 6D residual lift $\alpha(r) = (\lfloor r/q_i \rfloor)_{i=1}^6$ | Stage 2 `FTDMPrimeSourceGenerator`, Stage 4 `WaveSegmentDefinition`, Stage 5 `BurauGapRepresentation`, Stage 7 `O_5iBER_Topology_Extension` |
| `WaveShearQuotientWitness`, `NoBareModuloGuard` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` (`#013`) | Mandatory `(A, t_wave, r_slot, q, k_quot, t_zero)` coordinate bundle enforcing `GUARD-44` | Stage 1 `FiveUP_19UPSpace`, Stage 7 `QuotientWaveShearCRT` |
| `UnifiedPrimeCarrier`, `bPulse`, `firstSurvivorSelector` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` (`#020`) | 4-way `Set.ext`-locked prime source uniting `Nat.Prime`, relational first-owners, arithmetic pulse survivors, and Prefix-Wave survivors | Stage 3 `PvenDefinitions`, Stage 4 `PrimeWavePulseFlickerBridge`, Stage 5 `PrimeWavePulseFrequencyBridge` |
| `linExp`, `sqExp`, `cbExp`, `sqInd`, `sharedInd`, `DehydratedPrimeEx` | `ExactSpecies.PrimeEX.*` (`#021`–`#024`) | `natMin`-based per-prime exponent split $e = a + 2b + 3c$ (`rfl`-rehydratable, zero `ite`) | Stage 3 `RSC_canonicalDefinitions`, Stage 5 `PrimeEX_oscilloscope` |
| `CanonicalRSC`, `IndexedRSC5Tuple` | `ExactSpecies.RSC_canonicalDefinitions` (`#026`) | Unique $n = R \cdot S^2 \cdot C^3 = R \cdot S_0^2 \cdot K_{\mathrm{odd}}$ and 5-tuple `(k, j₀, ℓ, s; B)` with `j₀ = j - s`, $\omega_5 = k + j_0 + \ell$, $\Omega_5 = k + 2B + 3\ell$ | Stage 3 `ExactSpecies_canonicalDefinitions`, `PseudoRSC_canonicalDefinitions`, Stage 5 `ExactRSCBridge`, Stage 6 `GPFownershipRules` |
| `ExactSpecies13`, `SpeciesCardinalStream`, `leftWeightedGapPoly` | `ExactSpecies.ExactSpecies_canonicalDefinitions` (`#027`) | Fine-14 (`UNIT` + 13 species) classifier, physical cardinal coordinate streams, and within-species gap series | Stage 3 `PseudoExactSpeciesDefinitions`, `FourRailPrimeSpecies`, `CatalanWeightingFunctions`, Stage 4 `ExactSpeciesBridge`, Stage 5 `BurauGapRepresentation` |
| `PseudoRankModelA`, `PseudoRankModelB`, `PseudoSpecies9`, `PseudoCardinalStream` | `ExactSpecies.PseudoExactSpeciesDefinitions` (`#029`) | Dual pseudo-rank models ($\rho_A = k + B + 2\ell$, $\rho_B = k + \ell + \mathbf{1}_{B+\ell>0}$), 9-class pseudo taxonomy, symmetric cardinal & gap streams | Stage 4 `ExactSpeciesBridge`, `PseudoFibonacciGearTransitions`, Stage 5 `BurauPseudoGapRepresentation`, Stage 6 `PseudoLPFownershipRules` |
| `PrimeRailMod12`, `EvenRailMod12` | `ExactSpecies.FourRailPrimeSpecies` (`#030`), `SixRail_EvenSpecies` (`#031`) | `P_Lower` ($p < 6 = P_2\#$, `{2,3,5}`) + 4 prime mod-12 rails `{1,5,7,11}` and `E_Lower = {2,4}` + 6 even mod-12 rails `{0,2,4,6,8,10}` | Stage 5 `PrimeLike_Raster`, Stage 8 `EvenToMidpointRelationships`, `GoldbachEvenSpecies` |
| `chi4Int`, `catalanWeightQ`, `catalanSpeciesGeneratingTerm` | `ExactSpecies.Catalan.CatalanWeightingFunctions` (`#032`) | Pure `ℤ`/`ℚ` Dirichlet character $\chi_4(n)$ and Catalan weight $\chi_4(n)/n^2$ (`0` `ℝ`/`ℂ` imports) | Stage 3 `AdditionalCatalan`, Stage 4 `ExactSpeciesBridge`, Stage 8 `FibonacciAndEulerRelationships` |
| `clockPeriod`, `clockPhase`, `shiftedWindowHitCount`, `ExactFlickerIdentity` | `FlickerWaveform.PrimeFlicker_Definitions` (`#040`), `ExactFlicker` (`#043`) | $+T_{p,e}$-shifted `ℕ`-safe affine clock hit count $C_{p,e}(t_0, J, r)$ with $[g_{p,e} \mid r]$ and exact 13-species / 9-pseudo conservation | Stage 4 `Evolution/*`, Stage 5 `BurauGapRepresentation`, Stage 6 `PrimeProgressionPnPlusOneRules`, Stage 8 `ExactFlickerGeneralizedGoldbachBinary` |
| `wOrth`, `chiLPF`, `depthPulse`, `depthBand`, `FTDMCell` | `FTDM_Orthogonal_WaveModulator.*` (`#049`–`#059`) | Orthogonal integer comb $w_{\mathrm{orth}}(q,r,r_0)$, zero-crosstalk LPF indicator, Burau depth bands $p D_{k+1} - D_k$, and 2D TDM-FDM waveform | Stage 5 `FTDMPulseLocalSet`, Stage 6 `CompositeKnowledgeRules`, `LocalModularRestrictions`, `MaxPrimeGapGenerator` |
| `GuardedUpperPrimeShield`, `ThreePrimeHorizonH3` | `LimitsAndBounds.Shield_AntiShield.*` (`#075`–`#077`) | Guarded $q_E^2$ shield (`max M (2M - q_E^2) < g ≤ 2M - 3`) and $H_3(M) = \mathrm{natMin}(q_1^2, q_0 q_2)$ ($\le 2$ exceptions) | Stage 7 `OMCPairwiseOperations`, `MURminWindowRules`, Stage 8 `EvenToPrimeComplementRelationships`, `OtherLocalLawsAndLimits` |
| `QuotientWaveShearState`, `OMCPairwiseConservation` | `Operations.OMC.*` (`#088`, `#090`) | Division-free `Q_shear` / `(t_zero, u_Q)` lift and exact $G_E + I_E = A_E + R_E$ (`N_{PP} - N_{CC} = A_E - O_E`) | Stage 7 `MURminWindowRules`, `OvercomingSelbergParity`, Stage 8 `PrimeToPrimeComplementRelationships` |
| `DecoupledCofactorScreen`, `MURWindowLedger` | `Operations.MUR.*` (`#092`–`#096`) | Decoupled `(L_up d, L_low)` cofactor screens, $2b_{\mathrm{hi}} < M$ resonant deletion (`0` divisors of $2M$), and symmetric MUR sum rules | Stage 7 `OvercomingSelbergParity`, Stage 8 `EvenToMidpointRelationships`, `FubiniCellTranspose6dPlacement` |
| `ParityBypassCertificate`, `AsymmetricMarginWitness` | `Operations.OvercomingSelbergParity` (`#097`) | Explicit `OSP-01`–`OSP-06` Selberg parity obstruction + 4-mechanism discrete parity-bypass capstone | Stage 8 `SemiprimeWitnessLock`, `FubiniCellTranspose6dPlacement`, `ExactFlickerGeneralizedGoldbachBinary`, Stage 9 `TwinSegmentRelayAndBisection` |
| `GoldbachBinaryWitness`, `TernaryPrimeSumWitness` | `Goldbach.ExactFlickerGeneralizedGoldbachBinary` (`#113`), `TernaryCrossover` (`#114`) | Binary Goldbach $E = p_1 + p_2$ ($E \ge 4$ even) and pure-`ℕ` Ternary Goldbach $N_{\mathrm{odd}} = p_0 + p_1 + p_2$ ($N_{\mathrm{odd}} \ge 7$ odd) | Main Backbone Final Capstones |

---

## 3. Per-Folder Declaration-Level Specsheets (`118` Modules)

| Stage | Folder | Modules | Module Index Range | Specsheet File |
|---:|---|---:|---|---|
| **Stage 1** | `Topologies/` (`Domains/` + Root) | `15` (`13` discrete + `2` quarantined `ℝ`/`ℂ`) | `#001` – `#015` | [Stage01_Topologies_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage01_Topologies_Specsheet.md) |
| **Stage 2** | `PrimePulseGenerator/` | `5` | `#016` – `#020` | [Stage02_PrimePulseGenerator_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage02_PrimePulseGenerator_Specsheet.md) |
| **Stage 3** | `ExactSpecies/` (`PrimeEX/`, Root, `Catalan/`) | `13` | `#021` – `#033` | [Stage03_ExactSpecies_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage03_ExactSpecies_Specsheet.md) |
| **Stage 4** | `FlickerWaveform/` (Root + `Evolution/`) | `15` | `#034` – `#048` | [Stage04_FlickerWaveform_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage04_FlickerWaveform_Specsheet.md) |
| **Stage 5** | `FTDM_Orthogonal_WaveModulator/` (Root + `Experimental/`) | `16` | `#049` – `#064` | [Stage05_FTDM_Orthogonal_WaveModulator_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage05_FTDM_Orthogonal_WaveModulator_Specsheet.md) |
| **Stage 6** | `LimitsAndBounds/` (Root, `Shield_AntiShield/`, `PrimeGaps/`) | `17` | `#065` – `#081` | [Stage06_LimitsAndBounds_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage06_LimitsAndBounds_Specsheet.md) |
| **Stage 7** | `Operations/` (`ReciprocityRules/`, `OMC/`, `MUR/`, `OvercomingSelbergParity`) | `16` (`15` discrete + `1` quarantined `ℂ` leaf) | `#082` – `#097` | [Stage07_Operations_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage07_Operations_Specsheet.md) |
| **Stage 8** | `Goldbach/` (`limits/` + Root) | `17` | `#098` – `#114` | [Stage08_Goldbach_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage08_Goldbach_Specsheet.md) |
| **Stage 9 (Parked)** | `TwinPrimes/` | `4` | `#115` – `#118` | [Stage09_TwinPrimes_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage09_TwinPrimes_Specsheet.md) |
