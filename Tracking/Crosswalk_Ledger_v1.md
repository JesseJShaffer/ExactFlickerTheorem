# ExactFlickerTheorem — Master Crosswalk Ledger (`v1.0`)

- **Version:** `v1.0` (Initial Locked 118-Module Skeleton & DAG Crosswalk)
- **Date:** `2026-11-17`
- **Kernel Root:** [ExactFlickerTheorem](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem) (`leanprover/lean4:v4.36.0`)
- **Companion Tracker & Triage Ledgers:** [Theory_Tracker_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Theory_Tracker_v1.md), [FiberSpace_Module_Triage_Ledger.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/FiberSpace_Module_Triage_Ledger.md), [ES_Zeros_Allow_And_Quarantine_Ledger.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/ES_Zeros_Allow_And_Quarantine_Ledger.md), [Crosswalk_Ledger_v1.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.json)
- **Authoritative Specifications:** [InitialIntendedStructureNotes.txt](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/InitialIntendedStructureNotes.txt) (Signal-Flow Spine), [IdeasConvoContinued.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf) (Stage 3–4 Species, Gaps & Guarded WaveSet Counts — supersedes `ExactExtract.MD`), [NewMagik-Initial-Discussions-AndCrosswalk.pdf](file:///home/nothideokuze/NewMagik/NewMagik-Initial-Discussions-AndCrosswalk.pdf)
- **Module Totals:** **`118` `.leanholder` modules** (`114` Main Backbone across Stages 1–8 + `4` Parked `TwinPrimes`), `0` circular imports, `100%` isolation of `RealNumbers` and `ComplexExtensionTopology` off the discrete $\mathbb{N}/\mathbb{Q}$ proof spine.

---

## 0. Global Signal-Flow & Hygiene Contract

1. **Signal-Flow Order:**
   `Topologies (15)` $\to$ `PrimePulseGenerator (5)` $\to$ `ExactSpecies (13)` $\to$ `FlickerWaveform (15)` $\to$ `FTDM_Orthogonal_WaveModulator (16)` $\to$ `LimitsAndBounds (17)` $\to$ `Operations (16)` $\to$ `Goldbach (17)` *(+ parallel parked `TwinPrimes (4)`)*.
2. **Module Header Contract:** Every activated `.lean` module opens with `module`, explicit `public import` lines matching this ledger, `set_option autoImplicit false`, and `@[expose] public section` (staying strictly `< 900–1,200` lines).
3. **Zero Forbidden Tokens:** `0` occurrences of `omega`, `sorry`, `admit`, `decide`, `native_decide`, or custom `axiom` in executable code (`axioms ⊆ {propext, Classical.choice, Quot.sound}`).
4. **Branch-Free Arithmetic & Linear Shells:** Minima and clamping use `natMin a b := a - (a - b)`; square shells and secant steps use linear `sumFromTo` sums with zero quadratic polynomial expansion.
5. **No CRT-Alone (`GUARD-44` / `Rule 16`):** Flat modulo-only congruences and 1D CRT sieves do not exist on the primary spine; every modular relation retains its wave quotient $k$, zero-fiber phase $t_{\mathrm{zero}}$, and exact physical cardinal coordinate $n = At + r$.

---

## Stage 1: `Topologies/` (15 Modules — Carrier Domains, Contextual Topologies & Quotient Guard)

| # | Module (`Topologies.*`) | Direct `public import` Targets | Primary Source / Provenance | Topological Space & Core Exports |
|---:|:---|:---|:---|:---|
| 1 | `Domains.NaturalNumbers` | `Mathlib.Topology.Order`, `Mathlib.Data.Finset.Basic` | `ES_Zeros` `Step212`, `Step256a` | Discrete order topology $(\mathbb{N}, \le)$, $\mathbb{N}_{\ge 2}$, $\mathbb{O}$, `natMin`, `isqrtExec = Nat.sqrt` |
| 2 | `Domains.PvenDomains` | `Topologies.Domains.NaturalNumbers`, `Mathlib.Data.Nat.Prime.Basic` | `ES_Zeros` `Step22`, `Step238` | Golomb first-owner clopen partition $\mathbb{N}_{\ge 2} = \bigsqcup_{q \in \mathbb{P}} V_q$, boundary $\{q\}$ |
| 3 | `Domains.ExactExponentDomains_PrimeEx` | `Topologies.Domains.PvenDomains` | `ES_Zeros` `Step74`, `Step75`, `Step185` | Ultrametric $p$-adic valuation balls $p^e\mathbb{N}$, $(\omega_5, \Omega_5)$ valuation sheets |
| 4 | `Domains.RealNumbers` *(QUARANTINED)* | `Topologies.Domains.NaturalNumbers`, `Mathlib.Topology.Instances.Real` | `ES_Zeros` `Step30`, `Step233` | Quarantined Archimedean metric space $\mathbb{R}$ (never imported by discrete spine) |
| 5 | `PureBaseN` | `Topologies.Domains.NaturalNumbers` | `SquareOnsetWaveSumBridge_v1` | Degree-1 step-metric space, linear $B^2 - A^2$ trapezoid wave sums `sumFromTo` |
| 6 | `AbsorbersNeutralElementsAndExclusions` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | [Absorbers stub](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/AbsorbersNeutralElementsAndExclusions.leanholder), `Step165` | Punctured space removing $U_0 = \{0, 1\}$, absorber $2$, $0!$, squarefree core $n \mapsto A_{\mathrm{sq}}$ |
| 7 | `ArithmeticTopologies` | `Topologies.PureBaseN`, `Topologies.AbsorbersNeutralElementsAndExclusions` | `FiberSpace` `AffineScaleCore`, `RecursiveQuotientProcession` | Furstenberg progression basis $M \cdot B^e + C$, `AffineScaleRel`, `quotientIter` |
| 8 | `ModularTopologies` | `Topologies.ArithmeticTopologies` | `ES_Zeros` `PrefixWaveRecurrence`, `Step17` | Finite quotient torus $\mathbb{Z}/W\mathbb{Z}$, clopen residue fibers, unit bundle $U_W$ |
| 9 | `GeometricTopologies` | `Topologies.PureBaseN`, `Topologies.Domains.ExactExponentDomains_PrimeEx` | `ES_Zeros` `Step83`, `FiberSpace` `FactorialSquareCoordinateBridge` | Parabolic square shells $[S^2, (S+1)^2)$, cube-root horizon $C_3 = \lfloor B^{1/3}\rfloor$ |
| 10 | `CoordinateGridTopology` | `Topologies.ModularTopologies`, `Topologies.GeometricTopologies` | `ES_Zeros` `Step250` (`AG250-02/03`), `IdeasConvoContinued.pdf` | $(X, u)$ wave-rail chart, initial line split $[1, A)$ vs. $\bigsqcup_{t \ge 1}[tA, (t+1)A)$, 6D Squarorial $\alpha(r)$ |
| 11 | `ModularSignatures` | `Topologies.ModularTopologies`, `Topologies.GeometricTopologies` | `ES_Zeros` `SpeciesPhase420`, `Step255b` | Topological pullback of square/cube strata to $U_{30}, U_{120}, U_{420}$ character chambers |
| 12 | `PrimeModularSignatures` | `Topologies.ModularSignatures`, `Topologies.Domains.PvenDomains` | [PrimeEvenSubfamilies.MD](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEvenSubfamilies.MD) | Admissible $6k \pm 1$ ($6k-1$ disjoint from QR) and mod-12 $\{1, 5, 7, 11\}$ prime-rail subspaces |
| 13 | `FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `Topologies.CoordinateGridTopology`, `Topologies.ArithmeticTopologies` | `ES_Zeros` `Step183`, `Step240`, `GUARD-44` | Covering-space bundle guard $(Q, r) \twoheadrightarrow r$ locking out flat modulo-only congruences |
| 14 | `FiveUP_19UPSpace` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard`, `Topologies.PrimeModularSignatures` | `ES_Zeros` `Step33` | Master stratified 5UP / 19UP geometric–modular–valuation bundle |
| 15 | `ComplexExtensionTopology` *(QUARANTINED)* | `Topologies.Domains.RealNumbers`, `Topologies.ModularTopologies` | `ES_Zeros` `Step233`, `Step234` | Quarantined $\mathbb{C}$ / Hilbert-90 norm-1 torus space |

---

## Stage 2: `PrimePulseGenerator/` (5 Modules — Independent Zero-Preknowledge Roots & Single-Carrier Weld)

| # | Module (`PrimePulseGenerator.*`) | Direct `public import` Targets | Primary Source / Provenance | Carrier Role & Core Exports |
|---:|:---|:---|:---|:---|
| 16 | `PrimePulseGeneratorSource` | `Topologies.Domains.PvenDomains`, `Topologies.PureBaseN` | `prime_arithmetic_generator.py`, `ArithmeticPulsePrimeSquareGenerator` | Prefix-only $B_q(p_n, d)$, $S_n(d)$, one-hot $J_n(d)$, branch-free $p_{n+1}$ |
| 17 | `FactorialPrimorialGeneratorSource` | `Topologies.Domains.PvenDomains`, `Topologies.ModularTopologies` | `FiberSpace` `FactorialFirstOwnerDefs`, `FactorialDerivedGenerators`, `Step76` | Independent zero-preknowledge $n! \to \mathrm{STZ} / E_d \to G_{\mathrm{derived}} \to n\#$ generator |
| 18 | `PrimeKnowledgeRules` | `PrimePulseGenerator.PrimePulseGeneratorSource`, `Topologies.GeometricTopologies` | `ES_Zeros` `Step240` §1, `Bypassing` §I.1 | Zero external leakage on $(p_n, p_{n+1}^2)$ and $< B^2$ primality certification |
| 19 | `PrimeWavePulseGeneratorSource` | `PrimePulseGenerator.PrimeKnowledgeRules`, `Topologies.ModularTopologies` | `WaveGenerator.MD`, `PrefixWaveRecurrence` | Independent $P_n\# \to P_{n+1}\#$ unique-struck-copy $j_q(a)$ & $\mathcal{P}_{qW}(x)$ wave bootstrap |
| 20 | `FTDMPrimeSourceGenerator` | `PrimePulseGenerator.PrimePulseGeneratorSource`, `PrimePulseGenerator.PrimeWavePulseGeneratorSource`, `PrimePulseGenerator.FactorialPrimorialGeneratorSource`, `Topologies.CoordinateGridTopology` | `ES_Zeros` `Step225`, `Step240` | `tdmEndpointPulse` & master `Set.ext` single-carrier weld unifying all prime generators |

---

## Stage 3: `ExactSpecies/` (13 Modules — Species, Pseudo-Species, Symmetric Gaps & Catalan over $\mathbb{Q}$)

> **Specification Lock:** Stage 3 implements the sanity-checked `IdeasConvoContinued.pdf` formulations (`(k, j_0, \ell, s; B)` with `j_0 = j - s` and retained amplitude `B`), and **both** `ExactSpecies_canonicalDefinitions` and `PseudoExactSpeciesDefinitions` retain exact physical cardinal coordinates $W_A(n; q, x)$ and within-species gap series.

| # | Module (`ExactSpecies.*`) | Direct `public import` Targets | Primary Source / Provenance | Core Exports & Invariants |
|---:|:---|:---|:---|:---|
| 21 | `PrimeEX.PrimeExDefinitions` | `Topologies.Domains.ExactExponentDomains_PrimeEx`, `PrimePulseGenerator.PrimePulseGeneratorSource` | `ES_Zeros` `Step185`, `IdeasConvoContinued.pdf` | `natMin`-formulated per-prime `linExp`, `sqExp`, `cbExp`, `sharedInd` |
| 22 | `PrimeEX.ExSquareExCubeAbsorbers` | `ExactSpecies.PrimeEX.PrimeExDefinitions`, `Topologies.AbsorbersNeutralElementsAndExclusions` | `SpecSheet 3.0` §2.1, `Step165` | `absAExp`, `absBExp`, dyadic $2^\alpha$ & Wheel-30 absorber shells |
| 23 | `PrimeEX.DehydratingPrimeEx` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `ES_Zeros` `Step165`, `Step87` | Core stripping $n \mapsto A_{\mathrm{sq}}$ & odd-core projection |
| 24 | `PrimeEX.RehydratingPrimeEx` | `ExactSpecies.PrimeEX.DehydratingPrimeEx` | `ES_Zeros` `Step79`, `Step185` | Definitional (`rfl`) round-trip $A_{\mathrm{sq}} T^2 \leftrightarrow RS^2C^3$, `omega5`/`bigOmega5` conservation |
| 25 | `PvenDefinitions` | `Topologies.Domains.PvenDomains`, `Topologies.CoordinateGridTopology`, `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `ES_Zeros` `Step238` | Single-carrier-locked $V_q = \{q\} \sqcup V_q^{\mathrm{comp}}$, semiprime slice $V_q^{(2)}$ with cardinal indices |
| 26 | `RSC_canonicalDefinitions` | `ExactSpecies.PrimeEX.RehydratingPrimeEx`, `ExactSpecies.PvenDefinitions` | `CanonicalRS2C3`, `IdeasConvoContinued.pdf` pp. 3–10, 16–20 | Unique $n = RS^2C^3 = R \cdot S_0^2 \cdot K_{\mathrm{odd}}$, 5-tuple $(k, j_0, \ell, s; B)$ ($j_0 = j - s$), `CC-07` SQ/C-AA/AB |
| 27 | `ExactSpecies_canonicalDefinitions` | `ExactSpecies.RSC_canonicalDefinitions` | `IdeasConvoContinued.pdf` pp. 3–14, [ExactSpecies stub](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/ExactSpecies_canonicalDefinitions.leanholder) | Disjoint 13 global species + `Pure P-k`, retained cardinal positions $W_A(n; q, x)$, **within-species gap series** $\mathcal{G}_{F,I}, \mathcal{H}_{F,I}^{\mathbb{Z}}, \mathcal{Z}_{F,I}^{\mathrm{odd}}$ & parent offsets $\mathcal{T}_{\mathrm{LPF}/\mathrm{GPF}}$ |
| 28 | `PseudoRSC_canonicalDefinitions` | `ExactSpecies.RSC_canonicalDefinitions`, `Topologies.GeometricTopologies` | `IdeasConvoContinued.pdf` pp. 7–10, `TP-CC.pdf` | Second-timing ranks $\rho_A = k + B + 2\ell$ (Model A) and $\rho_B = k + \ell + [j_0 + \ell > 0]$ (Model B) |
| 29 | `PseudoExactSpeciesDefinitions` | `ExactSpecies.PseudoRSC_canonicalDefinitions`, `ExactSpecies.ExactSpecies_canonicalDefinitions` | `IdeasConvoContinued.pdf` pp. 7–11, [PseudoExactSpecies stub](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.leanholder) | Chain-2 `PseudoSQ` / Chain-3 `PseudoCB` populations, retained cardinal positions & **pseudo-species odd-lattice gap series** ($w^7/(1-w^4)$) |
| 30 | `FourRailPrimeSpecies` | `ExactSpecies.ExactSpecies_canonicalDefinitions`, `Topologies.PrimeModularSignatures` | [FourRailPrimeSpecies stub](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.leanholder), [PrimeEvenSubfamilies.MD](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEvenSubfamilies.MD) | Exhaustive 5 prime subfamilies: `P_Lower` ($p < 6 = P_2\#$, $\{2, 3, 5\}$, with $\{2,3\}$ sole rule-violators) + Klein rails `P_R1,5,7,11` |
| 31 | `SixRail_EvenSpecies` | `ExactSpecies.FourRailPrimeSpecies`, `ExactSpecies.PrimeEX.RehydratingPrimeEx` | [SixRail_EvenSpecies stub](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SixRail_EvenSpecies.leanholder) | 6 mod-12 even families (`E_0..E_10`), locked rail-pair routing & optional odd-core overlay |
| 32 | `Catalan.CatalanWeightingFunctions` | `ExactSpecies.ExactSpecies_canonicalDefinitions`, `Topologies.ModularSignatures` | `IdeasConvoContinued.pdf` pp. 9–12 | Finite rational $\mathbb{Q}$ weights $\chi_4(n)/n^2$, exact $H_{PQT}$ decomposition, sign split $\chi_4(At + r)$ |
| 33 | `Catalan.AdditionalCatalan` | `ExactSpecies.Catalan.CatalanWeightingFunctions`, `ExactSpecies.PseudoExactSpeciesDefinitions`, `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `IdeasConvoContinued.pdf` pp. 9–12 | 6-marker Euler generator $\Psi_{A;t,r}(\mathbf{u}, a)$, $P(n+1)$ step $\Delta_{q'}$, struck-copy Catalan mass $(1 - z_q)M_{\mathrm{Cat}}(W)$ |

---

## Stage 4: `FlickerWaveform/` (15 Modules — Bisection & Lighthouses $\to$ Flicker Placement $\to$ $P_{n+1}$ Evolution)

| # | Module (`FlickerWaveform.*`) | Direct `public import` Targets | Primary Source / Provenance | Core Wave, Flicker & Evolution Exports |
|---:|:---|:---|:---|:---|
| 34 | `PrefixCoset_Definition` | `Topologies.ModularTopologies`, `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `ES_Zeros` `Step178`, `Bypassing` §I.2 | Coprime prefix coset $\mathcal{U}_W$, compatible return period $T_{p,e} = p^e / \gcd(A, p^e)$ |
| 35 | `WaveSegmentDefinition` | `FlickerWaveform.PrefixCoset_Definition`, `Topologies.CoordinateGridTopology` | `WaveGenerator.MD`, `IdeasConvoContinued.pdf` | Bisects $\mathbb{N}$ ahead of Flicker into Prefix $[1, A)$ and Wave Segments $N_X(u) = XA + u$, first segment $[p_n^2, p_{n+1}^2)$ |
| 36 | `FactorialPrimorial_Anchor_Lighthouse` | `FlickerWaveform.PrefixCoset_Definition`, `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `FiberSpace` `Step76`, `IdeasConvoContinued.pdf` | Anchors $m!$ vs. $P_n\#$, zero-residue reset $(n! - k) \bmod d = (-k) \bmod d$ |
| 37 | `SquariorialCuborial_Anchor_Lighthouse` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`, `Topologies.GeometricTopologies` | `ES_Zeros` `Step181`, `Step246`, `Step255b` | $(P_n\#)^2$ Squareorial and $(P_n\#)^3$ Cuborial power-free lane lighthouses |
| 38 | `VariableAnchor` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`, `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `ES_Zeros` `Step250`, `IdeasConvoContinued.pdf` | Anchor rebasing across $W_0, P_k\#, (P_k\#)^2, m!$ while retaining $(c, a, X)$ coordinates |
| 39 | `NumberLine_ObstructionDensity_Bisection` | `FlickerWaveform.WaveSegmentDefinition`, `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse`, `ExactSpecies.ExactSpecies_canonicalDefinitions`, `ExactSpecies.PseudoExactSpeciesDefinitions` | `TP-CC.pdf` §1, `ResearchConvoBisections.pdf` | Stage-$s$ ($P_7\# / P_8\#$) obstruction-density bisection seeing both 13-species and Chain-2 `PseudoSQ` |
| 40 | `PrimeFlicker_Definitions` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection`, `ExactSpecies.PvenDefinitions` | `IdeasConvoContinued.pdf` p. 9, `Step225` | Guarded depth pulse $D_{p,e}(t,r) = [g_{p,e} \mid r][t \equiv \beta_{p,e}(r)]$, exact selector $V_{p,e} = D_{p,e} - D_{p,e+1}$ |
| 41 | `PrimeWavePulseFlickerBridge` | `FlickerWaveform.PrimeFlicker_Definitions`, `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `ES_Zeros` `Step225`, `Bypassing` §I | Links single-carrier $B_q$ / `tdmEndpointPulse` survival to segment Flicker states |
| 42 | `ExactSpeciesBridge` | `FlickerWaveform.PrimeFlicker_Definitions`, `ExactSpecies.ExactSpecies_canonicalDefinitions`, `ExactSpecies.PseudoExactSpeciesDefinitions`, `ExactSpecies.Catalan.AdditionalCatalan` | `IdeasConvoContinued.pdf` pp. 9–11, 20 | $+T_{p,e}$-shifted $\mathbb{N}$-safe window count $C_{p,e}(t_0, J, r)$, pulse registers $(\rho_p, J_{p,0}, \kappa_p, s_p, \alpha_p) \leftrightarrow (k, j_0, \ell, s; B)$ |
| 43 | `ExactFlicker` | `FlickerWaveform.PrimeWavePulseFlickerBridge`, `FlickerWaveform.ExactSpeciesBridge` | `IdeasConvoContinued.pdf` pp. 9–12, `Step225`, `Step232` | Master `F^{\mathrm{Wave}}_\tau(q, x; A, W, U)$ positional Flicker identity & incomplete-frame $\mathcal{H}_{p,e}\mathcal{H}_{p,f}$ cross-term |
| 44 | `Evolution.FibonacciGearTransitions` | `FlickerWaveform.ExactFlicker`, `ExactSpecies.Catalan.AdditionalCatalan` | `IdeasConvoContinued.pdf` p. 12, `Step183` | Domain-guarded Fibonacci gear transitions, $2 \mid F_n \iff 3 \mid n$, Catalan gear teeth |
| 45 | `Evolution.LucasLimiters` | `FlickerWaveform.Evolution.FibonacciGearTransitions`, `Topologies.PureBaseN` | `IdeasConvoContinued.pdf` p. 12, `Step253a` | Dual interleaving $F_n < L_{n-1} < F_{n+1} < L_n$ & unconditional $X_{n+4} - X_n = 2L_{n+2}$ Lucas escape |
| 46 | `Evolution.PseudoFibonacciGearTransitions` | `FlickerWaveform.Evolution.FibonacciGearTransitions`, `ExactSpecies.PseudoExactSpeciesDefinitions` | `IdeasConvoContinued.pdf`, `Step182` | Chain-2 / Chain-3 pseudo-species gear transitions |
| 47 | `Evolution.PseudoLucasLimiters` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions`, `FlickerWaveform.Evolution.LucasLimiters` | `IdeasConvoContinued.pdf` | Pseudo-limiter pockets on secondary timing chain |
| 48 | `Evolution.PnPlusOneFlickerEvolution` | `FlickerWaveform.Evolution.LucasLimiters`, `FlickerWaveform.Evolution.PseudoLucasLimiters`, `FlickerWaveform.VariableAnchor` | [InitialIntendedStructureNotes.txt](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/InitialIntendedStructureNotes.txt#L37), `Step178`, `Step228` | Unbounded $P_n\# \to P_{n+1}\#$ segment-to-segment Flicker promotion & growing coset law |

---

## Stage 5: `FTDM_Orthogonal_WaveModulator/` (16 Modules — Timing Burau $\otimes$ Coset $\to$ TDM $\to$ RSC Wave $\to$ Rasters)

| # | Module (`FTDM_Orthogonal_WaveModulator.*`) | Direct `public import` Targets | Primary Source / Provenance | Signal / Multiplexer / Raster Role |
|---:|:---|:---|:---|:---|
| 49 | `BurauGapRepresentation` | `FlickerWaveform.ExactFlicker`, `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution`, `ExactSpecies.ExactSpecies_canonicalDefinitions`, `Topologies.CoordinateGridTopology` | `ES_Zeros` `Step34`, `Step141` §6, `Step229` | Normal-timing reduced Burau matrix on canonical species gap series, coalescence $\Delta\mathcal{E} = 2\Delta_1\Delta_2$ |
| 50 | `BurauPseudoGapRepresentation` | `FTDM_Orthogonal_WaveModulator.BurauGapRepresentation`, `ExactSpecies.PseudoExactSpeciesDefinitions` | `IdeasConvoContinued.pdf` | Second-timing Burau transitions for `PseudoSQ` / `PseudoCB` gap streams |
| 51 | `CosetTensorBridge` | `FTDM_Orthogonal_WaveModulator.BurauGapRepresentation`, `FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation`, `FlickerWaveform.PrefixCoset_Definition` | `MaxGaps` (`03c`), `Step34` | Super-tensor relation tying both Timing Burau chains to the Prefix Coset $\bigotimes \mathbb{Z}[t,t^{-1}]/(t^{2q_j}-1)$ |
| 52 | `TimeDivisionGapMultiplexor` | `FTDM_Orthogonal_WaveModulator.CosetTensorBridge`, `FlickerWaveform.Evolution.LucasLimiters`, `FlickerWaveform.Evolution.PseudoLucasLimiters` | `ES_Zeros` `Step34`, `Step141` §1, `Step183` | Connects Burau–Coset tensor to TDM slot clocks for exact $(z_{\mathrm{Exp}}, \mathrm{phase})$ coordinate placement |
| 53 | `OrthogonalFrequencyTDMmultiplexor` | `FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor` | `ES_Zeros` `Step141` (`wOrth`, `chiLPF`), `ORT-1/3` | Zero-mean `wOrth` comb & pointwise `chiLPF` zero-crosstalk (`ORT-1`) |
| 54 | `PrimeWavePulseFrequencyBridge` | `FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor`, `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `ES_Zeros` `Step141`, `Step225` | Binds unified prime-pulse channels into orthogonal frequency rails |
| 55 | `ExactRSCBridge` | `FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor`, `ExactSpecies.RSC_canonicalDefinitions` | `ES_Zeros` `Step141`, `Step229` (`BND-2`) | Encodes full $(R, S, C)$ / $(k, j_0, \ell, s; B)$ depth onto the TDM timing chain |
| 56 | `PseudoRSCBridge` | `FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor`, `ExactSpecies.PseudoRSC_canonicalDefinitions` | `ES_Zeros` `Step182`, `IdeasConvoContinued.pdf` | Encodes $(\rho_A, \rho_B)$ pseudo-ranks into secondary timing channels |
| 57 | `ExactFTDMWaveform` | `FTDM_Orthogonal_WaveModulator.ExactRSCBridge`, `FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge` | `ES_Zeros` `Step141`, `Step229` | Full canonical RSC orthogonal frequency waveform |
| 58 | `PseudoFTDMWaveform` | `FTDM_Orthogonal_WaveModulator.PseudoRSCBridge`, `FlickerWaveform.Evolution.PseudoLucasLimiters` | `ES_Zeros` `Step182` | Full pseudo-species secondary orthogonal waveform |
| 59 | `FTDMWaveform` | `FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform`, `FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform` | `ES_Zeros` `Step141`, `Step186` | Unified coupled dual-timing FTDM master wave object |
| 60 | `Experimental.PrimePulseWaveSampler` | `FTDM_Orthogonal_WaveModulator.FTDMWaveform`, `PrimePulseGenerator.PrimePulseGeneratorSource` | [InitialIntendedStructureNotes.txt](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/InitialIntendedStructureNotes.txt#L41) | Connects `PrimePulseGenerator` directly to `FTDMWaveform`, powering up the wave |
| 61 | `Experimental.PrimeEX_oscilloscope` | `FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler`, `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `Step186`, Outline Notes | Oscilloscope decoder reading $S^2$ as Amplitude and $C^3$ as Phase (`ORT-2`) |
| 62 | `Experimental.PrimeLike_Raster` | `FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope`, `ExactSpecies.FourRailPrimeSpecies` | Outline Notes | Primary frequency-band raster for `P`-like depth across mod-12 rails |
| 63 | `Experimental.PseudoPrimeLike_Raster` | `FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope`, `FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform` | Outline Notes | Secondary frequency-band raster for `PseudoPrime` depth |
| 64 | `FTDMPulseLocalSet` | `FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster`, `FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster` | `ES_Zeros` `Step141`, `Step229`, `Step250` | Native carrier outputting locally placed, pre-decoded RSC + Pseudo-RSC integers over `[A, B]` |

---

## Stage 6: `LimitsAndBounds/` (17 Modules — Local Laws & Scoping Filters on `FTDMPulseLocalSet`)

| # | Module (`LimitsAndBounds.*`) | Direct `public import` Targets | Primary Source / Provenance | FTDM Scoping / Filter Role |
|---:|:---|:---|:---|:---|
| 65 | `CompositeKnowledgeRules` | `FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet`, `PrimePulseGenerator.PrimeKnowledgeRules` | `IdeasConvoContinued.pdf` pp. 5, 13 | Birth horizons $N_{\min}(\tau) > X \implies 0$ & multiplicity cap $\Omega(X) \le \lfloor\log_3 X\rfloor$ |
| 66 | `LPFownershipRules` | `LimitsAndBounds.CompositeKnowledgeRules`, `ExactSpecies.PvenDefinitions` | `IdeasConvoContinued.pdf` p. 12, `Step238` | Disjoint P-ven first-owner filter & $n - \mathrm{LPF}(n) \ge p(p-1)$ square-onset floor |
| 67 | `PseudoLPFownershipRules` | `LimitsAndBounds.LPFownershipRules`, `ExactSpecies.PseudoExactSpeciesDefinitions` | `IdeasConvoContinued.pdf` pp. 8, 10 | Model A/B pseudo-channel first-owner rules |
| 68 | `GPFownershipRules` | `LimitsAndBounds.CompositeKnowledgeRules`, `ExactSpecies.RSC_canonicalDefinitions` | `IdeasConvoContinued.pdf` pp. 6–8, 13, `Step231` | Zero-slack $n = m \cdot \mathrm{GPF}(n)$ quotient-zone bijection & $\mathrm{GPF}_{\max}(\tau, X)$ master table |
| 69 | `PseudoGPFownershipRules` | `LimitsAndBounds.GPFownershipRules`, `LimitsAndBounds.PseudoLPFownershipRules` | `IdeasConvoContinued.pdf` pp. 10, 14 | Coprime $R \cdot S_0^2 \cdot K_{\mathrm{odd}}$ & pseudo-GPF ceilings |
| 70 | `UniversalModularRestrictions` | `LimitsAndBounds.CompositeKnowledgeRules`, `Topologies.ModularSignatures` | `IdeasConvoContinued.pdf` pp. 2, 11, `Step255b` | QR slots $\{1, 49\} \bmod 120$, $\lambda(120)=4$, mod-420 48-class cube filter |
| 71 | `LocalModularRestrictions` | `LimitsAndBounds.UniversalModularRestrictions`, `FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet` | `IdeasConvoContinued.pdf` p. 9, `Step250` | Clamped $[g_{p,e} \mid r]$ local window counts $C_{p,e}(t_0, J, r)$ on `FTDMPulseLocalSet` |
| 72 | `UniversalExactSpeciesDensities` | `LimitsAndBounds.GPFownershipRules`, `LimitsAndBounds.PseudoGPFownershipRules` | `IdeasConvoContinued.pdf` p. 14, `Step252b` | Exact closed `SQ/SQ` identity & post-cube-root $q_{\mathrm{next}}^3 > X \implies \Omega \in \{1, 2\}$ collapse |
| 73 | `PrimeProgressionPnPlusOneRules` | `PrimePulseGenerator.PrimeKnowledgeRules`, `FlickerWaveform.ExactFlicker`, `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `IdeasConvoContinued.pdf` pp. 10, 29, `Step242` | Clamps Stage 4C $P_n \to P_{n+1}$ evolution onto bounded $(p_n, p_{n+1}^2)$ square-frontier frames |
| 74 | `PrimorialProgressionPnPlusOneRules` | `LimitsAndBounds.PrimeProgressionPnPlusOneRules`, `LimitsAndBounds.LocalModularRestrictions`, `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `IdeasConvoContinued.pdf` p. 30, `Step240` §2 | Clamps unique-struck-copy $W_n \to P_{n+1}W_n$ & $< W_k q$ single-hit cap onto realizable $W_k \ll M$ |
| 75 | `Shield_AntiShield.BilateralShieldCoalescence` | `LimitsAndBounds.LPFownershipRules`, `LimitsAndBounds.LocalModularRestrictions` | `IdeasConvoContinued.pdf` pp. 12, 15, `Step253a` (`Check 5`) | $q \mid E \implies B_q(M) = \varnothing$ coalescence & guarded $\max(M, 2M - q_E^2) < g \le 2M - 3$ frontier |
| 76 | `Shield_AntiShield.AntiShieldCountercaseCover` | `LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence`, `LimitsAndBounds.GPFownershipRules` | `ES_Zeros` `Step230` | Non-Goldbach countercase filter: Perfect Anti-Shield cover iff all FTDM witness slots vanish |
| 77 | `Shield_AntiShield.ThreePrimeHorizonPincer` | `LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence`, `LimitsAndBounds.PrimeProgressionPnPlusOneRules` | `ES_Zeros` `Step243`, `Step253c` (`GUARD-21/25`) | $H_3(M) = \mathrm{natMin}(q_1^2, q_0 q_2)$ $\le 2$-exception (`q0^2 - M`, `q0*q1 - M`) pincer |
| 78 | `PrimeGaps.MaxNextPrimeGap` | `LimitsAndBounds.GPFownershipRules`, `LimitsAndBounds.UniversalExactSpeciesDensities` | `Bypassing` §I–II | Two-sided $R_{C_3}(J)$ survival & $c < q_{\mathrm{next}}^2 \implies \mathrm{Prime}(c)$ automatic cofactor primality |
| 79 | `PrimeGaps.MaxNextPrimeGapInjectivity` | `LimitsAndBounds.PrimeGaps.MaxNextPrimeGap`, `LimitsAndBounds.LPFownershipRules` | `Bypassing` pp. 67–69 | Triple single-hit injectivity on $R_{H-1}(J)$ ($q_1 < q_2 \implies Z_2 + 2 \le Z_1$) & $B \ge q_{\max}^2$ |
| 80 | `PrimeGaps.MaxPrimeGapGenerator` | `LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity`, `FTDM_Orthogonal_WaveModulator.BurauGapRepresentation` | `MaxGaps` §1–2 | $\kappa(g)$ pullback vs. Cramér identity & Burau de-collimation |
| 81 | `PrimeGaps.FibonacciGapGrowthRate` | `LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator`, `FlickerWaveform.Evolution.LucasLimiters` | `IdeasConvoContinued.pdf` p. 12, `MaxGaps` | $F_n < L_{n-1} < F_{n+1} < L_n$ pockets & unconditional Lucas escape |

---

## Stage 7: `Operations/` (16 Modules — Reciprocity, OMC Shears, MUR Reduction & `OvercomingSelbergParity`)

| # | Module (`Operations.*`) | Direct `public import` Targets | Primary Source / Provenance | Bounded-Group Operator & Parity-Bypass Role |
|---:|:---|:---|:---|:---|
| 82 | `ReciprocityRules.ReciprocityRules` | `Topologies.GeometricTopologies`, `LimitsAndBounds.GPFownershipRules` | `ES_Zeros` `Step83`, `SquareRootReciprocityAndShearWaveMap` | Natural involution $Q = \lfloor N/d\rfloor \implies \lfloor N/Q\rfloor = d + \dots$ & divisor-cofactor reciprocity |
| 83 | `ReciprocityRules.ReciprocalRules` | `Operations.ReciprocityRules.ReciprocityRules`, `LimitsAndBounds.PrimeProgressionPnPlusOneRules` | `Explicit Memory`, `Bypassing` | Reciprocal wave-segment onset delay ($j \to$ first-obstruction wave law) |
| 84 | `ReciprocityRules.ModularComplementRules` | `Operations.ReciprocityRules.ReciprocityRules`, `Topologies.ModularTopologies` | `ES_Zeros` `Step83`, `MaxGaps` §1 | Step 83 1-bit borrow shear ($Q_U \ge 2$) & mirror complement reflections |
| 85 | `ReciprocityRules.ComplexReciprocalRules` *(QUARANTINED LEAF)* | `Operations.ReciprocityRules.ReciprocityRules`, `Topologies.ComplexExtensionTopology` | `ES_Zeros` `Step233`, `MaxGaps` (`02_omc`) | Quarantined Hilbert-90 norm-1 torus & analytic reciprocal operators (**0 downstream spine imports**) |
| 86 | `OMC.OMC5iBER_Definition` | `Operations.ReciprocityRules.ModularComplementRules`, `LimitsAndBounds.LPFownershipRules` | `IdeasConvoContinued.pdf` pp. 29–33 | Non-binary `Q_shear` register & exact singleton-prime closure above $\lfloor\sqrt{X}\rfloor$ |
| 87 | `OMC.OMCsubgroupDefinitions` | `Operations.OMC.OMC5iBER_Definition`, `FlickerWaveform.PrefixCoset_Definition` | `IdeasConvoContinued.pdf` p. 30 | Coset subgroup decompositions & $W_{30030}/W$ rail templates |
| 88 | `OMC.QuotientWaveShearCRT` | `Operations.OMC.OMCsubgroupDefinitions`, `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `Bypassing` pp. 67–68, `GUARD-44` | Division-free `tZeroShear = t_q * u_Z + c_base < q`, $Z = Wk + u_Z$, antitone $Z_1 \ge Z_2 + 2$ |
| 89 | `OMC.OMCBitwiseOperations` | `Operations.OMC.QuotientWaveShearCRT` | `IdeasConvoContinued.pdf` pp. 42–44 | Zero-fiber 64-frame rail masks & `sq_mask_mod64` cut-line |
| 90 | `OMC.OMCPairwiseOperations` | `Operations.OMC.OMCBitwiseOperations`, `LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence` | `IdeasConvoContinued.pdf` pp. 34–35, `V60` | Symmetric $w_\pm(d, u)$ pairs & exact incidence–redundancy $G_E + I_E = A_E + R_E$ |
| 91 | `OMC.O_5iBER_Topology_Extension` | `Operations.OMC.OMCPairwiseOperations`, `Topologies.CoordinateGridTopology` | `ES_Zeros` `Step250`, `FiberSpace` `Scale5iBERBridge` | Lifts deduplicated OMC fibers onto the 6D Squarorial address bundle |
| 92 | `MUR.MURminWindowRules` | `Operations.OMC.OMCPairwiseOperations`, `LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer` | `IdeasConvoContinued.pdf` p. 49, `Step253c` | Minimal witness radius $K_{\min}(E)$, $q_E^2$ & $H_3(M)$ inner windows |
| 93 | `MUR.MURmaxWindowRules` | `Operations.MUR.MURminWindowRules`, `LimitsAndBounds.UniversalExactSpeciesDensities` | `ES_Zeros` `Step248`, `Step253d` (`Check 7`) | Full $(3, M)$ & sub-half $(M/2, M)$ ($2b_{\mathrm{hi}} < M \implies 0$ resonant $d \mid 2M$ hits) envelopes |
| 94 | `MUR.MURVariableWindowRules` | `Operations.MUR.MURmaxWindowRules`, `Operations.OMC.O_5iBER_Topology_Extension` | `ES_Zeros` `Step250`, `Step253a` (`Checks 2, 4A, 6`) | Pre-clipped $[a, b_{\mathrm{hi}}]$ windows, $2q_{\mathrm{up}}$ single-hit cells & decoupled `(L_up d, L_low)` screens |
| 95 | `MUR.MURWaveSymmetricSumRules` | `Operations.MUR.MURVariableWindowRules`, `Topologies.PureBaseN` | `IdeasConvoContinued.pdf` p. 12, `Step182` | Bilateral MUR carry/borrow sums & $\chi_4$ reflection sign law |
| 96 | `MUR.MURsummation` | `Operations.MUR.MURWaveSymmetricSumRules`, `LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate` | `IdeasConvoContinued.pdf` p. 12, `Step255c` | Master deduplicated MUR ledger $N_{\mathrm{odd}}(E) = |L_E| - \sum_{\tau \in \mathcal{S}_{\mathrm{comp}}} |B_\tau^{\mathrm{odd}}(E)|$ |
| 97 | `OvercomingSelbergParity` | `Operations.OMC.QuotientWaveShearCRT`, `Operations.MUR.MURsummation`, `LimitsAndBounds.PrimeGaps.MaxNextPrimeGap` | `OSP-01`–`OSP-06` Specsheet | **Stage 7 Parity-Bypass Capstone** (`ParityBypassCertificate`, non-binary `Q_shear`, bilateral $\Omega$-excess, Role-A lock) |

### Detailed Specification — `Operations.OvercomingSelbergParity` (`OSP-01` – `OSP-06`)

- **Namespace:** `ExactFlicker.Operations.OvercomingSelbergParity` (`< 900` lines, pure $\mathbb{N}$ / `Finset ℕ`, `0` `omega`/`sorry`/`admit`/`decide`/`native_decide`/`axiom`, `0` imports from `RealNumbers` or `ComplexExtensionTopology`).
- **Naming Guard:** Reserve `(p_1, p_2)` strictly for prime–prime target pairs and `d` or `q` strictly for P-ven divisors (barring Chen $1+2$ drift).

| Section | Focus | Required Formal Declarations & Theorems | Parity Obstacle Resolved |
|:---|:---|:---|:---|
| **`OSP-01`** | Binary Shadow Blindness | `binaryDivisibilityShadow (z n : ℕ) : Finset ℕ`; `selberg_binary_shadow_indistinguishable` ($p_1 > z$ vs. $q_1 q_2$ both have shadow $\varnothing$ despite $\Omega_5 = 1 \ne 2$); `divisor_supported_weight_blind_above_cutoff` ($W(n) = \lambda_0$ identically on $p_1, q_1^2, q_1 q_2$). | Formalizes classical flat-congruence Selberg parity barrier. |
| **`OSP-02`** | Quotient-Scale Separation | `unit_hyperplane_iff_pa_and_interior_rail_iff_composite` ($n \in \mathrm{PA\_Set} \iff n / \mathrm{lpf}\;n = 1$ vs. $2 \le \mathrm{lpf}\;n \le n / \mathrm{lpf}\;n$); `qShear_separates_pa_from_rough_semiprime` (`qShear S p_1 = p_1` vs. `qShear S (q_1 * q_2) = q_2 < q_1 * q_2`); `upper_mur_zero_self_hit_qu_ge_two` ($2 \le Q_U$, zero prime self-hits). | Separates primes (`Q = 1`) from rough semiprimes (`Q >= 2`) via quotient retention. |
| **`OSP-03`** | Orthogonal First-Owners | Bind `chiLPF_mul_eq_zero_of_ne` to `PairwiseDisjoint` $V_d^{\mathrm{comp}}$; `sign_free_pven_cardinal_conservation` ($|C \cap \mathrm{PA}| + \sum_{d} |C \cap V_d^{\mathrm{comp}}| = |C|$, zero $(-1)^k$ Möbius terms); `ofm_raw_strikes_eq_redundant_add_true_tail`. | Eliminates inclusion–exclusion Möbius sign blowup. |
| **`OSP-04`** | Cube-Root Collapse & Secants | `post_cube_root_omega_ge_three_empty` ($C_3$-rough $u < q_{\mathrm{next}}^3 \implies \Omega_5(u) \in \{1, 2\}$); `cube_root_cofactor_automatic_primality` ($Z \le X/q_{\mathrm{next}} < q_{\mathrm{next}}^2 \implies \mathrm{Nat.Prime}\;Z$); Squareorial/`6k-1` `SQA_Set = ∅` & linear `sumFromTo` secant bijection. | Collapses 10 higher-$\Omega$ species & certifies cofactors without $\sqrt{X}$ CRT loops. |
| **`OSP-05`** | Bilateral $\Omega$-Excess & Fubini | `bilateralOmegaExcess (a b : ℕ) : ℕ := (bigOmega5 a + bigOmega5 b) - 2`; `bilateralOmegaExcess_eq_zero_iff_pa_pair` (`= 0 ↔ PA × PA`, whereas Chen `PA × PureP2` / `PA × SQA` evaluates strictly to `1`); `fubini_cell_transpose_eliminates_parity_clustering` (`natMin (|K_avail d|) (|Env_LPF d|)`). | Eliminates Chen $1+2$ ambiguity and local parity clustering. |
| **`OSP-06`** | `ParityBypassCertificate` | `structure ParityBypassCertificate (Carrier : Finset ℕ)` bundling disjoint `PA`, `SQA`, `PureP2`, `HigherOmega`, $(d, Z)$ Quotient-Shear bijection on `PureP2`, and subtraction-free `|PA| + |SQA| + |PureP2| + |HigherOmega| = |Carrier|`; `roleA_parabola_witness_neq_chen_triple` ($\Omega_5(p_1 n_2) = 2 \iff n_2 \in \mathrm{PA\_Set}$). | Locks Role-A witness invariant across Stage 8 & `TwinPrimes`. |

---

## Stage 8: `Goldbach/` (17 Modules — Proof-Specific Modifiers, Forward FTDM Deconstruction & Ternary Lift)

| # | Module (`Goldbach.*`) | Direct `public import` Targets | Primary Source / Provenance | Proof-Specific Role on Scoped Wave Sets |
|---:|:---|:---|:---|:---|
| 98 | `limits.EvenToMidpointRelationships` | `ExactSpecies.SixRail_EvenSpecies`, `Operations.MUR.MURmaxWindowRules` | `ES_Zeros` `Step236`, `Step256a` | $E = 2M$ parity, residual midpoint guard $M \ge 6$, parity-matched radius $r_0 \in \{1, 2\}$ |
| 99 | `limits.EvenToPrimeComplementRelationships` | `Goldbach.limits.EvenToMidpointRelationships`, `LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence` | `IdeasConvoContinued.pdf` pp. 6–8, 12–15 | $U = E - p$ complement bounds, guarded $q_E^2$ shield & top-down $E/m$ quotient-zone exclusions |
| 100 | `limits.MidpointToPrimeComplementRelationships` | `Goldbach.limits.EvenToPrimeComplementRelationships`, `Operations.MUR.MURVariableWindowRules` | `ES_Zeros` `Step253a`, `Answers_Ledger_v4` (`2r < M`) | Radius involution $r = M - p \leftrightarrow M + r$ & $2r < M$ sub-half non-resonance ($\gcd(M, r)=1$ automatic) |
| 101 | `limits.PrimeToPrimeComplementRelationships` | `Goldbach.limits.MidpointToPrimeComplementRelationships`, `Operations.OMC.QuotientWaveShearCRT` | `ES_Zeros` `Step253b`, `STAGE3-GATE-01/02` | Bilateral $N_{PC}$ vs. $N_{CC}$ ($X_c$ credit) separation & split-rail product law |
| 102 | `limits.PureNDyadicPrimeSupply` | `Goldbach.limits.MidpointToPrimeComplementRelationships` | `ES_Zeros` `Step255a` (`Option 6A`) | Pure-$\mathbb{N}$ Kummer central-binomial valuation & prime-free `erdosDyadicPrimeFloor` on $S_{\mathrm{sub}}$ |
| 103 | `limits.FibonacciAndEulerRelationships` | `Goldbach.limits.PureNDyadicPrimeSupply`, `LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate`, `ExactSpecies.Catalan.CatalanWeightingFunctions` | `IdeasConvoContinued.pdf` p. 12 | $M = F_n + s$ reflected carry, unconditional Lucas escape & Catalan positivity $K(E) > 0 \iff N_{\mathrm{odd}}(E) > 0$ ($E \ge 6$) |
| 104 | `GoldbachEvenSpecies` | `ExactSpecies.SixRail_EvenSpecies`, `Goldbach.limits.PrimeToPrimeComplementRelationships` | `IdeasConvoContinued.pdf` pp. 22–26 | Two-sided $13 \times 13$ mirrored species matrix $(\tau(L), \tau(E-L))$ & 6-rail chiral pair routing |
| 105 | `ValidGoldbachEvenRules` | `Goldbach.GoldbachEvenSpecies`, `Operations.MUR.MURminWindowRules` | `ES_Zeros` `Step256a–b` | Direct boundary witnesses ($M$ prime, $2M-3$ prime, $q_E^2$ frontier, verified $[4, 34641]$ prefix evaluators) |
| 106 | `CountercaseGoldbachRules` | `Goldbach.ValidGoldbachEvenRules`, `LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover` | `ES_Zeros` `Step236`, `Step253c` | Peano minimal countercase $M_{\min}$, buffered reserve & predecessor blocking identity at $M_{\min} - 1$ |
| 107 | `SemiprimeWitness` | `Goldbach.GoldbachEvenSpecies`, `Topologies.PureBaseN` | `ES_Zeros` `SemiprimePincer`, `MCE-PIN-01` | Role-A parabola witness $X = p_1 p_2 = M^2 - r^2$ & $\Phi(X) = X - Y = 2M$ |
| 108 | `SemiprimeWitnessLock` | `Goldbach.SemiprimeWitness`, `Operations.OvercomingSelbergParity` | `OSP-05/06`, `GUARD-17` | Type-level regression lock barring Role-B Chen $1+2$ ($2M = p + dZ$) substitutions |
| 109 | `SecantParabola` | `Goldbach.SemiprimeWitnessLock`, `Operations.ReciprocityRules.ReciprocityRules` | `ES_Zeros` `Step49`, `Step255b` | Linear `sumFromTo` secant coordinates, gap-midpoint witness & list Cauchy–Schwarz step energy |
| 110 | `CayleyTrianglesPyelotomy` | `Goldbach.SecantParabola`, `Operations.ReciprocityRules.ModularComplementRules` | `ES_Zeros` `Step188` | Difference-of-squares dual Cayley triangle / pyelotomy decomposition on constant-sum chords |
| 111 | `OtherLocalLawsAndLimits` | `Goldbach.CayleyTrianglesPyelotomy`, `LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer` | `ES_Zeros` `Step252c`, `Step255b` | Wide near-square zero-sliver pinch $4M + 2 < 3(q_0+1)^2$ & mod-420 48-class cube-free locks |
| 112 | `FubiniCellTranspose6dPlacement` | `Goldbach.OtherLocalLawsAndLimits`, `Goldbach.limits.FibonacciAndEulerRelationships`, `Operations.MUR.MURsummation`, `Operations.OvercomingSelbergParity` | `ES_Zeros` `Step250`, `Step253a`, `OSP-05` | Pre-clipped $2q_{\mathrm{up}}$ cell bijection $C_k \simeq O_k$, 6D $\alpha(r)$ reconstruction & transpose-first Lucas-clipped cap |
| 113 | `ExactFlickerGeneralizedGoldbachBinary` | `FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet`, `FlickerWaveform.ExactFlicker`, `Goldbach.FubiniCellTranspose6dPlacement`, `Goldbach.CountercaseGoldbachRules`, `Operations.OvercomingSelbergParity` | `IdeasConvoContinued.pdf` p. 12, `Step230`, `OSP-06` | Deconstructs odd-restricted $\mathcal{M}_E$ & $S(E)$ on `FTDMPulseLocalSet` + operational MUR/OMC surplus |
| 114 | `TernaryCrossover` | `Goldbach.ExactFlickerGeneralizedGoldbachBinary` | `ES_Zeros` `FiveUPTernaryCrossover` | Lifts binary `S(E) = 1` (`HasMURPrimePair`) unconditionally to all odd $N \ge 7$ |

---

## Parked Parallel Capstone: `TwinPrimes/` (4 Modules — Standalone From `Goldbach/`)

| # | Module (`TwinPrimes.*`) | Direct `public import` Targets | Primary Source / Provenance | Proof-Specific Role on Scoped Wave Sets |
|---:|:---|:---|:---|:---|
| 115 | `TwinWaveFunctions` | `FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet`, `Topologies.PrimeModularSignatures` | [TP-CC.pdf](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TP-CC.pdf) §1–2 | $\Psi_{\mathrm{twin}}(k)$ on $6k \pm 1$, starting offset $(q^2-1)/6$, $6k-1$ subspace square immunity |
| 116 | `TwinReciprocalSegmentReduction` | `TwinPrimes.TwinWaveFunctions`, `Operations.ReciprocityRules.ReciprocalRules` | `TP-CC.pdf` | Native `minFac` reduction that $[p_n^2, p_{n+1}^2)$ non-twins use only $5 \le q \le p_n$ |
| 117 | `TwinMod24ParityExclusion` | `TwinPrimes.TwinReciprocalSegmentReduction`, `LimitsAndBounds.UniversalModularRestrictions` | `TP-CC.pdf` | Refutes Case 1 (period-6 rail parity) & Case 2 (mod 4/8/12/24 alternating cover) |
| 118 | `TwinSegmentRelayAndBisection` | `TwinPrimes.TwinMod24ParityExclusion`, `Operations.OMC.QuotientWaveShearCRT`, `Operations.OvercomingSelbergParity`, `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `TP-CC.pdf`, `OSP-04/06` | Case 3 $g_n \ge 4$ wave-sum expansion vs. Stage-$s$ $M_6$ origin-collimated zero-run |

---

## Quarantined Legacy `ES_Zeros` Modules (Do Not Migrate)

| Legacy `ES_Zeros` Module(s) | Quarantine Reason & Enforcing Guard |
|:---|:---|
| `Step18` (`kb_carrier` $2M = p + qt$), `Step194` (`ChenOnePlusTwoThreshold`), `Step257c` ($s = 2$ sifting) | **Chen $1+2$ & Role-B Substitutions:** Permanently barred by `Operations.OvercomingSelbergParity` (`OSP-05/06`), `Goldbach.SemiprimeWitnessLock`, and `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard`. |
| `LucasPullback §4` (`survivorProductAux`) | **Degraded Generator:** Tested composite divisors $2 \le r \le p_n$ and used `omega`; superseded in Stage 2 by `PrimePulseGeneratorSource` (`prime_arithmetic_generator.py`) + `FactorialPrimorialGeneratorSource`. |
| `Step244` (`SaturationCollapseW210SublatticeAndPeanoPredecessorWeld_v1`) | **Unclosed `sorryAx` Dependencies:** Logged `6` `sorryAx` declarations in [244build.log](file:///home/nothideokuze/NewMagik/ES_Zeros/244build.log); superseded by clean `Step246`–`Step253a` bijections. |
| `Step235`, `Step250.commonPredecessorTarget` (`2 ∣ W_s` lock), `Step252a` (`2 ∣ W_s` & coupled `L_aux(3) = ∅` / per-cell sum stall), `Step252c` ($M = 18{,}754$ `297 > 274` step bug) | **Superseded Detours & Interface Traps (`GUARD-11`, `GUARD-19`, `GUARD-25`, `GUARD-26`, `GUARD-34`):** Replaced by pre-clipped odd-wheel Fubini, transpose-first Lucas caps, decoupled `(L_up d, L_low)`, and `|H_3(M) ∩ {r1, r2}| < |H_3(M)|`. |
| `Step254b`, `Step254c` (`Step254CrossoverContract`), `P10_UnconditionalGoldbachCapstone` | **Circular Full-Screen Premise & Conditional Wrapper (`RV-01/02`, `GUARD-37`, `GUARD-38`, `GUARD-44`):** `slack = 0` full-screen cap equals `|S_sub|` at countercases, and 1D CRT-only sieving is barred by `GUARD-44`. |
| `Step21_PrimorialLock*` / `PrimorialLockedRouteA/B` above $M = 288$ | **Dead Primorial-Above-$M$ Predecessor Shifts (`GUARD-03`):** $M - P_n\# < 0$ for all $M \ge 289$; only realizable sub-midpoint anchors $W_k \ll M$ enter `PrimorialProgressionPnPlusOneRules` and `MURVariableWindowRules`. |
