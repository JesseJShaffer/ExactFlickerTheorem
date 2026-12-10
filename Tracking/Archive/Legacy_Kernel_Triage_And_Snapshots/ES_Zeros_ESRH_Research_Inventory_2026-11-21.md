# ES_Zeros Riemann hypothesis research inventory

**2026-11-21 · ExactFlickerTheorem · Stage 10**

**Import the native Euler product from Step 233 first, followed by the fourteen-family and signed character series from Step 234.** These are infinite series with proved absolute convergence for $\operatorname{Re}(s)>1$. They connect the coefficients computed by PrimeEX and Exact Flicker to analytic functions. A Lean 4.36.0 proof reproduced below already establishes the generic product, its specialization to `riemannZeta`, and the partition using the kernel's own `exactSpeciesOf`. Its final theorem computes the local exponents and all fourteen tags from FTDM bands and recovers Mathlib's zeta on that half-plane. The historical work also supplies exact finite placement identities and conditional bounds. The sources reviewed leave the general critical-strip zero statement open. [Step 233](../../ES_Zeros/Step233_NativeSpeciesEulerDirichlet_v1.lean#L112) · [Step 234](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L493) · [Stage 10 RH target](../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L24)

The [declaration inventory](ES_Zeros_ESRH_Declaration_Inventory_2026-11-21.csv) contains **237 records from 38 historical modules**. Each row gives the qualified Lean name, source line, statement or definition signature, source checksum, verification evidence, proposed treatment, and a checked-in kernel file to consult. The kernel reference identifies an owner or a consumer. Proposed analytic additions belong in the opt-in `RiemannHypothesis.ComplexBridge` library. [Lake targets](../lakefile.toml#L71)

## Import order and mathematical content

| Order | Proof information to recover | Integration and acceptance condition |
|---|---|---|
| 1. Native weighted Euler product | For $a_w(n)=\prod_{p\mid n} w(p,v_p(n))$, the donor proves coprime multiplicativity, absolute summability of $a_w(n)n^{-s}$ for $\Re(s)>1$ and $\lvert w(p,e)\rvert\le1$, and `HasProd` if $w(p,0)=1$. It sets the term at 0 to zero and gives 1 the empty product. [Step 233, coefficient and product](../../ES_Zeros/Step233_NativeSpeciesEulerDirichlet_v1.lean#L35) | Use `primeSupportFinset` and `eDepthExec`. The proof below verifies both equalities to Mathlib's factors and shows the all-prime constant weight gives $\zeta(s)$. This supplies a concrete first target for the opt-in library. [Prime support](../ExactSpecies/PrimeEX/DehydratingPrimeEx.lean#L12) · [Depth specification](../Topologies/Domains/ExactExponentDomains_PrimeEx.lean#L147) |
| 2. All species and the two pseudo ranks | Indexed coefficients select the five exponent markers. Model A has a prime-local product. Model B admits an exact linear combination of two multiplicative series. In the unmasked case its sum is $E_r[1+r(Z_2-1)]$, where $E_r=\prod_p(1+r p^{-s})$, $Z_2=\prod_p(1-p^{-2s})^{-1}$, and $\lvert r\rvert\le1$. Source masks, bounded prime phases, and inclusion–exclusion for exact exponent bands are available. [Step 233, indexed selector](../../ES_Zeros/Step233_NativeSpeciesEulerDirichlet_v1.lean#L158) · [Model B](../../ES_Zeros/Step233_NativeSpeciesEulerDirichlet_v1.lean#L430) · [Exact bands](../../ES_Zeros/Step233_NativeSpeciesEulerDirichlet_v1.lean#L564) | Use the current tuple and pseudo ranks. Step 234 gives $1+\sum_{\text{13 nonunit tags}}D_{\rm tag}=D$. The proof below verifies a sum over all fourteen current tags. For individual legacy-to-kernel family identities, transport the realized tuple and identify the separate unit contribution. [Kernel classifier](../ExactSpecies/ExactSpecies_canonicalDefinitions.lean#L19) · [Kernel pseudo ranks](../ExactSpecies/PseudoRSC_canonicalDefinitions.lean#L15) · [Explicit fourteen terms](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L501) |
| 3. Prime powers and the signed Catalan series | A one-source series is a sum over $p^{k+1}$. Fixed positive depth gives a prime sum. Depths $a+kd$, $a,d>0$, give the local factor $p^{-as}/(1-p^{-ds})$. A repeated band subtracts the unit and single-source terms. The $\chi_4$ Euler product holds on $\Re(s)>1$, and at $s=2$ it sums the physical weights $\chi_4(n)/n^2$. [Prime powers](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L124) · [Repeated band](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L240) · [Catalan specialization](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L373) | Match the donor's integer `chi4` with `chi4Nat` on naturals and `catalanWeightQ`. Preserve sign, the even prime, and source masks. The aggregate contains a particularly useful consumer tying all fourteen signed families to the physical coefficients for general $s$. The separate numerical normalization at $s=2$ for odd nonunit **squares** is $\sum_{k\ge0}(2k+3)^{-4}=\pi^4/96-1$. [Current weights](../ExactSpecies/Catalan/CatalanWeightingFunctions.lean#L13) · [Aggregate signed partition](../../ES_Zeros/FiberSpaceESRHLibrary.lean#L513) · [Fourth-power check](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L273) |
| 4. Masked squarefree spine and square backbone | `maskedPhaseTotalSeries_decouples` proves a product of two **infinite** products. At each retained prime the factors are $1+z_p$ and $(1-z_p^2)^{-1}$, with $z_p=\phi(p)p^{-s}$, $\lvert\phi(p)\rvert\le1$, $\Re(s)>1$. [Step 234, infinite factorization](../../ES_Zeros/Step234_ExactSpeciesDirichletSubfamilies_v1.lean#L549) | Specialize the mask explicitly. With odd primes and $\phi(p)^2=1$ on retained primes, the intended square factor is $(1-2^{-2s})\zeta(2s)$. Stage 10 proves this named function is nonzero for $\Re(s)\ge1/2$, $s\ne1/2$, and isolates zeros **given** `h_fac`. First identify the donor product with that function on the overlap. Extending the identity for a chosen physical factor further requires its own analytic argument. [Stage 10 finite and global factors](../RiemannHypothesis/ComplexBridge/DualChannelSQABackbone.lean#L123) |
| 5. Placement-sensitive estimates | Integer mirror cancellation, finite block subtraction, signed/unsigned moments, LPF/GPF shell conservation, local highest-power termination, and finite Abel summation are available. The indexed Abel bound keeps a separate bound on each partial sum. Step 118 has a bounded-variation version. [Moment bridge](../../ES_Zeros/ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean#L148) · [Shell ledger](../../ES_Zeros/ExactLPFGPFMatrixLedger.lean#L113) · [Indexed Abel bound](../../ES_Zeros/FiveUPTernaryCrossover.lean#L103) · [Step 118](../../ES_Zeros/Step118_TernaryLadderReductionAndBoundedVariationAbelBridge_v1.lean#L83) | Reuse these statements when there is a specific physical sum to bound. The current kernel already proves integer mirror cancellation and absolute summability for its unsigned screened blocks when $\Re(s)>-1$ and its antisymmetric signed blocks when $\Re(s)>0$, for $A\ge3$. Record the block coefficients and all screening terms in any identification with an $L$-function. [Integer moments](../RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean#L617) · [Unsigned and signed blocks](../RiemannHypothesis/ComplexBridge/LighthouseQuadrupoleContinuation.lean#L416) |

### Keeping the FTDM coordinates through the import

Step 229 proves `bandDecodedIndexedRSC n = nativeIndexedRSC n` for $n>0$, along with the complete-frame orthogonality and a separate clipped-frame cross term. Step 231 identifies each marker coefficient with the selector of a concrete degree. These are the appropriate entry points for a series selected by physical waveform coordinates. The current kernel already proves that the band decoder recovers every supported prime exponent and the full species tuple. It also recovers the two pseudo ranks. The checked example uses the exponent and tuple equalities to identify each individual FTDM family series term by term with its canonical counterpart. The existing finite-window partition and localized affine Gram identity retain the corresponding placement data. Pass the input number, source mask and decoded degree to the coefficient before taking the infinite sum. A sum over all tags alone cannot recover a particular window or source mask. [Historical decoder](../../ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean#L384) · [Clipped cross term](../../ES_Zeros/Step229_ExactFlickerOrthogonalBurau_v1.lean#L105) · [Marker selector](../../ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean#L348) · [Current exponent and tuple equalities](../FTDM_Orthogonal_WaveModulator/ExactRSCBridge.lean#L58) · [Current pseudo-rank decoder](../FTDM_Orthogonal_WaveModulator/PseudoRSCBridge.lean#L63) · [Kernel reconstruction](../FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean#L256) · [Finite window](../FTDM_Orthogonal_WaveModulator/FTDMWaveform.lean#L64) · [Localized Gram identity](../FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean#L224)

The register map from the old seven stored fields to the new tuple is `pCountK ↦ k`, `sqCountJ ↦ j`, `cubeCountL ↦ ell`, `sharedCount ↦ s`, `sqOnlyCount ↦ j0`, `pureCubeCount ↦ c0`, and `squareBlockDepth ↦ B`. Old `Monad` maps to `UNIT`. The donor tests `B ≤ 1` in two branches where the current classifier tests `B == 1`. On a realized tuple the qualifying square source contributes at least one square block. A per-tag port should prove that invariant and `j0 = j - s`. An unconstrained record with $k=\ell=s=0$, $j=j_0=1$, $B=0$ takes the donor's SQ-A branch and the kernel's SQ-B branch. The fourteen-way partition in the checked example uses the kernel classifier directly. [Old tuple and classifier](../../ES_Zeros/Step185_NativeOmegaV3IndexedRSCDecomposerAndOMCCrosswalk_v1.lean#L281) · [Current tuple construction](../ExactSpecies/RSC_canonicalDefinitions.lean#L135) · [Current classifier](../ExactSpecies/ExactSpecies_canonicalDefinitions.lean#L19)

## Which results bear on zeros

| Source | Established statement and remaining premise |
|---|---|
| Finite species and mirror packages | The kernel already has the finite fourteen-species $H_P H_Q$ factorization. The old zero-equivalence theorem takes the factorization, spine identity, and $H_Q\ne0$ as inputs. The generic finite mirror theorems over a commutative ring conclude $2\sum=0$. Cancelling 2 requires an appropriate coefficient ring, as supplied by $\mathbb Z$ or $\mathbb C$. [Current factorization](../ExactSpecies/ExactSpecies_canonicalDefinitions.lean#L171) · [Old zero equivalence](../../ES_Zeros/ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean#L75) · [Signed moments](../../ES_Zeros/ExactSpecies_RH_Bridge_and_Zeta_Wave_Moments.lean#L184) |
| Prefix wave and prime-square packages | The source preserves the finite prefix, the square at its own seed, and the finite difference from removing a residue. `wave_segment_cycle_hurwitz_decomposition` quantifies over one cycle and an arbitrary weight. Its proof supplies the exact finite deletion identity. A Hurwitz-series continuation additionally needs the concrete weight, reindexing and summation justification, and the analytic identification. [Prefix cycle](../../ES_Zeros/AnalyticContinuationPrimeSquareAndPrefixWave.lean#L305) · [Square strike](../../ES_Zeros/PrimeSquareGeneratingFunction_SQA.lean#L63) |
| Step 30 and precursor certificates | The highest-power termination and telescopes are useful independently. For $\sigma>1/2$ the master certificate assumes a reverse-triangle bound, Euler lower bound, signed ray estimate, SQ/C and multipole majorants, `0 < mod_H_Q`, and a strict combined budget `h_cert`. Its conclusion is `0 < mod_W_phys ∧ 0 < mod_W_phys * mod_H_Q` for supplied real values. A zeta application must construct these values from the desired function and establish the estimates throughout the claimed domain. The shear-band version carries an additional band sum. [Local telescope](../../ES_Zeros/Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean#L97) · [Master hypotheses and result](../../ES_Zeros/Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean#L301) · [Shear bands](../../ES_Zeros/Step30_Branch02AndSQCTelescopingRHCertificate_v1.lean#L376) |
| Step 119, theta, and positivity | The old Jensen-ball result receives its zero-count inequality and rectangle error as hypotheses. The current kernel identifies the principal theta/Mellin absorber with $\tfrac12s(s-1)\Lambda(s)$ away from $0,1$, and proves real-axis nonvanishing for $1/2<\sigma<1$. Its all-degrees Jensen consumer still takes both hyperbolicity and the implication to RH. The finite prime-power energy satisfies its support-restricted positivity contract. An explicit-formula application needs the identification with the intended form on the required test functions. The character real-interval theorem likewise takes the corresponding absorber positivity. [Old Jensen-ball statement](../../ES_Zeros/Step119_ClassicalLargeSieveAgmonJensenAndQSETelescope_v1.lean#L145) · [Completed absorber](../RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean#L822) · [Real interval and Jensen consumer](../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L278) · [Character positivity](../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L1019) · [Finite energy](../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L1161) |

## Other research recovered

- **A clipped bound inside Step 235.** For $M\ge4$, set $U=\min(M+\mathrm{hi},2M-3)$ and $L=M+\max(1,\mathrm{lo})$. For any source mask and any five-marker degree, the absolute Catalan mass in that physical upper-window slice is at most `closedSpeciesCount N U degree` divided by $L^2$, where $N$ counts the permitted prime sources up to $U$. The assignment count retains the degree and the exponent cap. This is a reusable finite upper bound at $s=2$, buried inside a module the earlier ledger set aside for its margin-transport argument. Extract its Step 231 estimate and the clipped-index bounds individually. The test for the kernel's assignment formula is agreement on the same capped alphabet and exponent box. [Exact clipped statement](../../ES_Zeros/Step235_FiberSpaceNativeMarginTransport_v1.lean#L955) · [General masked mass bound](../../ES_Zeros/Step231_ExactFlickerSpeciesGapAndGear_v1.lean#L1155) · [Historical capped count](../../ES_Zeros/FiniteIndexedSourceAssignments.lean#L324) · [Kernel assignment formula](../ExactSpecies/RSC_canonicalDefinitions.lean#L177)
- **B05 D7G/D7H.** The historical tracker credits a three-channel signed LPF/GPF shell decomposition. The ES_Zeros shell matrix proves row/column conservation and finite history telescoping. The project write-ups recovered in `PartialResearchData` give the more specific $C_{r,g}=L_{r,g}+M_{r,g}+G_{r,g}$ and the physical interval projector. D7G states the endpoint signs for **real** $s>1$ and odd primes $r<g$. The middle sign depends on the intermediate primes. D7H retains the interval and cofactor. These are promising specifications for an additional Lean proof. I found finite shell ingredients and the character Euler product in the loose ES_Zeros sources, but no matching Lean declaration giving the three signed channel laws. [Tracker attribution](../../ES_Zeros/logs/Theory_Tracker_v8_1.md#L415) · [Shell ledger](../../ES_Zeros/ExactLPFGPFMatrixLedger.lean#L246) · [D7G formulas and signs](../../PartialResearchData/MD-TXT-2/49_B05_D7G_SIGNED_JOINT_OWNER_THREE_CHANNEL_THEOREM_2026-10-19.md#L38) · [D7H interval projector](../../PartialResearchData/MD-TXT-2/51_B05_D7H_EXACT_GPF_COFACTOR_PHYSICAL_PROJECTION_2026-10-19.md#L57) · [Kernel history surplus](../LimitsAndBounds/PseudoGPFownershipRules.lean#L205)
- **The nested ESRH and compute paths.** The two files under `ESZeros/ESRH` concern valuation/gap certificates and square-versus-semiprime ownership. Their root namesakes differ in content. The staging bridge transfers finite Goldbach populations. The compute tree's integer Ramanujan/Parseval conservation and quotient–remainder inversion are exact discrete results. They can support a finite wave-energy calculation. The reciprocal-zero lab and record-gap generator contain arithmetic species certificates and truncated coefficient material. [Nested Step 39](../../ES_Zeros/ESZeros/ESRH/Step39_TrackA_FourPrinciples_ValuationAndGapCertificates_v1.lean#L7) · [Nested Step 83](../../ES_Zeros/ESZeros/ESRH/Step83_OMCParityStrideGPFFiberAndResonantCreditWeld_v1.lean#L138) · [Staging bridge](../../ES_Zeros/staging_fiberspace_bridge/TrackA_ESRHNativeGoldbachBridge.lean#L44) · [Compute Parseval](../../ES_Zeros/ESZeros/compute/FiveUP_Infra_RamanujanHyperplane_And_ParsevalMode03.lean#L93) · [Reciprocal-zero extraction](../../ES_Zeros/fiveup_reciprocal_zero_lab/exact_species_extraction.log) · [Truncated generator](../../ES_Zeros/Python/5UP_RecordGap_PhaseSelector_LocalStudy_v1/5UP_RecordGap_BurauPrefixTensor_v4.py#L326)
- **Research notes and bundles.** `ExactExtract.md` describes the individual and mixed-species Dirichlet equations. The Catalan ledger and CC04 record the phase conventions, the zero term, and the unit. The historical bundle manifest indexes 726 Lean paths. Normalizing its `compute/` and `ESRH/` prefixes to this checkout leaves 130 bundle paths without a loose file at the corresponding location, including 111 under `.ResearchNotes`. Bundles 25–26 preserve Catalan bindings and a screened-credit adapter for Goldbach. The ESRH conversation and the Riemann-Bench review supply the history of the Stage 10 design. [ExactExtract](../../ES_Zeros/Notes/ExactExtract.md#L143) · [CC04 conventions](../../ES_Zeros/ESZeros/CC04_5iBER_Native_Prefix_Wave_Shear_Mathematical_Handoff_2026-10-18.md.txt#L17) · [Catalan ledger](../../ES_Zeros/ESZeros/CatalanConstant_Running_Research_Ledger_2026-10-19_v19.md.txt) · [Bundle manifest](../../ES_Zeros/lean_bundles/bundle_00_ARCHITECTURE_AND_INDEX.txt) · [Bundle 26](../../ES_Zeros/lean_bundles/bundle_26.txt#L434) · [ESRH conversation, pp. 6–14](../_a_NOTES/Conversations/ESRH.pdf) · [Riemann-Bench, pp. 19–23](<../_a_NOTES/Conversations/Understanding Riemann-Bench.pdf>)
- **Reproduced numerical evidence.** The Step 30 Python study fixes $B=720$, $W=30$, $L=720$, five real parts and four heights. The rerun reproduced all 20 archived rows byte for byte. The quadrupole sample uses 40 **prescribed potential differences**. It validates the telescope numerically. A physical-wave bound would also need the inequality between an actual segment error and that difference. [Audit code](../../ES_Zeros/Python/research_step22_infinite_burau_continuance/step30_b02_sqc_rh_certificate_audit.py#L35) · [Archived table](../../ES_Zeros/Python/research_step22_infinite_burau_continuance/step30_b02_sqc_rh_certificate_audit.csv)

## Verification and change record

The subsequent FiberSpace sweep recovered a complementary fixed-period construction. It identifies a physical bilateral phase with an elementary multiple of zeta and its matching-modulus character twist with the negative of the actual Dirichlet L-function. It also records which FiberSpace and ES_Zeros files are byte-identical. [FiberSpace sweep](FiberSpace_ESRH_Research_Inventory_2026-11-21.md) · [Stage 10 GRH notes](Specsheets/Stage10_RiemannHypothesis_Specsheet.md#grh-research-note-of-21-november-2026)

The on-disk census included 596 Lean files outside dependency and version-control directories, including 338 root modules, 249 under `ESZeros/compute`, and two under `ESZeros/ESRH`. The CSV is a curated declaration inventory across that census. Steps 233 and 234 expose 36 and 26 public theorems respectively. Following the local source imports from Step 234 reaches 272 modules including itself. All 272 matched the source bytes in the historical build mirror. The umbrella `FiberSpaceESRHLibrary` has 228 direct imports and reaches 333 local modules. Its signed partition is worth extracting individually. [Historical analytic track](../../ES_Zeros/logs/Theory_Tracker_v8_1.md#L409) · [Aggregate consumer](../../ES_Zeros/FiberSpaceESRHLibrary.lean#L513)

| Check performed on 2026-11-21 | Result |
|---|---|
| Twelve original donor modules on Lean `4.36.0-rc1`, Mathlib `94d4e1d4cc69` | Re-elaborated sources and ran `#print axioms` for all 147 public theorem declarations in these modules. All used subsets of `propext`, `Classical.choice`, and `Quot.sound`. Five tactic-linter warnings occurred in Steps 233 and 234. The audit also checked 26 definitions from these rebuilt sources. |
| Supporting historical declarations | Imported 58 additional declarations from cached RC1 objects after matching their local source dependencies to the historical mirror byte for byte. Their axiom checks passed. This brings the donor checks to 231 distinct CSV entries. The remaining six entries from the nested ESRH, compute and staging trees are marked `source inspection`. |
| Seven standalone donor modules on Lean `4.36.0`, Mathlib `8f0b06a5e55d` | Re-elaborated unchanged sources and checked all 64 public theorems. These 64 are included in the 147 above. |
| All five current Stage 10 modules, same release | Re-elaborated current files with `autoImplicit=false` and warnings treated as errors. All 52 declarations counted in the Stage 10 report passed their axiom checks. A further 12 Gaussian-integer simplification theorems used no axioms. The shared local build cache contained RC artifacts, so the release checks used a separate matching cache and a temporary output directory. [Earlier Stage 10 audit](Build_Audits/Stage10_Build_And_Axioms.md) |
| Kernel-native port example below | Eight explicitly audited declarations, including the generic `HasProd`, equality of the FTDM and canonical coefficients for each tag, and `ftdmFamilies_recover_zeta`. Strict release elaboration passed with the current classifier, current FTDM bridge and Mathlib. Porting the full five-marker, Model B and masked Catalan interfaces remains future implementation work. |
| Tracking change | Added this research inventory and its declaration CSV, and linked both from the ES_Zeros triage ledger. The checked integration example is embedded here for reuse. |

<details>
<summary>Reproduce the kernel-native Euler product and fourteen-family check in Lean 4.36.0</summary>

Save the block as `Pilot.lean` in a temporary directory. From a build of the current kernel using its pinned release dependencies, run `lake env lean -DautoImplicit=false -DwarningAsError=true /absolute/path/to/Pilot.lean`. The native coefficient and Euler-product proofs adapt the initial section of Step 233. The integration checks specialize to constant weights, partition by the current classifier, and recover Mathlib zeta using the full FTDM band decoder. [Historical proof](../../ES_Zeros/Step233_NativeSpeciesEulerDirichlet_v1.lean#L35)

```lean
import ExactSpecies.ExactSpecies_canonicalDefinitions
import FTDM_Orthogonal_WaveModulator.ExactRSCBridge
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option autoImplicit false
namespace InventoryPilot
open Finset
open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
local notation "nativeSourceSupport" => ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset

theorem nativeSourceSupport_factorSupport {n : ℕ} (hn : 0 < n) :
    nativeSourceSupport n = n.primeFactors := by
  ext p
  exact (mem_primeDivisorSupport_iff hn).trans (Nat.mem_primeFactors_of_ne_zero hn.ne').symm

theorem primeEX_eq_factorDepth {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    eDepthExec n p = n.factorization p := by
  obtain ⟨hDiv, hNext⟩ := eDepthExec_spec hn hp.two_le
  exact le_antisymm ((hp.pow_dvd_iff_le_factorization hn.ne').mp hDiv)
    (Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => hNext ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h))))

noncomputable def nativeSourceWeight (w : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ nativeSourceSupport n, w p (eDepthExec n p)

private theorem nativeSourceWeight_eq_factorWeight (w : ℕ → ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    nativeSourceWeight w n = ∏ p ∈ n.primeFactors, w p (n.factorization p) := by
  unfold nativeSourceWeight
  rw [nativeSourceSupport_factorSupport hn]
  exact prod_congr rfl fun p hp => by rw [primeEX_eq_factorDepth hn (Nat.prime_of_mem_primeFactors hp)]

theorem nativeSourceWeight_coprime (w : ℕ → ℕ → ℂ) {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hc : Nat.Coprime m n) :
    nativeSourceWeight w (m*n) = nativeSourceWeight w m * nativeSourceWeight w n := by
  have hd : Disjoint m.primeFactors n.primeFactors := hc.disjoint_primeFactors
  rw [nativeSourceWeight_eq_factorWeight _ (Nat.mul_pos hm.bot_lt hn.bot_lt),
    nativeSourceWeight_eq_factorWeight _ hm.bot_lt, nativeSourceWeight_eq_factorWeight _ hn.bot_lt,
    hc.primeFactors_mul, prod_union hd, Nat.factorization_mul hm hn]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hz : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun h => Finset.disjoint_left.mp hd hp h
    simp [hz]
  · apply prod_congr rfl
    intro p hp
    have hz : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun h => Finset.disjoint_left.mp hd h hp
    simp [hz]

noncomputable def nativeDirichletTerm (w : ℕ → ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else nativeSourceWeight w n * (n : ℂ)^(-s)

noncomputable def nativeDirichletSeries (w : ℕ → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, nativeDirichletTerm w s n

private theorem nativeDirichletTerm_coprime (w : ℕ → ℕ → ℂ) (s : ℂ) {m n : ℕ}
    (hc : Nat.Coprime m n) :
    nativeDirichletTerm w s (m*n) = nativeDirichletTerm w s m * nativeDirichletTerm w s n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [nativeDirichletTerm]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [nativeDirichletTerm]
  simp only [nativeDirichletTerm, ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn),
    nativeSourceWeight_coprime w hm hn hc, Nat.cast_mul, Complex.natCast_mul_cpow]
  ring

theorem nativeDirichletTerm_norm_summable {w : ℕ → ℕ → ℂ} {s : ℂ}
    (hs : 1 < s.re) (hw : ∀ p e, ‖w p e‖ ≤ 1) :
    Summable (fun n => ‖nativeDirichletTerm w s n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [nativeDirichletTerm]
  have hprod : ‖nativeSourceWeight w n‖ ≤ 1 := by
    simp only [nativeSourceWeight, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hw _ _)
  change ‖nativeDirichletTerm w s n‖ ≤ ‖(n : ℂ)^(-s)‖
  rw [nativeDirichletTerm, ite_eq_right hn, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hprod

private theorem nativeDirichletTerm_prime_pow {w : ℕ → ℕ → ℂ} (hw : ∀ p, w p 0 = 1)
    (s : ℂ) (p : Nat.Primes) (e : ℕ) :
    nativeDirichletTerm w s ((p : ℕ)^e) = w p e * ((p.val : ℂ)^(-s))^e := by
  have hCp : (((p : ℕ)^e : ℕ) : ℂ)^(-s) = ((p.val : ℂ)^(-s))^e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ (p : ℕ), Nat.cast_mul, Complex.natCast_mul_cpow, ih, pow_succ]
  have hPow : (0 : ℕ) < (p : ℕ)^e := pow_pos p.prop.pos _
  rw [nativeDirichletTerm, ite_eq_right hPow.ne', nativeSourceWeight_eq_factorWeight _ hPow, hCp]
  rcases eq_or_ne e 0 with rfl | he
  · simp [hw]
  · rw [Nat.primeFactors_prime_pow he p.prop, prod_singleton, Nat.factorization_pow_self p.prop]

/-- Absolute convergence and a genuine infinite Euler product. The local
weights can mark species, restrict sources to odd primes, or do both. -/
theorem nativeDirichlet_hasEulerProduct {w : ℕ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (h0 : ∀ p, w p 0 = 1) (hw : ∀ p e, ‖w p e‖ ≤ 1) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, w p e * ((p.val : ℂ)^(-s))^e)
      (nativeDirichletSeries w s) := by
  simp_rw [← nativeDirichletTerm_prime_pow h0 s]
  apply EulerProduct.eulerProduct_hasProd
  · simp [nativeDirichletTerm, nativeSourceWeight, nativeSourceSupport_factorSupport (Nat.zero_lt_one)]
  · exact fun hc => nativeDirichletTerm_coprime w s hc
  · exact nativeDirichletTerm_norm_summable hs hw
  · simp [nativeDirichletTerm]


theorem constantWeight_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    nativeDirichletSeries (fun _ _ => 1) s = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  apply tsum_congr
  intro n
  have hs0 : s ≠ 0 := by
    intro h
    norm_num [h] at hs
  by_cases hn : n = 0
  · simp [nativeDirichletTerm, hn, Complex.zero_cpow hs0]
  · simp [nativeDirichletTerm, hn, nativeSourceWeight, Complex.cpow_neg, one_div]

open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
private def allTags : Finset ExactSpecies14 :=
  {.UNIT, .P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
   .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C}

private theorem ourTag_mem (v : ExactSpecies14) : v ∈ allTags := by
  cases v <;> simp [allTags]

theorem kernelFourteenSeries {w : ℕ → ℕ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hw : ∀ p e, ‖w p e‖ ≤ 1) :
    (∑ tag ∈ allTags, ∑' n : ℕ,
      if exactSpeciesOf n = tag then nativeDirichletTerm w s n else 0) = nativeDirichletSeries w s := by
  have hsum (tag : ExactSpecies14) : Summable (fun n : ℕ =>
      if exactSpeciesOf n = tag then nativeDirichletTerm w s n else 0) := by
    apply Summable.of_norm
    refine (nativeDirichletTerm_norm_summable hs hw).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    by_cases htag : exactSpeciesOf n = tag
    · simp only [ite_eq_left htag, le_refl]
    · simpa only [ite_eq_right htag, norm_zero] using norm_nonneg (nativeDirichletTerm w s n)
  rw [← Summable.tsum_finsetSum (fun tag _ => hsum tag)]
  apply tsum_congr
  intro n
  simp [Finset.sum_ite_eq, ourTag_mem]

open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.ExactRSCBridge

noncomputable def ftdmTerm (w : ℕ → ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    (∏ p ∈ nativeSourceSupport n, w p (bandDecodedDepth p n n)) * (n : ℂ)^(-s)

theorem ftdmTerm_eq_native (w : ℕ → ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ftdmTerm w s n = nativeDirichletTerm w s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ftdmTerm, nativeDirichletTerm]
  simp only [ftdmTerm, nativeDirichletTerm, ite_eq_right hn, nativeSourceWeight]
  congr 1
  exact Finset.prod_congr rfl fun p hp =>
    congrArg (w p) ((ftdm_band_decoded_rsc_eq_canonical (Nat.pos_of_ne_zero hn)).2 p hp)

theorem ftdmFamily_eq_kernel (tag : ExactSpecies14) (w : ℕ → ℕ → ℂ) (s : ℂ) :
    (∑' n : ℕ, if classify5Tuple (bandDecodedIndexedRSC5 n) = tag then ftdmTerm w s n else 0) =
    ∑' n : ℕ, if exactSpeciesOf n = tag then nativeDirichletTerm w s n else 0 := by
  apply tsum_congr
  intro n
  rw [ftdmTerm_eq_native]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [nativeDirichletTerm]
  rw [(ftdm_band_decoded_rsc_eq_canonical (Nat.pos_of_ne_zero hn)).1]
  rfl

theorem ftdmFamilies_recover_zeta {s : ℂ} (hs : 1 < s.re) :
    (∑ tag ∈ allTags, ∑' n : ℕ,
      if classify5Tuple (bandDecodedIndexedRSC5 n) = tag then ftdmTerm (fun _ _ => 1) s n else 0) =
      riemannZeta s := by
  simp_rw [ftdmFamily_eq_kernel]
  exact (kernelFourteenSeries hs (fun _ _ => by simp)).trans (constantWeight_eq_riemannZeta hs)

#print axioms nativeSourceSupport_factorSupport
#print axioms primeEX_eq_factorDepth
#print axioms nativeDirichlet_hasEulerProduct
#print axioms constantWeight_eq_riemannZeta
#print axioms kernelFourteenSeries
#print axioms ftdmTerm_eq_native
#print axioms ftdmFamily_eq_kernel
#print axioms ftdmFamilies_recover_zeta
end InventoryPilot
```

</details>
