# Stage 12 Specsheet — Carrier-Preserving Signed Integer & Gaussian-Integer Extension (`8` Pure-Discrete Modules: `#129`–`#136`, `v1.11.0`)

- **Status:** **VERIFIED GREEN (`v1.11.0` + `!0` Addendum `v1.1`)** — all `8` pure-discrete signed-integer & Gaussian-integer modules (`#129`–`#136`, `100%` $\mathbb{N}/\mathbb{Z}/\mathbb{Z}[i]$, `0` $\mathbb{R}/\mathbb{C}$ imports), plus backward-compatible upgrades to `#015` (`Topologies.ComplexExtensionTopology`, quarantined), `#085` (`Operations.ReciprocityRules.ComplexReciprocalRules`, quarantined `!0` Circle Switch & Signed Hilbert-90 Grid Switch), `#119` (`RiemannHypothesis.SingleSourceFlickerAndGaussBurau`, discrete deduplication), and the opt-in complex research weld [SignedClockToThetaAbsorberBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SignedClockToThetaAbsorberBridge.lean) (`RiemannHypothesisResearch`, never in `defaultTargets`).
- **Extension Role:** Connects the pure-$\mathbb{N}$ Exact Flicker backbone seamlessly across the **4-Tier Ring Tower** $\mathbb{N} \hookrightarrow \mathbb{Z} \hookrightarrow \mathrm{GaussInt}\,(\mathbb{Z}[i]) \hookrightarrow \mathbb{C}$ without breaking the singular Stage-2 prime carrier (`Rule 1`), quotient-preserving `(Q, r)` signatures (`Rule 2` / `GUARD-44`), Primary + PseudoPrime RSC rehydration (`Rule 3`), finite valuation stratum telescopes (`Rule 4`), 4-tier 5iBER square separation (`Rule 5`), or 4-Wall $\mathbb{R}/\mathbb{C}$ Quarantine (`LAW-4`). Includes dedicated **`i`-complexity-aware Gaussian FTDM and Burau negative-square energy operators** (`#133`), **`!0`-anchored coordinate grid reflection & polarized negative-square modulo confinement** (`#135`), and **signed OMC `defect = (-c) mod q` + discrete 4-beat `GaussInt` unit-circle rotor** (`#136`).
- **Quarantine Summary:** `8 / 8` Pure Discrete $\mathbb{N}/\mathbb{Z}/\mathbb{Z}[i]$ (`quarantined_rc: false`). Zero existing indices (`#001`–`#128`) are renumbered; `#129`–`#136` sit in their native Stage 1/2/3/5/7 domain folders and compile inside `defaultTargets` with `0` $\mathbb{R}/\mathbb{C}$ leaks.
- **Python Gate `G0` Pre-Audit:** [verify_signed_kernel_extension.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/verify_signed_kernel_extension.py) & [audit_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/audit_receipt.json) (`passed: true` across all 5 suites).

---

## 1. Declaration-Level Module Specifications (`#129`–`#136`)

---

## `#129` — `Topologies.Domains.SignedIntegerDomains`
- **Live Module:** [SignedIntegerDomains.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/SignedIntegerDomains.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  structure SignedNatPoint where
    sign : ℤ
    mag : ℕ
    deriving DecidableEq, Repr

  def signedNatPointOfInt (x : ℤ) : SignedNatPoint
  def reconstructInt (p : SignedNatPoint) : ℤ
  def negPoint (p : SignedNatPoint) : SignedNatPoint
  def chi4Int (x : ℤ) : ℤ

  structure SignedRootSquareFiber where
    rootMag : ℕ
    q1Sign : ℤ
    q2Sign : ℤ
    hq1 : q1Sign = 1 ∨ q1Sign = -1
    hq2 : q2Sign = 1 ∨ q2Sign = -1
    deriving DecidableEq, Repr

  def signedRootVal (f : SignedRootSquareFiber) : ℤ
  def signedSquarePos (f : SignedRootSquareFiber) : ℤ
  def signedFiberProduct (f : SignedRootSquareFiber) : ℤ
  def canonicalFourStateRootFibers (q : ℕ) : List SignedRootSquareFiber

  structure GaussInt where
    re : ℤ
    im : ℤ
    deriving DecidableEq, Repr

  def gaussZero : GaussInt
  def gaussOne  : GaussInt
  def gaussI    : GaussInt
  def gaussConj (z : GaussInt) : GaussInt
  def gaussNormSq (z : GaussInt) : ℤ

  theorem signedNatPoint_reconstruct (x : ℤ) :
      reconstructInt (signedNatPointOfInt x) = x
  theorem signedNatPoint_mag_eq_natAbs (x : ℤ) :
      (signedNatPointOfInt x).mag = x.natAbs
  theorem signedNatPoint_neg_involutive (x : ℤ) :
      reconstructInt (negPoint (signedNatPointOfInt x)) = -x
  theorem chi4Int_natCast (n : ℕ) :
      chi4Int (n : ℤ) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
  theorem chi4Int_neg (x : ℤ) : chi4Int (-x) = -chi4Int x
  theorem chi4_weighted_root_even_under_q1_flip (n : ℤ) :
      (-n) * chi4Int (-n) = n * chi4Int n
  theorem root_sq_absorbs_q1Sign (f : SignedRootSquareFiber) :
      signedRootVal f * signedRootVal f = ((f.rootMag * f.rootMag : ℕ) : ℤ)
  theorem gaussI_sq : gaussI * gaussI = -1
  theorem gaussI_pow_four : gaussI ^ 4 = 1
  theorem gaussConj_involutive (z : GaussInt) : gaussConj (gaussConj z) = z
  theorem gaussConj_add (a b : GaussInt) : gaussConj (a + b) = gaussConj a + gaussConj b
  theorem gaussConj_mul (a b : GaussInt) : gaussConj (a * b) = gaussConj a * gaussConj b
  theorem gaussNormSq_mul (a b : GaussInt) :
      gaussNormSq (a * b) = gaussNormSq a * gaussNormSq b
  theorem discrete_neg_square_absorber (n : ℕ) :
      (⟨0, (n : ℤ)⟩ : GaussInt) ^ 2 = ⟨-((n * n : ℕ) : ℤ), 0⟩ ∧
      (⟨0, -(n : ℤ)⟩ : GaussInt) ^ 2 = ⟨-((n * n : ℕ) : ℤ), 0⟩
  ```

---

## `#130` — `Topologies.SignedModularSignatures`
- **Live Module:** [SignedModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/SignedModularSignatures.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.ModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.SignedModularSignatures

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  structure SignedQRSignature (F : ℕ) where
    quotient : ℤ
    remainder : ℕ
    deriving DecidableEq, Repr

  def signedQRSignatureOf (x : ℤ) (F : ℕ) : SignedQRSignature F
  def reconstructSignedCoord {F : ℕ} (sig : SignedQRSignature F) : ℤ

  theorem signedQRSignatureOf_nonneg_compat (n F : ℕ) (_hF : 0 < F) :
      (signedQRSignatureOf (n : ℤ) F).quotient = ((n / F : ℕ) : ℤ) ∧
      (signedQRSignatureOf (n : ℤ) F).remainder = n % F ∧
      (signedQRSignatureOf (n : ℤ) F).remainder = (ModularSignatures.FullModularSignature n F).2
  theorem signedQRSignatureOf_rem_lt (x : ℤ) (F : ℕ) (hF : 0 < F) :
      (signedQRSignatureOf x F).remainder < F
  theorem reconstruct_signedQRSignatureOf (x : ℤ) (F : ℕ) (hF : 0 < F) :
      reconstructSignedCoord (signedQRSignatureOf x F) = x
  theorem signed_neg_zero_phase_carry (Q : ℤ) (F : ℕ) (hF : 0 < F) :
      signedQRSignatureOf (-(Q * (F : ℤ))) F = { quotient := -Q, remainder := 0 }
  theorem signed_neg_nonzero_phase_carry (Q : ℤ) (F r : ℕ) (h_pos : 0 < r) (h_lt : r < F) :
      signedQRSignatureOf (-(Q * (F : ℤ) + (r : ℤ))) F =
        { quotient := -Q - 1, remainder := F - r }
  theorem second_clock_projects_to_first_clock (x : ℤ) (p : ℕ) (hp : 0 < p) :
      let sig2 := signedQRSignatureOf x (p * p)
      let sig1 := signedQRSignatureOf x p
      sig2.remainder % p = sig1.remainder ∧
      sig1.quotient = sig2.quotient * (p : ℤ) + ((sig2.remainder / p : ℕ) : ℤ)
  theorem pure_sqa_iff_r2_zero_and_natAbs_q2_eq_one (x : ℤ) (p : ℕ) (hp : 1 < p) :
      x.natAbs = p * p ↔
        (signedQRSignatureOf x (p * p)).remainder = 0 ∧
        (signedQRSignatureOf x (p * p)).quotient.natAbs = 1
  ```

---

## `#131` — `PrimePulseGenerator.SquareOnsetWaveSumBridge`
- **Live Module:** [SquareOnsetWaveSumBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/SquareOnsetWaveSumBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; 0 legacy survivorProductAux)`
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimePulseGeneratorSource
  public import Topologies.PureBaseN

  set_option autoImplicit false

  namespace ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  def intervalSum (A : ℕ) : ℕ → ℕ
  def endpointSumFromTo (A B : ℕ) : ℕ

  theorem intervalSum_eq_sumFromTo (A g : ℕ) :
      intervalSum A g = Topologies.Domains.NaturalNumbers.sumFromTo (fun k => k) A (g + 1)
  theorem diff_sq_eq_two_mul_endpointSumFromTo_sub (A B : ℕ) (h : A ≤ B) :
      B * B - A * A = 2 * endpointSumFromTo A B - (A + B)
  theorem diff_sq_eq_endpoints_add_two_mul_interiorGapSum_step (A d : ℕ) :
      (A + (d + 1)) * (A + (d + 1)) - A * A =
        (A + (A + (d + 1))) + 2 * Topologies.PureBaseN.interiorGapSum A (A + (d + 1)) ∧
      (A + (d + 1)) * (A + (d + 1)) - A * A = Topologies.PureBaseN.trapezoidWaveSum A (A + (d + 1))
  theorem nextPrimeGapNat_pos (primes : List ℕ) (p : ℕ) :
      1 ≤ PrimePulseGeneratorSource.nextPrimeGapNat primes p
  theorem lt_nextPrimeNat (primes : List ℕ) (p : ℕ) :
      p < PrimePulseGeneratorSource.nextPrimeNat primes p
  theorem nextPrime_sq_onset_eq_endpoints_add_interiorGapZeros (primes : List ℕ) (p : ℕ) :
      PrimePulseGeneratorSource.nextPrimeNat primes p * PrimePulseGeneratorSource.nextPrimeNat primes p - p * p =
        (p + PrimePulseGeneratorSource.nextPrimeNat primes p) +
          2 * Topologies.PureBaseN.interiorGapSum p (PrimePulseGeneratorSource.nextPrimeNat primes p) ∧
      PrimePulseGeneratorSource.nextPrimeNat primes p * PrimePulseGeneratorSource.nextPrimeNat primes p - p * p =
        2 * endpointSumFromTo p (PrimePulseGeneratorSource.nextPrimeNat primes p) -
          (p + PrimePulseGeneratorSource.nextPrimeNat primes p) ∧
      PrimePulseGeneratorSource.nextPrimeNat primes p * PrimePulseGeneratorSource.nextPrimeNat primes p - p * p =
        Topologies.PureBaseN.trapezoidWaveSum p (PrimePulseGeneratorSource.nextPrimeNat primes p)
  ```

---

## `#132` — `ExactSpecies.SignedRSC_CarrierBridge`
- **Live Module:** [SignedRSC_CarrierBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedRSC_CarrierBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.SignedModularSignatures
  public import ExactSpecies.ExactSpecies_canonicalDefinitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.SignedRSC_CarrierBridge

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  structure SignedRSCCarrier where
    point : Topologies.Domains.SignedIntegerDomains.SignedNatPoint
    lpfSignature : List ExactSpecies.PrimeEX.DehydratingPrimeEx.CanonicalSourceRow
    rCore : ℕ
    sCore : ℕ
    cCore : ℕ
    indexedRSC : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple
    exactSpecies : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
    pseudoSpecies : ExactSpecies.PseudoExactSpeciesDefinitions.PseudoSpecies9
    deriving DecidableEq, Repr

  def signedRSCCarrierOf (x : ℤ) : SignedRSCCarrier
  def powerStrikeInterval (L U d : ℕ) : Finset ℕ
  def exactValuationInterval (L U p a : ℕ) : Finset ℕ

  theorem signedRSCCarrier_rehydrate_exact {x : ℤ} (hx : x ≠ 0) :
      let c := signedRSCCarrierOf x
      c.point.sign * ((c.rCore * c.sCore ^ 2 * c.cCore ^ 3 : ℕ) : ℤ) = x
  theorem signedRSCCarrier_neg_species_invariant (x : ℤ) :
      (signedRSCCarrierOf (-x)).lpfSignature = (signedRSCCarrierOf x).lpfSignature ∧
      (signedRSCCarrierOf (-x)).rCore = (signedRSCCarrierOf x).rCore ∧
      (signedRSCCarrierOf (-x)).sCore = (signedRSCCarrierOf x).sCore ∧
      (signedRSCCarrierOf (-x)).cCore = (signedRSCCarrierOf x).cCore ∧
      (signedRSCCarrierOf (-x)).indexedRSC = (signedRSCCarrierOf x).indexedRSC ∧
      (signedRSCCarrierOf (-x)).exactSpecies = (signedRSCCarrierOf x).exactSpecies ∧
      (signedRSCCarrierOf (-x)).pseudoSpecies = (signedRSCCarrierOf x).pseudoSpecies
  theorem powerStrikeInterval_card_eq_floor_diff {L U d : ℕ} (hLU : L ≤ U) (hd : 0 < d) :
      (powerStrikeInterval L U d).card = U / d - L / d
  theorem exactValuationInterval_card_eq_floor_difference {L U p a : ℕ}
      (hLU : L ≤ U) (hp : 2 ≤ p) :
      (exactValuationInterval L U p a).card =
        (U / p ^ a - L / p ^ a) - (U / p ^ (a + 1) - L / p ^ (a + 1))
  theorem signed_sqrt_active_owner_valuation_le_one {x : ℤ} {q : ℕ}
      (hx : x ≠ 0) (hq : 2 ≤ q) (hgt : Nat.sqrt x.natAbs < q) :
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x.natAbs q ≤ 1
  theorem signed_odd_three_pow_bigOmega_extinction {x : ℤ} {k : ℕ}
      (hx_odd : x.natAbs % 2 = 1) (hlt : x.natAbs < 3 ^ k) :
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega x.natAbs < k
  ```

---

## `#133` — `FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge`
- **Live Module:** [SignedFTDMGaussBurauBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; i-complexity-aware FTDM & Burau)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.SignedModularSignatures
  public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge

  @[expose] public section
  ```
- **Exported Definitions & Theorems (`i`-Complexity Negative-Square FTDM & Burau):**
  ```lean
  def orthCombWeightInt (m : ℕ) (r r0 : ℤ) : ℤ
  def burauStep {R : Type*} [CommRing R] (t : R) (d : R × R × R) : R × R × R
  def burau4Left {R : Type*} [CommRing R] (t : R) (d : R × R × R × R) : R × R × R × R
  def burau4Right {R : Type*} [CommRing R] (t : R) (d : R × R × R × R) : R × R × R × R
  def chi4BurauParam (p : ℕ) : Topologies.Domains.SignedIntegerDomains.GaussInt
  def gaussFTDMWeight (p : ℕ) (r r0 : ℤ) : Topologies.Domains.SignedIntegerDomains.GaussInt
  def gaussTripleHolomorphicEnergy
      (d : Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt) :
      Topologies.Domains.SignedIntegerDomains.GaussInt
  def gaussTripleHermitianEnergy
      (d : Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt) : ℤ

  theorem orthCombWeightInt_nat_compat (m r r0 : ℕ) :
      orthCombWeightInt m (r : ℤ) (r0 : ℤ) = OrthogonalFrequencyTDMmultiplexor.wOrth m r r0
  theorem orthCombWeightInt_neg_refl (m : ℕ) (r r0 : ℤ) :
      orthCombWeightInt m (-r) (-r0) = orthCombWeightInt m r r0
  theorem burauStep_iter_two {R : Type*} [CommRing R] (t : R) (d : R × R × R) :
      burauStep t (burauStep t d) =
        (d.1 + (1 - t) * d.2.1, t ^ 2 * d.2.1, t * (1 - t) * d.2.1 + d.2.2)
  theorem burauStep_iter_four_eq_id_of_absorber_poly {R : Type*} [CommRing R] {t : R}
      (hpoly : (1 - t) * (1 + t * t) = 0) (ht4 : t ^ 4 = 1) (d : R × R × R) :
      (burauStep t)^[4] d = d
  theorem burau4_yang_baxter {R : Type*} [CommRing R] (t : R) (d : R × R × R × R) :
      burau4Left t (burau4Right t (burau4Left t d)) =
        burau4Right t (burau4Left t (burau4Right t d))
  theorem chi4BurauParam_sq_eq_chi4 {p : ℕ} (hodd : p % 2 = 1) :
      chi4BurauParam p ^ 2 = ⟨Topologies.Domains.SignedIntegerDomains.chi4Int (p : ℤ), 0⟩
  theorem chi4BurauParam_iter_four_eq_id {p : ℕ} (hodd : p % 2 = 1)
      (d : Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt) :
      (burauStep (chi4BurauParam p))^[4] d = d
  theorem burauStep_gaussConj_comm (t : Topologies.Domains.SignedIntegerDomains.GaussInt)
      (d : Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt) :
      let res := burauStep t d
      let conjD := (Topologies.Domains.SignedIntegerDomains.gaussConj d.1,
                    Topologies.Domains.SignedIntegerDomains.gaussConj d.2.1,
                    Topologies.Domains.SignedIntegerDomains.gaussConj d.2.2)
      (Topologies.Domains.SignedIntegerDomains.gaussConj res.1,
       Topologies.Domains.SignedIntegerDomains.gaussConj res.2.1,
       Topologies.Domains.SignedIntegerDomains.gaussConj res.2.2) =
        burauStep (Topologies.Domains.SignedIntegerDomains.gaussConj t) conjD
  theorem inert_prime_step_two_middle_neg {p : ℕ} (hp3 : p % 4 = 3)
      (d : Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt) :
      (burauStep (chi4BurauParam p) (burauStep (chi4BurauParam p) d)).2.1 = -d.2.1
  theorem gaussFTDMWeight_holomorphic_vs_hermitian_energy {p : ℕ} (hodd : p % 2 = 1) (r r0 : ℤ) :
      (gaussFTDMWeight p r r0) ^ 2 =
        ⟨Topologies.Domains.SignedIntegerDomains.chi4Int (p : ℤ) * (orthCombWeightInt p r r0) ^ 2, 0⟩ ∧
      Topologies.Domains.SignedIntegerDomains.gaussNormSq (gaussFTDMWeight p r r0) =
        (orthCombWeightInt p r r0) ^ 2
  theorem gaussFTDMWeight_neg_refl (p : ℕ) (r r0 : ℤ) :
      gaussFTDMWeight p (-r) (-r0) = gaussFTDMWeight p r r0
  theorem gaussBurau_i_energy_absorption
      (d : Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt ×
           Topologies.Domains.SignedIntegerDomains.GaussInt) :
      (gaussTripleHolomorphicEnergy (burauStep Topologies.Domains.SignedIntegerDomains.gaussOne d) -
          gaussTripleHolomorphicEnergy d = ⟨2, 0⟩ * d.2.1 * (d.1 + d.2.1 + d.2.2)) ∧
      (gaussTripleHolomorphicEnergy (burauStep Topologies.Domains.SignedIntegerDomains.gaussI d) -
          gaussTripleHolomorphicEnergy d =
        ⟨2, 0⟩ * d.2.1 * (d.1 - d.2.1 + Topologies.Domains.SignedIntegerDomains.gaussI * d.2.2)) ∧
      (∀ p : ℕ, p % 2 = 1 →
        gaussTripleHolomorphicEnergy ((burauStep (chi4BurauParam p))^[4] d) =
          gaussTripleHolomorphicEnergy d ∧
        gaussTripleHermitianEnergy ((burauStep (chi4BurauParam p))^[4] d) =
          gaussTripleHermitianEnergy d)
  theorem gaussMirror_even_real_and_odd_imag_neg_sq
      (z : Topologies.Domains.SignedIntegerDomains.GaussInt) :
      z + Topologies.Domains.SignedIntegerDomains.gaussConj z = ⟨2 * z.re, 0⟩ ∧
      z - Topologies.Domains.SignedIntegerDomains.gaussConj z = ⟨0, 2 * z.im⟩ ∧
      (z + Topologies.Domains.SignedIntegerDomains.gaussConj z) ^ 2 = ⟨4 * z.re ^ 2, 0⟩ ∧
      (z - Topologies.Domains.SignedIntegerDomains.gaussConj z) ^ 2 = ⟨-(4 * z.im ^ 2), 0⟩
  ```

---

## `#134` — `Operations.MUR.SignedMURReflection`
- **Live Module:** [SignedMURReflection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/SignedMURReflection.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.SignedModularSignatures
  public import Operations.MUR.MURWaveSymmetricSumRules

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.MUR.SignedMURReflection

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  def murReflectInt (M r : ℤ) : ℤ

  theorem murReflectInt_involutive (M x : ℤ) :
      murReflectInt M (murReflectInt M x) = x
  theorem murReflectInt_midpoint_conservation (M r : ℤ) :
      murReflectInt M r + (M + r) = 2 * M
  theorem murReflectInt_nat_window_compat (M r : ℕ) (hr : r ≤ M) :
      murReflectInt (M : ℤ) (r : ℤ) = ((M - r : ℕ) : ℤ)
  theorem murReflectInt_zero_origin (x : ℤ) :
      murReflectInt 0 x = -x
  theorem murReflectInt_origin_signedQR_carry (Q : ℤ) (F r : ℕ) (hF : 0 < F) :
      Topologies.SignedModularSignatures.signedQRSignatureOf (murReflectInt 0 (Q * (F : ℤ))) F =
        { quotient := -Q, remainder := 0 } ∧
      (0 < r → r < F →
        Topologies.SignedModularSignatures.signedQRSignatureOf
            (murReflectInt 0 (Q * (F : ℤ) + (r : ℤ))) F =
          { quotient := -Q - 1, remainder := F - r })
  theorem murReflectInt_dipole_odd_cancellation (M r : ℤ) (m : ℕ) :
      (murReflectInt M r - M) ^ (2 * m + 1) + ((M + r) - M) ^ (2 * m + 1) = 0
  ```

---

## `#135` — `Topologies.SignedCoordinateGridTopology`
- **Live Module:** [SignedCoordinateGridTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/SignedCoordinateGridTopology.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; !0-anchored grid & modulo polarization)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.CoordinateGridTopology
  public import Topologies.SignedModularSignatures

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  structure SignedGridCoord (A : ℕ) where
    t_wave : ℤ
    r_slot : ℕ
    h_valid : (A = 0 ∧ t_wave = 0 ∧ r_slot = 0) ∨ (0 < A ∧ r_slot < A)
    deriving DecidableEq, Repr

  def bangZeroGridCoord (A : ℕ) : SignedGridCoord A
  def toSignedGridCoord (A : ℕ) (x : ℤ) : SignedGridCoord A
  def ofSignedGridCoord {A : ℕ} (c : SignedGridCoord A) : ℤ
  def transportSignedWaveCosetPair (γ j t h : ℤ) : ℤ × ℤ

  theorem toSignedGridCoord_zero_modulus (x : ℤ) :
      toSignedGridCoord 0 x = bangZeroGridCoord 0
  theorem toSignedGridCoord_nonneg_compat {A : ℕ} (hA : 1 ≤ A) (n : ℕ) :
      (toSignedGridCoord A (n : ℤ)).t_wave = ((CoordinateGridTopology.toGridCoord A hA n).t_wave : ℤ) ∧
      (toSignedGridCoord A (n : ℤ)).r_slot = (CoordinateGridTopology.toGridCoord A hA n).r_slot
  theorem ofSignedGridCoord_toSignedGridCoord {A : ℕ} (hA : 1 ≤ A) (x : ℤ) :
      ofSignedGridCoord (toSignedGridCoord A x) = x
  theorem transportSignedWaveCosetPair_invariant (γ j t h : ℤ) :
      let p := transportSignedWaveCosetPair γ j t h
      γ * p.1 + p.2 = γ * j + t
  theorem bangZero_grid_reflection_split {A : ℕ} (hA : 1 ≤ A) (x : ℤ) :
      let c := toSignedGridCoord A x
      let c_neg := toSignedGridCoord A (-x)
      (c.r_slot = 0 → c_neg.t_wave = -c.t_wave ∧ c_neg.r_slot = 0) ∧
      (0 < c.r_slot → c_neg.t_wave = -c.t_wave - 1 ∧ c_neg.r_slot = A - c.r_slot)
  theorem neg_odd_sq_mod_four_eq_three (k : ℕ) :
      (-(((2 * k + 1) * (2 * k + 1) : ℕ) : ℤ)) % 4 = 3
  theorem neg_coprime_six_sq_mod_6_12_24 {m : ℕ} (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) :
      (-((m * m : ℕ) : ℤ)) % 6 = 5 ∧
      (-((m * m : ℕ) : ℤ)) % 12 = 11 ∧
      (-((m * m : ℕ) : ℤ)) % 24 = 23
  theorem neg_coprime_thirty_sq_mod_30_and_120 {m : ℕ}
      (h2 : m % 2 ≠ 0) (h3 : m % 3 ≠ 0) (h5 : m % 5 ≠ 0) :
      ((-((m * m : ℕ) : ℤ)) % 30 = 11 ∨ (-((m * m : ℕ) : ℤ)) % 30 = 29) ∧
      ((-((m * m : ℕ) : ℤ)) % 120 = 71 ∨ (-((m * m : ℕ) : ℤ)) % 120 = 119)
  ```

---

## `#136` — `Operations.OMC.SignedOMC5iBER_Arithmetic`
- **Live Module:** [SignedOMC5iBER_Arithmetic.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/SignedOMC5iBER_Arithmetic.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; !0 OMC defect & GaussInt unit-circle rotor)`
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.OMC5iBER_Definition
  public import Topologies.SignedCoordinateGridTopology
  public import Topologies.Domains.SignedIntegerDomains

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  def signedOMCComplement (E x : ℤ) : ℤ
  def bangZeroOMCComplement (x : ℤ) : ℤ

  structure SignedOMCComplementFiberEntry (q : ℕ) where
    coordVal : ℤ
    qr       : Topologies.SignedModularSignatures.SignedQRSignature q
    defect   : ℕ
    natMag   : ℕ
    deriving DecidableEq, Repr

  def mkSignedOMCFiberEntry (E x : ℤ) (q : ℕ) : SignedOMCComplementFiberEntry q
  def unitCircleRotor (k : ℕ) : Topologies.Domains.SignedIntegerDomains.GaussInt

  theorem signedOMCComplement_involutive (E x : ℤ) :
      signedOMCComplement E (signedOMCComplement E x) = x
  theorem bangZeroOMCComplement_eq_neg (x : ℤ) :
      bangZeroOMCComplement x = -x
  theorem bangZero_omc_remainder_eq_positive_defect (c q : ℕ) (hq : 1 ≤ q) :
      (Topologies.SignedModularSignatures.signedQRSignatureOf (bangZeroOMCComplement (c : ℤ)) q).remainder =
        (q - c % q) % q ∧
      (Topologies.SignedModularSignatures.signedQRSignatureOf (bangZeroOMCComplement (c : ℤ)) q).remainder =
        Operations.ReciprocityRules.ModularComplementRules.omcDefect c q
  theorem signedOMCComplement_emod_eq_add_bangZero (E x : ℤ) (q : ℕ) :
      signedOMCComplement E x % (q : ℤ) =
        (E % (q : ℤ) + bangZeroOMCComplement x % (q : ℤ)) % (q : ℤ)
  theorem unitCircleRotor_period_four (k : ℕ) :
      unitCircleRotor (k + 4) = unitCircleRotor k
  theorem unitCircleRotor_normSq_eq_one (k : ℕ) :
      Topologies.Domains.SignedIntegerDomains.gaussNormSq (unitCircleRotor k) = 1
  theorem unitCircleRotor_quarterTurn_to_bangZero_imag (x : ℤ) :
      unitCircleRotor 1 * ⟨x, 0⟩ = ⟨0, x⟩ ∧
      (unitCircleRotor 1 * ⟨x, 0⟩) ^ 2 = ⟨-(x * x), 0⟩
  theorem unitCircleRotor_halfTurn_switches_bangZero_omc (x : ℤ) :
      unitCircleRotor 2 * ⟨x, 0⟩ = ⟨bangZeroOMCComplement x, 0⟩ ∧
      unitCircleRotor 2 * ⟨bangZeroOMCComplement x, 0⟩ = ⟨x, 0⟩
  ```
