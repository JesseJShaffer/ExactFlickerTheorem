# Stage 12 Specsheet — Carrier-Preserving Signed Integer, `!0` OMC, P-ven, Gaussian-Integer, Negative PseudoPrime & `v1.13.1` Spine/GRH Extension (`17` Modules: `#129`–`#145`, `v1.13.1`)

- **Status:** **VERIFIED GREEN (`v1.13.0` — `G0`–`G7b` + Addendum `v1.3` `G0b`, `G8`–`G10`)** — `12` pure-discrete signed-integer, P-ven, Gaussian-integer & Negative PseudoPrime modules (`#129`–`#140`, `100%` $\mathbb{N}/\mathbb{Z}/\mathbb{Z}[i]$, `0` $\mathbb{R}/\mathbb{C}$ imports), `1` strictly quarantined Stage 10 spectral-isomorphism leaf (`#141` `RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge`, opt-in `RiemannHypothesisComplexBridge`, never in `defaultTargets`), plus backward-compatible upgrades to `#015`, `#085`, `#119`, and opt-in `RiemannHypothesisResearch` (`SignedClockToThetaAbsorberBridge.lean`).
- **Extension Role:** Connects the pure-$\mathbb{N}$ Exact Flicker backbone across the **4-Tier Ring Tower** $\mathbb{N} \hookrightarrow \mathbb{Z} \hookrightarrow \mathrm{GaussInt}\,(\mathbb{Z}[i]) \hookrightarrow \mathbb{C}$, adding **`i`-complexity-aware Gaussian FTDM & Burau negative-square energy** (`#133`), **`!0`-anchored coordinate grid reflection & polarized negative-square modulo confinement** (`#135`), **signed OMC `defect = (-c) mod q` & 4-beat `GaussInt` unit-circle rotor** (`#136`), **signed P-ven ($d$-ven) crosswalks + mandatory `i`-cofactor in `S`** (`#137`–`#138`), and **Addendum `v1.3` Negative PseudoPrimes, Forced `GaussCanonicalRSC` Imaginary Square-Roots (`S = ±iT`), Twin-Prime `6k + 5` / Goldbach 6-of-8 Wheel Immunity, & Spectral Critical-Line Isomorphism** (`#139`–`#141`).
- **Quarantine Summary:** `12 / 12` Main-Backbone Extension Modules Pure Discrete $\mathbb{N}/\mathbb{Z}/\mathbb{Z}[i]$ (`#129`–`#140`, `quarantined_rc: false`) + `1` Strictly Quarantined Stage 10 `ComplexBridge` Leaf (`#141`, `quarantined_rc: true`, never in `defaultTargets`). Zero existing indices (`#001`–`#128`) are renumbered.
- **Python Gates `G0` (`v1.2`) & `G0b` (`v1.3`) Pre-Audits:** [verify_signed_kernel_extension.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/verify_signed_kernel_extension.py) → [audit_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/audit_receipt.json) (`6 / 6` PASS) & [verify_negative_pseudoprime_rsc_v1_3.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/verify_negative_pseudoprime_rsc_v1_3.py) → [audit_receipt_v1_3.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/audit_receipt_v1_3.json) (`4 / 4` PASS).

---

## 1. Declaration-Level Module Specifications (`#129`–`#138`)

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
  public import PrimePulseGenerator.PrimeKnowledgeRules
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

---

## `#137` — `ExactSpecies.SignedPvenDefinitions`
- **Live Module:** [SignedPvenDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedPvenDefinitions.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; Signed P-vens & Mandatory i-Cofactor in S)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.SignedModularSignatures
  public import ExactSpecies.PvenDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.SignedPvenDefinitions

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  inductive SignedPvenStrikeClass : Type
    | bangZeroAbsorber | unitHyperplane | offRayNonMultiple
    | signedPrimeSeed | preOnsetRedundant | candidateTailHit
    deriving DecidableEq, Repr

  def classifySignedPvenStrikeExec (d : ℕ) (x : ℤ) : SignedPvenStrikeClass
  def inSignedPvenComp (d : ℕ) (x : ℤ) : Prop
  def inPosPvenComp (d : ℕ) (x : ℤ) : Prop
  def inNegPvenComp (d : ℕ) (x : ℤ) : Prop

  theorem inSignedPvenComp_neg_iff (d : ℕ) (x : ℤ) :
      inSignedPvenComp d (-x) ↔ inSignedPvenComp d x
  theorem inPosPvenComp_iff_neg_inNegPvenComp (d : ℕ) (x : ℤ) :
      inPosPvenComp d x ↔ inNegPvenComp d (-x)
  theorem signedPvenComp_disjoint {d1 d2 : ℕ} (hne : d1 ≠ d2) (x : ℤ) :
      inSignedPvenComp d1 x → inSignedPvenComp d2 x → False
  theorem zero_not_inSignedPvenComp (d : ℕ) : ¬ inSignedPvenComp d 0
  theorem sq_le_natAbs_of_inSignedPvenComp {d : ℕ} {x : ℤ} (hx : inSignedPvenComp d x) :
      d * d ≤ x.natAbs
  theorem preOnset_owned_by_smaller_pven {d : ℕ} (hd : Nat.Prime d) (Z : ℤ)
      (hZ_ge : 2 ≤ Z.natAbs) (hZ_lt : Z.natAbs < d) :
      let x : ℤ := (d : ℤ) * Z
      let r : ℕ := Z.natAbs.minFac
      Nat.Prime r ∧ r < d ∧ inSignedPvenComp r x
  theorem neg_rsc_square_contributor_forces_imag_S_cofactor {R S C : ℕ}
      (hR : 1 ≤ R) (hS : 1 ≤ S) (hC : 1 ≤ C) :
      (∀ S_Z : ℤ, (R : ℤ) * S_Z ^ 2 * (C : ℤ) ^ 3 ≠ -((R * S ^ 2 * C ^ 3 : ℕ) : ℤ)) ∧
      (∀ S_G : Topologies.Domains.SignedIntegerDomains.GaussInt,
        (⟨(R : ℤ), 0⟩ : Topologies.Domains.SignedIntegerDomains.GaussInt) * S_G ^ 2 *
          (⟨(C : ℤ), 0⟩ : Topologies.Domains.SignedIntegerDomains.GaussInt) ^ 3 =
          ⟨-((R * S ^ 2 * C ^ 3 : ℕ) : ℤ), 0⟩ →
        S_G.re = 0 ∧ S_G.im.natAbs = S) ∧
      ((⟨(R : ℤ), 0⟩ : Topologies.Domains.SignedIntegerDomains.GaussInt) *
        (Topologies.Domains.SignedIntegerDomains.gaussI * ⟨(S : ℤ), 0⟩) ^ 2 *
        (⟨(C : ℤ), 0⟩ : Topologies.Domains.SignedIntegerDomains.GaussInt) ^ 3 =
        ⟨-((R * S ^ 2 * C ^ 3 : ℕ) : ℤ), 0⟩) ∧
      ((-(C : ℤ)) ^ 3 = -((C ^ 3 : ℕ) : ℤ))
  ```

---

## `#138` — `Operations.OMC.SignedPvenFTDMBridge`
- **Live Module:** [SignedPvenFTDMBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/SignedPvenFTDMBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; Mod-30 Base P-vens, Sync/Desync Fold, BP1/BP2 Ledger & Rotor)`
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.SignedPvenDefinitions
  public import Operations.OMC.SignedOMC5iBER_Arithmetic

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.SignedPvenFTDMBridge

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  inductive Mod30BasePvenSlot : Type
    | twoVenSlot | threeVenSlot | fiveVenSlot | openWheelSlot
    deriving DecidableEq, Repr

  def classifyMod30SlotExec (r : ℕ) : Mod30BasePvenSlot

  structure DualBandpassPvenLedger where
    carrierCard       : ℕ
    bangZeroCount     : ℕ
    unitCount         : ℕ
    survivorPrimeCard : ℕ
    bp1OwnedCard      : ℕ
    bp2TrueTailCard   : ℕ
    h_conservation    :
      bangZeroCount + unitCount + survivorPrimeCard + bp1OwnedCard + bp2TrueTailCard = carrierCard

  theorem base_pven_div_iff_omc_defect_div {A d r : ℕ} (hdA : d ∣ A) (hr_le : r ≤ A) :
      d ∣ r ↔ d ∣ (A - r)
  theorem mod30_slot_bangZero_defect_invariant {r : ℕ} (hr : r < 30) :
      classifyMod30SlotExec ((30 - r) % 30) = classifyMod30SlotExec r
  theorem signed_omc_sync_iff_dvd_target (E x : ℤ) (d : ℕ) (hdx : (d : ℤ) ∣ x) :
      (d : ℤ) ∣ Operations.OMC.SignedOMC5iBER_Arithmetic.signedOMCComplement E x ↔ (d : ℤ) ∣ E
  theorem unitCircleRotor_halfTurn_switches_pven_rays (d : ℕ) (x : ℤ) :
      (ExactSpecies.SignedPvenDefinitions.inPosPvenComp d x ↔
        ExactSpecies.SignedPvenDefinitions.inNegPvenComp d
          (Operations.OMC.SignedOMC5iBER_Arithmetic.unitCircleRotor 2 * ⟨x, 0⟩).re) ∧
      (ExactSpecies.SignedPvenDefinitions.inNegPvenComp d (-x) ↔
        ExactSpecies.SignedPvenDefinitions.inPosPvenComp d
          (Operations.OMC.SignedOMC5iBER_Arithmetic.unitCircleRotor 2 * ⟨-x, 0⟩).re)
  theorem unitCircleRotor_quarterTurn_supplies_neg_rsc_S_cofactor {R S C : ℕ}
      (hR : 1 ≤ R) (hS : 1 ≤ S) (hC : 1 ≤ C) :
      let S_G := Operations.OMC.SignedOMC5iBER_Arithmetic.unitCircleRotor 1 * ⟨(S : ℤ), 0⟩
      S_G.re = 0 ∧ S_G.im = (S : ℤ) ∧
      (⟨(R : ℤ), 0⟩ : Topologies.Domains.SignedIntegerDomains.GaussInt) * S_G ^ 2 *
        (⟨(C : ℤ), 0⟩ : Topologies.Domains.SignedIntegerDomains.GaussInt) ^ 3 =
        ⟨-((R * S ^ 2 * C ^ 3 : ℕ) : ℤ), 0⟩
  ```

---

## `#139` — `ExactSpecies.SignedPseudoRSC_AbsorberBridge`
- **Live Module:** [SignedPseudoRSC_AbsorberBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedPseudoRSC_AbsorberBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; GaussCanonicalRSC Forced Imaginary S = ±iT & χ_4 Dipole Restoration)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.SignedCoordinateGridTopology
  public import ExactSpecies.PseudoRSC_canonicalDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  inductive SignedPseudoSquarePolarity : Type
    | realPosPS_SQ | imagNegPS_SQ
    deriving DecidableEq, Repr

  structure GaussCanonicalRSC where
    rSpine : Int
    sAmp   : Topologies.Domains.SignedIntegerDomains.GaussInt
    cPhase : Int
    deriving DecidableEq, Repr

  def evalGaussRSC (g : GaussCanonicalRSC) : Topologies.Domains.SignedIntegerDomains.GaussInt
  def mkNegPseudoPrimeRSC (T : Nat) (orientPos : Bool) : GaussCanonicalRSC

  theorem no_real_int_pure_square_for_neg_pseudoprime (T : Nat) (hT : 1 <= T) (S : Int) :
      Ne ((1 : Int) * (S * S) * 1) (-((T * T : Nat) : Int))
  theorem neg_pseudosquare_forces_pure_imag_sAmp (g : GaussCanonicalRSC) (T : Nat)
      (hT : 1 <= T) (hR : g.rSpine = 1) (hC : g.cPhase = 1) :
      evalGaussRSC g = Topologies.Domains.SignedIntegerDomains.GaussInt.mk (-((T * T : Nat) : Int)) 0 <->
        (g.sAmp.re = 0 /\ g.sAmp.im * g.sAmp.im = ((T * T : Nat) : Int))
  theorem mkNegPseudoPrimeRSC_eval (T : Nat) (orientPos : Bool) :
      evalGaussRSC (mkNegPseudoPrimeRSC T orientPos) =
        Topologies.Domains.SignedIntegerDomains.GaussInt.mk (-((T * T : Nat) : Int)) 0
  theorem neg_pseudosquare_poly_no_int_root (T : Nat) (hT : 1 <= T) (X : Int) :
      Ne (X * X - (-((T * T : Nat) : Int))) 0
  theorem neg_int_not_same_sign_product {x u v : Int} (hx : x < 0) (h_fac : u * v = x) :
      Not ((0 < u /\ 0 < v) \/ (u < 0 /\ v < 0))
  theorem neg_pseudosquare_restores_chi4_minus_one (k : Nat) :
      Topologies.Domains.SignedIntegerDomains.chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = -1 /\
      Topologies.Domains.SignedIntegerDomains.chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) = 1 /\
      Topologies.Domains.SignedIntegerDomains.chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) +
        Topologies.Domains.SignedIntegerDomains.chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = 0
  theorem rough_pseudosquare_mod12_rail_split (T : Nat)
      (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) :
      (((T * T : Nat) : Int)) % 12 = 1 /\ (-((T * T : Nat) : Int)) % 12 = 11
  ```

---

## `#140` — `Operations.OMC.NegativePseudoPrimeParityBridge`
- **Live Module:** [NegativePseudoPrimeParityBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/NegativePseudoPrimeParityBridge.lean)
- **Quarantine Status:** `Main Discrete Backbone (quarantined_rc: false; 0 ℝ/ℂ imports; Twin-Prime 6k+5 Immunity & Goldbach OMC 6-of-8 Wheel Guard)`
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
  public import Operations.OMC.SignedPvenFTDMBridge
  public import Operations.OvercomingSelbergParity

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge

  @[expose] public section
  ```
- **Exported Definitions & Theorems:**
  ```lean
  def mod30WheelLanes : Finset Int
  def omcUpperSqStruckLanes (E : Int) : Finset Int

  theorem pos_six_k_add_five_not_sq (k T : Nat) : Ne (6 * k + 5) (T * T)
  theorem neg_rough_pseudosquare_mod_six_eq_five (T : Nat)
      (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) : (-((T * T : Nat) : Int)) % 6 = 5
  theorem omc_upper_pseudosquare_confined_to_two_mod30_lanes (E : Int) (T : Nat)
      (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) (h5 : Ne (T % 5) 0) :
      Operations.OMC.SignedOMC5iBER_Arithmetic.signedOMCComplement E ((T * T : Nat) : Int) % 30 = (E + 11) % 30 \/
      Operations.OMC.SignedOMC5iBER_Arithmetic.signedOMCComplement E ((T * T : Nat) : Int) % 30 = (E + 29) % 30
  theorem mod30_wheel_at_least_six_sqa_immune_lanes (E : Int) :
      mod30WheelLanes.card = 8 /\
      (omcUpperSqStruckLanes E).card <= 2 /\
      6 <= (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card /\
      (forall r : Int, Membership.mem (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)) r ->
        forall T : Nat, Ne (T % 2) 0 -> Ne (T % 3) 0 -> Ne (T % 5) 0 ->
          Ne (Operations.OMC.SignedOMC5iBER_Arithmetic.signedOMCComplement E ((T * T : Nat) : Int) % 30) r)
  ```

---

## `#141` — `RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge` (QUARANTINED)
- **Live Module:** [NegativePseudoPrimeSpectralBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/NegativePseudoPrimeSpectralBridge.lean)
- **Quarantine Status:** `Opt-In Stage 10 ComplexBridge QUARANTINED (quarantined_rc: true; NEVER in defaultTargets)`
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
  public import Topologies.ComplexExtensionTopology
  public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge

  @[expose] public section
  ```
- **Exported Theorems:**
  ```lean
  theorem gaussIntToComplex_mkNegPseudoPrimeRSC (T : Nat) (orientPos : Bool) :
      Topologies.ComplexExtensionTopology.gaussIntToComplex
        (ExactSpecies.SignedPseudoRSC_AbsorberBridge.evalGaussRSC
          (ExactSpecies.SignedPseudoRSC_AbsorberBridge.mkNegPseudoPrimeRSC T orientPos)) =
        -((T * T : Nat) : Complex)
  theorem spectral_absorber_neg_real_iff_pure_imag_root (z : Complex) :
      ((z * z).im = 0 /\ (z * z).re < 0) <-> (z.re = 0 /\ Ne z.im 0)
  theorem spectralAbsorberA_critical_line_isomorphism (z : Complex) :
      ((RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber.spectralAbsorberA z).im = 0 /\
        (1 / 4 : Real) < (RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber.spectralAbsorberA z).re) <->
        (z.re = 0 /\ Ne z.im 0)
  ```

---

## `#142` — `TwinPrimes.TwinLowerRailSquareImmunityWeld` (`v1.13.1`, Gate `S9`)
- **Live Module:** [TwinLowerRailSquareImmunityWeld.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinLowerRailSquareImmunityWeld.lean)
- **Quarantine Status:** `Stage 9 TwinPrimes Pure Discrete (quarantined_rc: false; 0 ℝ/ℂ imports; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import Operations.OMC.NegativePseudoPrimeParityBridge
  public import Operations.OMC.SignedPvenFTDMBridge
  public import TwinPrimes.TwinMod24ParityExclusion

  set_option autoImplicit false

  namespace ExactFlickerTheorem.TwinPrimes.TwinLowerRailSquareImmunityWeld

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  structure TwinLowerRailAsymmetricLedger
  theorem lower_twin_rail_composite_strictly_distinct_factor_pven (k : Nat) (h_comp : Not (Nat.Prime (6 * k + 5)))
  theorem twin_bracket_asymmetric_sqa_ledger (L : Operations.OMC.SignedPvenFTDMBridge.DualBandpassPvenLedger)
  ```

---

## `#143` — `LegendreClosure.LegendreWaveSumAndPvenFreeWindow` (`v1.13.1`, Gate `S11`)
- **Live Module:** [LegendreWaveSumAndPvenFreeWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean)
- **Quarantine Status:** `Opt-In Stage 11 LegendreClosure Pure Discrete (quarantined_rc: false; 0 ℝ/ℂ imports; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.SquareOnsetWaveSumBridge
  public import ExactSpecies.SignedPvenDefinitions
  public import Operations.OMC.SignedPvenFTDMBridge
  public import LegendreClosure.LegendreSingleSquareShellCapstone

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  theorem legendre_bracket_sq_step_eq_two_n_add_one (n : Nat) : (n + 1) * (n + 1) = n * n + (2 * n + 1)
  theorem legendre_open_window_zero_squares (n T : Nat) : Not (n * n < T * T /\ T * T < (n + 1) * (n + 1))
  theorem legendre_composite_owned_by_pven_le_n {n m : Nat}
  theorem legendre_shell_bp1_survivor_prime_or_bp2_distinct_pven
  ```

---

## `#144` — `RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber` (`v1.13.1`, Gate `GRH-1`, QUARANTINED)
- **Live Module:** [GeneralizedDirichletThetaAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/GeneralizedDirichletThetaAbsorber.lean)
- **Quarantine Status:** `Opt-In Stage 10 ComplexBridge QUARANTINED (quarantined_rc: true; NEVER in defaultTargets; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.ComplexExtensionTopology
  public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  structure PrimitiveDirichletCarrier
  theorem odd_dirichlet_naive_pair_eq_zero
  theorem odd_dirichlet_signed_root_pair_reinforces
  theorem bilateral_completed_pair_even_of_unit_root_number
  theorem bilateral_completed_pair_zero_iff
  ```

---

## `#145` — `RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge` (`v1.13.1`, Gate `GRH-2`, QUARANTINED)
- **Live Module:** [GRHSiegelZeroAndQuadrupoleBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/GRHSiegelZeroAndQuadrupoleBridge.lean)
- **Quarantine Status:** `Opt-In Stage 10 ComplexBridge QUARANTINED (quarantined_rc: true; NEVER in defaultTargets; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  theorem grh_absorber_three_regime_classification (z : Complex)
  theorem siegel_candidate_maps_to_open_quarter_interval (u : Real)
  theorem siegel_positive_absorber_mellin_term_pos (A_re halfLogT : Real)
  theorem grh_bilateral_zero_excluded_of_strict_spine_margin
  ```

---

## `#146` — `ExactSpecies.NativeOmegaV4_QuarterTurnRotor` (`v1.14.0`, Native Omega SpecSheet 4.0 P2/P3)
- **Live Module:** [NativeOmegaV4_QuarterTurnRotor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean)
- **Quarantine Status:** `Pure Discrete Nat/Int/GaussInt (quarantined_rc: false; 0 Real/Complex imports; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.SignedIntegerDomains
  public import Topologies.SignedModularSignatures
  public import ExactSpecies.RSC_canonicalDefinitions
  public import ExactSpecies.PseudoExactSpeciesDefinitions
  public import ExactSpecies.SixRail_EvenSpecies
  public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
  public import ExactSpecies.SignedPvenDefinitions

  set_option autoImplicit false

  namespace ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  def omega5UP (n : Nat) : Nat
  def bigOmega5UP (n : Nat) : Nat
  def signedOmega5UP (x : Int) : Nat
  def signedBigOmega5UP (x : Int) : Nat
  inductive OmegaQuarterPhase : Type
  inductive NegGridRealizability : Type
  def omegaQuarterTurnRotor (bigOmegaVal : Nat) : GaussInt
  def triadicIndexedRotor (k squareBlockDepth l : Nat) : GaussInt
  structure IndexedRSCV4
  structure SignedNativeOmegaV4View
  inductive SignedDecomposerResult : Type
  structure CrosswalkAdaptersV4
  theorem bigOmega5UP_mul
  theorem omegaQuarterTurnRotor_add
  theorem omegaQuarterTurnRotor_mul_mag
  theorem omegaQuarterTurnRotor_eq_triadicIndexedRotor
  theorem omegaQuarterTurnRotor_normSq_eq_one
  theorem omegaQuarterTurnRotor_period_four
  theorem omegaQuarterTurnRotor_sq_eq_liouville_and_mod4
  theorem neg_grid_homogeneous_iff_odd_bigOmega
  theorem neg_semiprime_quotient_exits_neg_grid
  theorem pos_p_sq_against_neg_prime_forces_imag_S
  theorem ownerCofactor_rotor_inverse_turn
  theorem gaussCanonicalRSC_neg_ps_sq_and_v4_fixtures
  ```

---

## `#147` — `Operations.OMC.NativeOmegaV4_OSPBridge` (`v1.14.0`, Native Omega SpecSheet 4.0 P4)
- **Live Module:** [NativeOmegaV4_OSPBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/NativeOmegaV4_OSPBridge.lean)
- **Quarantine Status:** `Pure Discrete Nat/Int/GaussInt (quarantined_rc: false; 0 Real/Complex imports; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  public import Operations.OMC.NegativePseudoPrimeParityBridge
  public import Operations.OvercomingSelbergParity

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  theorem rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd
  theorem rotor_p2_and_sqa_eq_neg_one_real_vs_depth4
  theorem screened_cube_frontier_prime_iff_rotor_im_one
  theorem rough_lower_bound_pow_bigOmega
  theorem signedPvenExactExec_owned_iff_inSignedPvenComp_v4
  theorem omc_wheel_three_tier_sq_immunity_and_e66_note
  theorem localAnchorFreqExact_primorial_factorial_squarorial
  ```

---

## `#148` — `RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge` (`v1.14.0`, Native Omega SpecSheet 4.0 P5, QUARANTINED)
- **Live Module:** [NativeOmegaV4_QuarterTurnEulerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/NativeOmegaV4_QuarterTurnEulerBridge.lean)
- **Quarantine Status:** `Opt-In Stage 10 ComplexBridge QUARANTINED (quarantined_rc: true; NEVER in defaultTargets; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  public import Topologies.ComplexExtensionTopology
  public import RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  theorem gaussIntToComplex_omegaQuarterTurnRotor
  theorem complex_quarter_turn_completely_multiplicative
  theorem quarter_turn_euler_factor_identity
  theorem bisected_anchor_dft_orthogonality
  theorem native_omega_v4_grh_bilateral_bridge
  ```

---

## `#149` — `TwinPrimes.SignedPolignacTwinBridge` (`v1.14.1`, Stage 9 Post-`!0` Signed Polignac & Twin-Prime Bridge)
- **Live Module:** [SignedPolignacTwinBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/SignedPolignacTwinBridge.lean)
- **Quarantine Status:** `Pure Discrete Nat/Int (quarantined_rc: false; 0 Real/Complex imports; Pure ASCII)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.SignedModularSignatures
  public import ExactSpecies.SignedPvenDefinitions
  public import Operations.OMC.SignedPvenFTDMBridge
  public import Operations.OMC.NegativePseudoPrimeParityBridge
  public import TwinPrimes.TwinLowerRailSquareImmunityWeld

  set_option autoImplicit false

  namespace ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  def IsSignedOMCTargetPair (E : Int) (p_1 : Nat) : Prop
  def postBangZeroNegSqStruckLanes (E : Int) : Finset Int
  theorem signedOMCTargetPair_trichotomy_across_bangZero
  theorem signedOMCTargetPair_two_postBangZero_eq_twinPrime
  theorem postBangZero_neg_pseudoprime_mod30_struck_lanes
  theorem postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two
  theorem twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync
  ```

---

## `#150` — `Topologies.EuclideanFractionSignatures` (`v1.15.0`, Stage 1 Scale-Preserving Euclidean & Mixed-Radix Fraction Signatures)
- **Live Module:** [EuclideanFractionSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/EuclideanFractionSignatures.lean)
- **Quarantine Status:** `Stage 1 Topologies Pure Discrete (quarantined_rc: false; 0 Real/Complex imports)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Topologies.ModularSignatures
  public import Topologies.SignedModularSignatures
  public import Mathlib.Data.Rat.Defs

  set_option autoImplicit false

  namespace ExactFlickerTheorem.Topologies.EuclideanFractionSignatures

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  structure FractionPair
  structure EuclideanQRStep
  structure NatQRStep
  structure ConvergentMatrix
  structure EuclideanFractionSignature
  structure AnchorSeq
  structure MixedRadixPlace
  structure MixedRadixFractionSignature
  structure RationalPincer
  structure DualFractionBundle
  inductive FractionViewMode
  inductive FractionViewResult
  def factorialAnchor : AnchorSeq
  def radixAnchor (B : Nat) (hB : 1 <= B) : AnchorSeq
  def signedQRPairExec (u : Int) (v : Nat) : EuclideanQRStep
  def euclideanNatTailExec (a b : Nat) (hb : 0 < b) : List NatQRStep * Nat
  def euclideanNatTailFuelExec : Nat -> Nat -> Nat -> List NatQRStep * Nat
  def euclideanFractionSigExec (x : FractionPair) : EuclideanFractionSignature
  def euclideanFractionSigFuelExec (x : FractionPair) : EuclideanFractionSignature
  def mixedRadixPlaceExec (A : AnchorSeq) (x : FractionPair) : Nat -> MixedRadixPlace
  def kempnerDepthExec (v : Nat) : Nat
  def convergentPincerOf
  def fractionViewExec : FractionViewMode -> FractionPair -> FractionViewResult
  def dualFractionBundleExec (A : AnchorSeq) (depth : Nat) (x : FractionPair) : DualFractionBundle
  theorem ef01_signedQRPair_spec
  theorem ef02_euclidean_scaleGcd_eq_gcd
  theorem ef03_euclidean_steps_nonempty_and_zero_tail
  theorem ef04_euclidean_tail_quot_pos
  theorem ef05_euclidean_unreduced_roundtrip
  theorem ef06_convergent_unimodular_det
  theorem ef07_convergent_terminal_scale_preservation
  theorem ef08_convergent_terminal_coprime
  theorem ef09_mediant_strict_between
  theorem ef10_mixedRadix_digit_bound
  theorem ef11_mixedRadix_fd1_rem_eq_scaled_mod
  theorem ef12_mixedRadix_fd2_exact_identity
  theorem ef13_mixedRadix_fd3_eq_signedQR
  theorem ef14_mixedRadix_zero_rem_exact_rat
  theorem ef15_bridge_scale_cleared_identity
  theorem ef16_bridge_gcd_divides_rem
  theorem ef17_bridge_reduced_rem_equiv
  theorem ef18_anchor_terminates_iff_dvd
  theorem ef19_factorial_always_terminates_at_kempner
  theorem ef20_anchor_power_obstruction
  theorem ef21_reciprocal_pair_readout
  theorem ef22_reciprocal_pair_kempner_ceiling
  theorem ef23_convergent_alternating_pincer_width
  theorem ef24_quadratic_residual_invariance
  theorem ef25_factorial_tail_pincer
  theorem ef26_euclideanNatTail_fuel_eq_wf
  theorem ef26b_euclideanFractionSig_fuel_eq_wf
  theorem ef27_fractionView_euclidean_modes_eq
  theorem ef28_factorial_fd_specialization
  ```

---

## `#151` — `FlickerWaveform.EuclideanAnchorBridge` (`v1.15.1`, Stage 4 Euclidean Primorial / K-orial / Squareorial / Cuborial Anchor & Lighthouse Bridge)
- **Live Module:** [EuclideanAnchorBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/EuclideanAnchorBridge.lean)
- **Quarantine Status:** `Stage 4 FlickerWaveform Pure Discrete (quarantined_rc: false; 0 Real/Complex imports)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.EuclideanFractionSignatures
  public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
  public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection

  set_option autoImplicit false

  namespace ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  def nativePrimeAt (j : Nat) : Nat
  def korialAnchorOf
  def primorialAnchorOf
  def korialAnchor (k : Nat) : Topologies.EuclideanFractionSignatures.AnchorSeq
  def primorialAnchor : Topologies.EuclideanFractionSignatures.AnchorSeq
  def squareorialAnchor : Topologies.EuclideanFractionSignatures.AnchorSeq
  def cuborialAnchor : Topologies.EuclideanFractionSignatures.AnchorSeq
  theorem nativePrimeAt_prime
  theorem nativePrimeAt_strictMono
  theorem fp_ef01_primorialAnchor_prod_step
  theorem fp_ef02_korial_prod_eq_primorial_pow
  theorem fp_ef03_korial_power_obstruction
  theorem fp_ef04_korial_power_free_termination
  theorem fp_ef05_nextPrime_termination_gate
  theorem fp_ef06_primorial_dvd_factorial_and_kempner_dom
  theorem fp_ef07_primorial_fd_specialization
  theorem sc_ef01_squareorial_cuborial_prod_steps
  theorem sc_ef02_squareorial_cuborial_pow_identities
  theorem sc_ef03_squareorial_termination_laws
  theorem sc_ef04_cuborial_termination_laws
  theorem sc_ef05_squareorial_cuborial_nextPrime_gates
  theorem sc_ef06_korial_monotone_termination
  theorem sc_ef07_anchor_prod_eq_stage_and_lighthouses
  def lcmAnchorNat : Nat -> Nat
  def lcmAnchorStep : Nat -> Nat
  def lcmAnchorSeq : Topologies.EuclideanFractionSignatures.AnchorSeq
  theorem lcmAnchorNat_pos
  theorem lcmAnchorNat_dvd_succ
  theorem lcmAnchorStep_pos
  theorem lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm
  theorem lcm_ef02_divisibility_hierarchy_and_termination_sandwich
  ```

---

## `#152` — `RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge` (`v1.15.2`, Stage 10 Quarantined Hurwitz–Mellin Absorber Bridge)
- **Live Module:** [DirichletMellinAbsorberBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/DirichletMellinAbsorberBridge.lean)
- **Quarantine Status:** `Stage 10 QUARANTINED ComplexBridge (quarantined_rc: true; split from #123 so 152/152 canonical modules < 900L)`
- **Exact Module Header:**
  ```lean
  module

  public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

  set_option autoImplicit false

  namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge

  @[expose] public section
  ```
- **Exported Declarations:**
  ```lean
  theorem completedCharAbsorber_even_eq_completedLFunction_bridge
  theorem completedCharAbsorber_odd_eq_completedLFunction_bridge
  ```
