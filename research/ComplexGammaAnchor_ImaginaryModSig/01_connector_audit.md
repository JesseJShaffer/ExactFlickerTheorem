# Phase 1 Connector Audit — Complex Gamma Anchor & Imaginary Modular Signatures

- **Scope:** Read-only structural, namespace, `LAW-4`/`LAW-5`, and Lean 4.36 API compatibility audit of all 6 connector groups in `/home/nothideokuze/NewMagik/ExactFlickerTheorem`.
- **Toolchain Contract:** `leanprover/lean4:v4.36.0` + pinned Mathlib `v4.36.0` (`autoImplicit = false`, Lean 4.36 `module` + `public import` + `@[expose] public section`).
- **Canonical Crosswalk Note:** In `Tracking/Canonical_Namespace_Tracker.json` and `audit_eft_skeleton_and_hygiene.py` (`v1.16.0`, 159 canonical modules), `ExactSpecies.SignedPseudoRSC_AbsorberBridge` is canonical **`#139`** (Stage 3, pure discrete), whereas **`#149`** is `TwinPrimes.SignedPolignacTwinBridge` (Stage 9). `Topologies.SignedModularSignatures` is canonical **`#130`** (Stage 1, pure discrete).

---

## 1. Master Compatibility Matrix (All 6 Connector Groups — 12 Modules)

| Grp | Canonical ID / Target | Disk Path | Import Path | Canonical Namespace (`ExactFlickerTheorem.*`) | Lines | `LAW-4` Status (`ℝ`/`ℂ`) | Research Debt / Ratchet Status |
|---:|---|---|---|---|---:|---|---|
| **1** | `#011` (Stage 1) | `Topologies/ModularSignatures.lean` | `Topologies.ModularSignatures` | `Topologies.ModularSignatures` | 434 | **Pure Discrete** (`ℕ`/`ℤ`, `quarantinedRC=false`, `0` `ℝ`/`ℂ`) | Canonical spine (`0` forbidden tokens) |
| **1** | `#012` (Stage 1) | `Topologies/PrimeModularSignatures.lean` | `Topologies.PrimeModularSignatures` | `Topologies.PrimeModularSignatures` | 248 | **Pure Discrete** (`ℕ`/`ℤ`, `quarantinedRC=false`, `0` `ℝ`/`ℂ`) | Canonical spine (`0` forbidden tokens) |
| **1** | `#130` (Stage 1) | `Topologies/SignedModularSignatures.lean` | `Topologies.SignedModularSignatures` | `Topologies.SignedModularSignatures` | 189 | **Pure Discrete** (`ℕ`/`ℤ`, `quarantinedRC=false`, `0` `ℝ`/`ℂ`) | Canonical spine (`0` forbidden tokens) |
| **2** | `#129` (Stage 1) | `Topologies/Domains/SignedIntegerDomains.lean` | `Topologies.Domains.SignedIntegerDomains` | `Topologies.Domains.SignedIntegerDomains` | 251 | **Pure Discrete** (`ℕ`/`ℤ`/`ℤ[i]`, `quarantinedRC=false`, `0` `ℝ`/`ℂ`) | Canonical spine (`0` forbidden tokens) |
| **2** | `#015` (Stage 1) | `Topologies/ComplexExtensionTopology.lean` | `Topologies.ComplexExtensionTopology` | `Topologies.ComplexExtensionTopology` | 93 | **Quarantined `ℝ`/`ℂ`** (`quarantinedRC=true`) | Canonical quarantined leaf (`0` forbidden tokens) |
| **3** | `#146` (Stage 3) | `ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean` | `ExactSpecies.NativeOmegaV4_QuarterTurnRotor` | `ExactSpecies.NativeOmegaV4_QuarterTurnRotor` | 499 | **Pure Discrete** (`ℕ`/`ℤ`/`ℤ[i]`, `quarantinedRC=false`, `0` `ℝ`/`ℂ`) | Canonical spine (`0` forbidden tokens) |
| **3** | `#139` *(not `#149`)* (Stage 3) | `ExactSpecies/SignedPseudoRSC_AbsorberBridge.lean` | `ExactSpecies.SignedPseudoRSC_AbsorberBridge` | `ExactSpecies.SignedPseudoRSC_AbsorberBridge` | 198 | **Pure Discrete** (`ℕ`/`ℤ`/`ℤ[i]`, `quarantinedRC=false`, `0` `ℝ`/`ℂ`) | Canonical spine (`0` forbidden tokens) |
| **4** | Opt-in Research (`RiemannHypothesisResearch`) | `RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean` | `RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker` | `RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker` | 885 | **Pure Discrete** (`ℕ`/`ℤ`/`ℚ`, `RC_leak=None`, `0` `ℝ`/`ℂ`) | **Zero-debt** (not in legacy baseline; `0` ratchet tokens) |
| **5** | `#085` (Stage 7) | `Operations/ReciprocityRules/ComplexReciprocalRules.lean` | `Operations.ReciprocityRules.ComplexReciprocalRules` | `Operations.ReciprocityRules.ComplexReciprocalRules` | 400 | **Quarantined `ℝ`/`ℂ`** (`quarantinedRC=true`) | Canonical quarantined leaf (`0` forbidden tokens) |
| **5** | Opt-in Research (`RiemannHypothesisResearch`) | `RiemannHypothesis/Research/SmoothFlickerWaveSetPoissonAndSphereBridge.lean` | `RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge` | `RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge` | 845 | **`ℝ`/`ℂ` Analytic** (permitted in `RiemannHypothesis/Research/`) | **Zero-debt** (not in legacy baseline; `0` ratchet tokens) |
| **6** | `#122` (Stage 10, `RiemannHypothesisComplexBridge`) | `RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean` | `RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber` | `RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber` | 831 | **Quarantined `ℝ`/`ℂ`** (`quarantinedRC=true`, opt-in only) | Canonical quarantined Stage 10 (`0` forbidden tokens) |
| **6** | Opt-in Research (`RiemannHypothesisResearch`) | `RiemannHypothesis/Research/EpsteinThetaInvolutionAndMellinBridge.lean` | `RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge` | `RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge` | 813 | **`ℝ`/`ℂ` Analytic** (permitted in `RiemannHypothesis/Research/`) | Baselined legacy debt: `lia = 4` (L119, L207, L294, L460); safe to import |

### Adjacent Existing Stage-10 ComplexBridge Connectors (Bonus Reuse Map)

Two existing canonical `RiemannHypothesis.ComplexBridge.*` modules already wire Group 2 (`#015`) + Group 3 (`#139`, `#146`) + Group 6 (`#122`):
- **`#141` `RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge`** (`85` lines, `quarantinedRC=true`): proves `gaussIntToComplex_mkNegPseudoPrimeRSC` (L23–L27), `spectral_absorber_neg_real_iff_pure_imag_root` (`((z*z).im = 0 ∧ (z*z).re < 0) ↔ (z.re = 0 ∧ z.im ≠ 0)`, L34–L60), and `spectralAbsorberA_critical_line_isomorphism` (`((spectralAbsorberA z).im = 0 ∧ 1/4 < (spectralAbsorberA z).re) ↔ (z.re = 0 ∧ z.im ≠ 0)`, L66–L80).
- **`#148` `RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge`** (`172` lines, `quarantinedRC=true`): proves `gaussIntToComplex_omegaQuarterTurnRotor` (`gaussIntToComplex (omegaQuarterTurnRotor m) = Complex.I ^ m`, L31–L46), `complex_quarter_turn_completely_multiplicative` (L50–L54), `quarter_turn_euler_factor_identity` (`1 / (1 - I * zp) = (1 + I * zp) / (1 + zp * zp)`, L61–L87), and `bisected_anchor_dft_orthogonality` (L99–L152).

---

## 2. Detailed Group-by-Group Catalog (Imports, Signatures, Verified Line Ranges)

### Group 1 — Full, Prime, and Signed Modular Signatures (`#011`, `#012`, `#130`)

#### 1A. `Topologies/ModularSignatures.lean` (`#011`, 434 lines)
- **Namespace:** `ExactFlickerTheorem.Topologies.ModularSignatures`
- **Public Imports (L3–L4):** `Topologies.ModularTopologies`, `Topologies.GeometricTopologies`
- **`LAW-4` Status:** Pure discrete `ℕ`/`ℤ` (`0` `ℝ`/`ℂ` imports).
- **Upstream Carrier (`Topologies.ModularTopologies` L13–L30):** `abbrev QRCoordinate := ℕ × ℕ`, `qrEncode N d := (N / d, N % d)`, `qrDecode d c := c.1 * d + c.2`.
- **Verified Public API:**

```lean
-- L14–L42: Definitions
def FullModularSignature (n m : ℕ) : ModularTopologies.QRCoordinate
abbrev SignatureVec (k : ℕ) : Type := Fin k → ModularTopologies.QRCoordinate
def encodeSignatureVec {k : ℕ} (moduli : Fin k → ℕ) (n : ℕ) : SignatureVec k
def signatureVecAdd {k : ℕ} (moduli : Fin k → ℕ) (a b : SignatureVec k) : SignatureVec k
def signatureVecMul {k : ℕ} (moduli : Fin k → ℕ) (a b : SignatureVec k) : SignatureVec k
def properFMSZeroSet (n : ℕ) : Finset ℕ
def chi4Nat (n : ℕ) : ℤ
def unitQuadraticResidues (W : ℕ) : Finset ℕ
def unitCubicResidues (W : ℕ) : Finset ℕ

-- L44–L76: Exact decoding & primality
theorem signatureVecAdd_mul_exact {k : ℕ} (moduli : Fin k → ℕ) (x y : ℕ) (i : Fin k) :
    ModularTopologies.qrDecode (moduli i)
      (signatureVecAdd moduli (encodeSignatureVec moduli x) (encodeSignatureVec moduli y) i) = x + y ∧
    ModularTopologies.qrDecode (moduli i)
      (signatureVecMul moduli (encodeSignatureVec moduli x) (encodeSignatureVec moduli y) i) = x * y
theorem mem_properFMSZeroSet_iff {n m : ℕ} :
    m ∈ properFMSZeroSet n ↔ 2 ≤ m ∧ m < n ∧ m ∣ n
theorem properFMSZeroSet_empty_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    properFMSZeroSet n = ∅ ↔ Nat.Prime n

-- L320–L346: Theorem T7 (feeds #012 T6 & T8)
theorem t7_properFMSZeroSet_card_add_two_eq_tau {n : ℕ} (hn : 2 ≤ n) :
    (properFMSZeroSet n).card + 2 = Domains.ExactExponentDomains_PrimeEx.divisorCountTau n

-- L365–L430: Multiplicativity & quadratic locks
theorem chi4Nat_mul (a b : ℕ) : chi4Nat (a * b) = chi4Nat a * chi4Nat b
theorem sq_mod_three_ne_two (n : ℕ) : (n * n) % 3 ≠ 2
theorem unit_sq_mod_twentyFour_eq_one {u : ℕ} (h2 : u % 2 = 1) (h3 : u % 3 ≠ 0) :
    (u * u) % 24 = 1 ∧ (u * u) % 12 = 1
```

#### 1B. `Topologies/PrimeModularSignatures.lean` (`#012`, 248 lines)
- **Namespace:** `ExactFlickerTheorem.Topologies.PrimeModularSignatures`
- **Public Imports (L3–L4):** `Topologies.ModularSignatures`, `Topologies.Domains.PvenDomains`
- **`LAW-4` Status:** Pure discrete `ℕ`/`ℤ` (`0` `ℝ`/`ℂ` imports).
- **Verified Public API (highlighting T6–T8):**

```lean
-- L13–L32: Definitions
def PrimeModularSignature (n : ℕ) (p : {p : ℕ // Nat.Prime p}) : ModularTopologies.QRCoordinate
def properPMSZeroSet (n : ℕ) : Finset ℕ
def compositeZeroFiberSet (n : ℕ) : Finset ℕ       -- properFMSZeroSet n \ properPMSZeroSet n
def fmsPmsZeroSurplus (n : ℕ) : ℕ                  -- |F_0^*(n)| - |P_0^*(n)| = Σ_0(n)
def lowerPrefixPrimesFinset : Finset ℕ := {2, 3, 5}
def mod12UnitRailsFinset : Finset ℕ := {1, 5, 7, 11}

-- L34–L43: Restriction & membership
theorem primeModularSignature_eq_restriction (n : ℕ) (p : {p : ℕ // Nat.Prime p}) :
    PrimeModularSignature n p = ModularSignatures.FullModularSignature n p.1
theorem mem_properPMSZeroSet_iff {n m : ℕ} :
    m ∈ properPMSZeroSet n ↔ m ∈ ModularSignatures.properFMSZeroSet n ∧ Nat.Prime m

-- L59–L84: Theorem T6 (invokes #011 T7 at L81)
theorem t6_properPMSZeroSet_card_eq_smallOmega_of_composite {n : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
    (properPMSZeroSet n).card = Domains.ExactExponentDomains_PrimeEx.smallOmega n ∧
    fmsPmsZeroSurplus n = (compositeZeroFiberSet n).card ∧
    fmsPmsZeroSurplus n + 2 + Domains.ExactExponentDomains_PrimeEx.smallOmega n =
      Domains.ExactExponentDomains_PrimeEx.divisorCountTau n

-- L113–L191: Theorem T8 (Zero-Surplus ↔ Ω = 2 Semiprime Seam)
theorem t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero {n : ℕ}
    (hn : 2 ≤ n) (h_comp : ¬ Nat.Prime n) :
    fmsPmsZeroSurplus n = 0 ↔ Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2

-- L193–L244: Mod-12 unit rail lock
theorem prime_two_three_five : Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5
theorem prime_mod_twelve_mem_unitRails {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p % 12 ∈ mod12UnitRailsFinset
theorem sole_mod_twelve_violators {p : ℕ} (hp : Nat.Prime p) :
    p % 12 ∉ mod12UnitRailsFinset ↔ p = 2 ∨ p = 3
```

#### 1C. `Topologies/SignedModularSignatures.lean` (`#130`, 189 lines)
- **Namespace:** `ExactFlickerTheorem.Topologies.SignedModularSignatures`
- **Public Imports (L3–L4):** `Topologies.Domains.SignedIntegerDomains`, `Topologies.ModularSignatures`
- **`LAW-4` Status:** Pure discrete `ℕ`/`ℤ` (`0` `ℝ`/`ℂ` imports).
- **Verified Public API (`GUARD-44` signed quotient carry + `!0` totalization):**

```lean
-- L19–L39: Signed {Q_ℤ, r_ℕ} carrier & !0 totalization
structure SignedQRSignature (F : ℕ) where
  quotient : ℤ
  remainder : ℕ
  deriving DecidableEq, Repr

def signedQRSignatureOf (x : ℤ) (F : ℕ) : SignedQRSignature F  -- F = 0 ↦ {0, 0}; else {x / F, (x % F).toNat}
theorem signedQRSignatureOf_bangZero_modulus (x : ℤ) :
    signedQRSignatureOf x 0 = { quotient := 0, remainder := 0 }
def reconstructSignedCoord {F : ℕ} (sig : SignedQRSignature F) : ℤ

-- L46–L115: Compatibility, reconstruction, and reflection carry laws
theorem signedQRSignatureOf_nonneg_compat (n F : ℕ) (hF : 0 < F) :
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
    signedQRSignatureOf (-(Q * (F : ℤ) + (r : ℤ))) F = { quotient := -Q - 1, remainder := F - r }

-- L119–L184: Dual-clock p² → p projection & pure SQ-A isolation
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

### Group 2 — Gaussian Integers `ℤ[i]` & Complex Grid Embedding (`#129`, `#015`)

#### 2A. `Topologies/Domains/SignedIntegerDomains.lean` (`#129`, 251 lines)
- **Namespace:** `ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains`
- **Public Imports (L3):** `Topologies.Domains.NaturalNumbers`
- **`LAW-4` Status:** Pure discrete `ℕ`/`ℤ`/`ℤ[i]` (`0` `ℝ`/`ℂ` imports).
- **Verified Public API:**

```lean
-- L16–L53: SignedNatPoint
structure SignedNatPoint where
  sign : ℤ
  mag : ℕ
  deriving DecidableEq, Repr
def signedNatPointOfInt (x : ℤ) : SignedNatPoint
def reconstructInt (p : SignedNatPoint) : ℤ
def negPoint (p : SignedNatPoint) : SignedNatPoint
theorem signedNatPoint_reconstruct (x : ℤ) : reconstructInt (signedNatPointOfInt x) = x
theorem signedNatPoint_mag_eq_natAbs (x : ℤ) : (signedNatPointOfInt x).mag = x.natAbs
theorem signedNatPoint_neg_involutive (x : ℤ) : reconstructInt (negPoint (signedNatPointOfInt x)) = -x

-- L60–L158: Bilateral chi4Int & 4-state SignedRootSquareFiber
def chi4Int (x : ℤ) : ℤ
theorem chi4Int_natCast (n : ℕ) : chi4Int (n : ℤ) = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
theorem chi4Int_neg (x : ℤ) : chi4Int (-x) = -chi4Int x
theorem chi4_weighted_root_even_under_q1_flip (n : ℤ) : (-n) * chi4Int (-n) = n * chi4Int n
structure SignedRootSquareFiber where
  rootMag : ℕ; q1Sign : ℤ; q2Sign : ℤ
  hq1 : q1Sign = 1 ∨ q1Sign = -1; hq2 : q2Sign = 1 ∨ q2Sign = -1
  deriving DecidableEq, Repr
def signedRootVal (f : SignedRootSquareFiber) : ℤ
def signedSquarePos (f : SignedRootSquareFiber) : ℤ
def signedFiberProduct (f : SignedRootSquareFiber) : ℤ
def canonicalFourStateRootFibers (q : ℕ) : List SignedRootSquareFiber
theorem root_sq_absorbs_q1Sign (f : SignedRootSquareFiber) :
    signedRootVal f * signedRootVal f = ((f.rootMag * f.rootMag : ℕ) : ℤ)

-- L166–L246: Native Gaussian Integers GaussInt (CommRing instance at L198–L214)
@[ext] structure GaussInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr
def gaussZero : GaussInt := ⟨0, 0⟩
def gaussOne  : GaussInt := ⟨1, 0⟩
def gaussI    : GaussInt := ⟨0, 1⟩
def gaussConj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def gaussNormSq (z : GaussInt) : ℤ := z.re * z.re + z.im * z.im
-- Instances: Zero, One, Add, Neg, Sub, Mul (L178–L183), CommRing GaussInt (L198–L214)
-- @[simp] accessors: gauss_{zero,one,add,neg,sub,mul}_{re,im} (L185–L196)
theorem gaussI_sq : gaussI * gaussI = -1
theorem gaussI_pow_four : gaussI ^ 4 = 1
theorem gaussConj_involutive (z : GaussInt) : gaussConj (gaussConj z) = z
theorem gaussConj_add (a b : GaussInt) : gaussConj (a + b) = gaussConj a + gaussConj b
theorem gaussConj_mul (a b : GaussInt) : gaussConj (a * b) = gaussConj a * gaussConj b
theorem gaussNormSq_mul (a b : GaussInt) : gaussNormSq (a * b) = gaussNormSq a * gaussNormSq b
theorem discrete_neg_square_absorber (n : ℕ) :
    (⟨0, (n : ℤ)⟩ : GaussInt) ^ 2 = ⟨-((n * n : ℕ) : ℤ), 0⟩ ∧
    (⟨0, -(n : ℤ)⟩ : GaussInt) ^ 2 = ⟨-((n * n : ℕ) : ℤ), 0⟩
```

#### 2B. `Topologies/ComplexExtensionTopology.lean` (`#015`, 93 lines)
- **Namespace:** `ExactFlickerTheorem.Topologies.ComplexExtensionTopology`
- **Public Imports (L3–L6):** `Topologies.Domains.RealNumbers`, `Topologies.Domains.SignedIntegerDomains`, `Topologies.ModularTopologies`, `Mathlib.Basic.Complex.Basic`
- **`LAW-4` Status:** **Quarantined `ℝ`/`ℂ`** (`quarantinedRC = true`). Allowed inside `RiemannHypothesis/Research/*.lean` and `RiemannHypothesis/ComplexBridge/*.lean`; forbidden in discrete Goldbach/Twin/Legendre spines.
- **Verified Public API:**

```lean
-- L16–L31: First-quadrant grid embedding
noncomputable def complexGridEmbed (t_wave r_slot : ℕ) : ℂ
theorem complexGridEmbed_re_im (t_wave r_slot : ℕ) :
    (complexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
    (complexGridEmbed t_wave r_slot).im = (r_slot : ℝ)
theorem complexGridEmbed_injective : Function.Injective2 complexGridEmbed

-- L38–L58: 4-quadrant signed grid embedding
noncomputable def signedComplexGridEmbed (t_wave r_slot : ℤ) : ℂ
theorem signedComplexGridEmbed_coe_nat (t r : ℕ) :
    signedComplexGridEmbed (t : ℤ) (r : ℤ) = complexGridEmbed t r
theorem signedComplexGridEmbed_re_im (t_wave r_slot : ℤ) :
    (signedComplexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
    (signedComplexGridEmbed t_wave r_slot).im = (r_slot : ℝ)
theorem signedComplexGridEmbed_injective : Function.Injective2 signedComplexGridEmbed

-- L62–L88: Canonical ring homomorphism ℤ[i] →+* ℂ
noncomputable def gaussIntToComplex : GaussInt →+* ℂ
theorem gaussIntToComplex_injective : Function.Injective gaussIntToComplex
theorem gaussIntToComplex_conj (z : GaussInt) :
    gaussIntToComplex (gaussConj z) = starRingEnd ℂ (gaussIntToComplex z)
```

---

### Group 3 — Quarter-Turn Rotor & Gaussian Canonical RSC (`#146`, `#139`)

#### 3A. `ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean` (`#146`, 499 lines)
- **Namespace:** `ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor`
- **Public Imports (L3–L9):** `Topologies.Domains.SignedIntegerDomains`, `Topologies.SignedModularSignatures`, `ExactSpecies.RSC_canonicalDefinitions`, `ExactSpecies.PseudoExactSpeciesDefinitions`, `ExactSpecies.SixRail_EvenSpecies`, `ExactSpecies.SignedPseudoRSC_AbsorberBridge`, `ExactSpecies.SignedPvenDefinitions`
- **`LAW-4` Status:** Pure discrete `ℕ`/`ℤ`/`ℤ[i]` (`0` `ℝ`/`ℂ` imports).
- **Verified Public API:**

```lean
-- L38–L95: Omega aliases, 4-phase rotor, negative-grid realizability
def omega5UP (n : Nat) : Nat       -- = ExactExponentDomains_PrimeEx.smallOmega n
def bigOmega5UP (n : Nat) : Nat    -- = ExactExponentDomains_PrimeEx.bigOmega n
def signedOmega5UP (x : Int) : Nat
def signedBigOmega5UP (x : Int) : Nat
inductive OmegaQuarterPhase : Type
  | turnZeroPosReal | turnOnePosImag | turnTwoNegReal | turnThreeNegImag
def omegaQuarterPhaseOf (m : Nat) : OmegaQuarterPhase
inductive NegGridRealizability : Type
  | bangZeroOrigin | signedUnit | posTargetRay | negHomogeneousOddOmega | negImaginaryForcedEven
def omegaQuarterTurnRotor (bigOmegaVal : Nat) : GaussInt := gaussI ^ bigOmegaVal
def triadicIndexedRotor (k squareBlockDepth l : Nat) : GaussInt :=
  (gaussI ^ k) * ((-1 : GaussInt) ^ squareBlockDepth) * ((-gaussI) ^ l)
def negGridRealizabilityOf (x : Int) : NegGridRealizability

-- L98–L167: V4 records & crosswalks
structure IndexedRSCV4 where ...       -- L98–L110
def indexedRSCV4Of (n : Nat) : IndexedRSCV4
structure SignedNativeOmegaV4View where ... -- L129–L137
inductive SignedDecomposerResult : Type     -- L140–L146
structure CrosswalkAdaptersV4 where ...     -- L149–L156
def crosswalkAdaptersOf (n : Nat) : CrosswalkAdaptersV4

-- L209–L371: Additivity & Quarter-Turn Rotor laws (V4-Q01..Q05 + Astra Correction 1)
theorem bigOmega5UP_mul {m n : Nat} (hm : 1 <= m) (hn : 1 <= n) :
    bigOmega5UP (m * n) = bigOmega5UP m + bigOmega5UP n
theorem omegaQuarterTurnRotor_add (a b : Nat) :
    omegaQuarterTurnRotor (a + b) = omegaQuarterTurnRotor a * omegaQuarterTurnRotor b
theorem omegaQuarterTurnRotor_mul_mag {m n : Nat} (hm : 1 <= m) (hn : 1 <= n) :
    omegaQuarterTurnRotor (bigOmega5UP (m * n)) =
      omegaQuarterTurnRotor (bigOmega5UP m) * omegaQuarterTurnRotor (bigOmega5UP n)
theorem omegaQuarterTurnRotor_eq_triadicIndexedRotor {n : Nat} (hn : 1 <= n) :
    let I := indexedRSC5Of n
    omegaQuarterTurnRotor (bigOmega5UP n) = triadicIndexedRotor I.k I.B I.ell
theorem omegaQuarterTurnRotor_normSq_eq_one (m : Nat) :
    gaussNormSq (omegaQuarterTurnRotor m) = 1
theorem omegaQuarterTurnRotor_period_four (m : Nat) :
    omegaQuarterTurnRotor (m + 4) = omegaQuarterTurnRotor m
theorem omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (m : Nat) :
    omegaQuarterTurnRotor m * omegaQuarterTurnRotor m = GaussInt.mk ((-1 : Int) ^ m) 0 ∧
    (m % 4 = 0 → omegaQuarterTurnRotor m = GaussInt.mk 1 0) ∧
    (m % 4 = 1 → omegaQuarterTurnRotor m = GaussInt.mk 0 1) ∧
    (m % 4 = 2 → omegaQuarterTurnRotor m = GaussInt.mk (-1) 0) ∧
    (m % 4 = 3 → omegaQuarterTurnRotor m = GaussInt.mk 0 (-1)) ∧
    (m % 2 = 0 → (omegaQuarterTurnRotor m).im = 0) ∧
    (m % 2 = 1 → (omegaQuarterTurnRotor m).re = 0)

-- L401–L494: Negative-grid realizability (V4-N01..N03), LPF inverse-turn (V4-L01), V4-P01 fixtures
theorem neg_grid_homogeneous_iff_odd_bigOmega {n : Nat} (hn : 2 <= n) (fs : List Nat)
    (hprod : fs.prod = n) (hlen : fs.length = bigOmega5UP n) :
    (List.map (fun q : Nat => -(q : Int)) fs).prod = -(n : Int) ↔ bigOmega5UP n % 2 = 1
theorem neg_semiprime_quotient_exits_neg_grid {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (-((p * q : Nat) : Int)) / (-(p : Int)) = (q : Int) ∧ (0 : Int) < (q : Int) ∧
    GaussInt.mk 0 (p : Int) * GaussInt.mk 0 (q : Int) = GaussInt.mk (-((p * q : Nat) : Int)) 0
theorem pos_p_sq_against_neg_prime_forces_imag_S (p q : Nat) :
    (GaussInt.mk 0 (q : Int)) ^ 2 * GaussInt.mk (-(p : Int)) 0 = GaussInt.mk ((p * (q * q) : Nat) : Int) 0 ∧
    (GaussInt.mk 0 (-(q : Int))) ^ 2 * GaussInt.mk (-(p : Int)) 0 = GaussInt.mk ((p * (q * q) : Nat) : Int) 0
theorem ownerCofactor_rotor_inverse_turn {n : Nat} (hn : 2 <= n) :
    omegaQuarterTurnRotor (bigOmega5UP (n / n.minFac)) =
      (-gaussI) * omegaQuarterTurnRotor (bigOmega5UP n)
theorem gaussCanonicalRSC_neg_ps_sq_and_v4_fixtures : ...  -- L475–L494
```

#### 3B. `ExactSpecies/SignedPseudoRSC_AbsorberBridge.lean` (`#139` — *not `#149`*, 198 lines)
- **Namespace:** `ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge`
- **Public Imports (L3–L5):** `Topologies.Domains.SignedIntegerDomains`, `Topologies.SignedCoordinateGridTopology`, `ExactSpecies.PseudoRSC_canonicalDefinitions`
- **`LAW-4` Status:** Pure discrete `ℕ`/`ℤ`/`ℤ[i]` (`0` `ℝ`/`ℂ` imports).
- **Verified Public API:**

```lean
-- L21–L44: Polarity & GaussCanonicalRSC (sAmp : GaussInt while rSpine, cPhase : Int)
inductive SignedPseudoSquarePolarity : Type
  | realPosPS_SQ | imagNegPS_SQ
  deriving DecidableEq, Repr

structure GaussCanonicalRSC where
  rSpine : Int
  sAmp   : GaussInt
  cPhase : Int
  deriving DecidableEq, Repr

def evalGaussRSC (g : GaussCanonicalRSC) : GaussInt
def mkNegPseudoPrimeRSC (T : Nat) (orientPos : Bool) : GaussCanonicalRSC

-- L48–L193: Forced imaginary amplitude & mod-4/mod-12 polarity restoration
theorem no_real_int_pure_square_for_neg_pseudoprime (T : Nat) (hT : 1 <= T) (S : Int) :
    Ne ((1 : Int) * (S * S) * 1) (-((T * T : Nat) : Int))
theorem neg_pseudosquare_forces_pure_imag_sAmp (g : GaussCanonicalRSC) (T : Nat)
    (hT : 1 <= T) (hR : g.rSpine = 1) (hC : g.cPhase = 1) :
    evalGaussRSC g = GaussInt.mk (-((T * T : Nat) : Int)) 0 ↔
      (g.sAmp.re = 0 ∧ g.sAmp.im * g.sAmp.im = ((T * T : Nat) : Int))
theorem mkNegPseudoPrimeRSC_eval (T : Nat) (orientPos : Bool) :
    evalGaussRSC (mkNegPseudoPrimeRSC T orientPos) = GaussInt.mk (-((T * T : Nat) : Int)) 0
theorem neg_pseudosquare_poly_no_int_root (T : Nat) (hT : 1 <= T) (X : Int) :
    Ne (X * X - (-((T * T : Nat) : Int))) 0
theorem neg_int_not_same_sign_product {x u v : Int} (hx : x < 0) (h_fac : u * v = x) :
    Not ((0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0))
theorem neg_pseudosquare_restores_chi4_minus_one (k : Nat) :
    chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = -1 ∧
    chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) = 1 ∧
    chi4Int (((2 * k + 1) * (2 * k + 1) : Nat) : Int) +
      chi4Int (-(((2 * k + 1) * (2 * k + 1) : Nat) : Int)) = 0
theorem rough_pseudosquare_mod12_rail_split (T : Nat) (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) :
    (((T * T : Nat) : Int)) % 12 = 1 ∧ (-((T * T : Nat) : Int)) % 12 = 11
```

---

### Group 4 — Even-`Ω` Square & `P-B` Exact Flicker Boundary

#### 4A. `RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean` (885 lines)
- **Namespace:** `ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker`
- **Public Imports (L3–L7):** `FlickerWaveform.ExactFlicker`, `FlickerWaveform.ExactSpeciesBridge`, `FlickerWaveform.NumberLine_ObstructionDensity_Bisection`, `ExactSpecies.ExactSpecies_canonicalDefinitions`, `ExactSpecies.PseudoExactSpeciesDefinitions`
- **`LAW-4` Status:** **Pure discrete `ℕ`/`ℤ`/`ℚ`** (`RC_leak = None`, `0` `ℝ`/`ℂ` imports, **zero-debt** / unbaselined).
- **Verified Public API:**

```lean
-- L78–L86: Native RSC conservation
theorem indexedRSC5_j_eq_zero_iff_B_eq_zero (n : ℕ) :
    (indexedRSC5Of n).j = 0 ↔ (indexedRSC5Of n).B = 0

-- L91–L152: Group 1 & Group 2 predicates (+ DecidablePred instances L125–L152)
def isGroup1SQA (n : ℕ) : Prop                 -- exactSpeciesOf n = .SQ_A
def isGroup1PureSquareBackbone (n : ℕ) : Prop  -- SQ_A ∨ SQ_B ∨ SQ_SQ
def isGroup1PseudoSquare (n : ℕ) : Prop        -- pseudoSpeciesOf n = .PS_SQ
def isGroup2PureP2 (n : ℕ) : Prop              -- IsPurePk 2 n
def isGroup2EvenOmegaPB (n : ℕ) : Prop         -- exactSpeciesOf n = .P_B ∧ bigOmega n % 2 = 0
def isGroup2PseudoEvenPB (n : ℕ) : Prop        -- pseudoSpeciesOf n = .PS_PB ∧ pseudoRankModelB % 2 = 0
def isGroup2AllEvenOmegaComp (n : ℕ) : Prop    -- 2 ≤ n ∧ bigOmega n % 2 = 0
def isGroup2MixedEvenOmega (n : ℕ) : Prop      -- 2 ≤ n ∧ 1 ≤ B + ell ∧ 1 ≤ k + ell ∧ bigOmega n % 2 = 0

-- L157–L225: Exact ↔ PseudoSpecies coincidence
theorem classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ (I : IndexedRSC5Tuple) : ...
theorem classify5Tuple_PB_iff_presenceCoarse9_PSPB (I : IndexedRSC5Tuple) : ...
theorem group1_and_group2b_exact_iff_pseudo {n : ℕ} (hn : 1 ≤ n) : ...

-- L230–L529: 5-marker Walsh–Hadamard selectors & 3-way even-Ω conservation
def evOmegaParity (i : Fin 5) : ℤ              -- (-1, 1, -1, 1, 1)
def evPureSquareSpine (i : Fin 5) : ℤ          -- (0, 1, 0, 1, 1)
def evSquarefreeSpine (i : Fin 5) : ℤ          -- (1, 0, 0, 1, 1)
def evMobiusSpine (i : Fin 5) : ℤ              -- (-1, 0, 0, 1, 1)
def liouvilleParityZ (n : ℕ) : ℤ               -- (-1)^Ω(n)
def pseudoModelBParityZ (n : ℕ) : ℤ            -- (-1)^{ρ_B(n)}
noncomputable def flickerGroup1SQA (A W t r : ℕ) : ℤ
noncomputable def flickerGroup1PseudoSquare (A W t r : ℕ) : ℤ
noncomputable def flickerGroup2PureP2 (A W t r : ℕ) : ℤ
noncomputable def flickerGroup2EvenOmegaPB (A W t r : ℕ) : ℤ
noncomputable def flickerGroup2AllEvenOmega (A W t r : ℕ) : ℤ
theorem wavesetFlicker_walshHadamard_and_evenOmega_partition {A t r : ℕ} (hX2 : 2 ≤ A * t + r) : ...

-- L537–L551: Ring-generic Euler / Pseudo-Model B factorization
theorem euler_exact_and_pseudoModelB_evenOmega_factorization {R : Type*} [CommRing R]
    (S : Finset ℕ) (z Q : ℕ → R) : ...

-- L556–L724: Dual positional WaveSet flicker (Pulse-Grid = Quotient-Zone)
def maskWeight (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (n : ℕ) : ℚ
noncomputable def targetPulseGridFlickerPoly (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (A W U : ℕ) :
    Polynomial (Polynomial ℚ)
noncomputable def targetQuotientZoneFlickerPoly (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (A W U : ℕ) :
    Polynomial (Polynomial ℚ)
theorem targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly
    (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) {A W U : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) : ...
theorem dual_positional_flicker_for_groups_1_and_2
    (w : ℕ → ℚ) {A W U : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) : ...

-- L731–L782: Sub-cubic rough collapse into Ω = 2 (SQ-A ⊔ P-2)
theorem sub_cubic_rough_composite_pure_group1_or_group2a
    {N_s q_next n : ℕ}
    (hq_min : ∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p)
    (hn_cop : Nat.Coprime n (FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s))
    (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (h_sub_cb : n < q_next ^ 3) :
    (isGroup1SQA n ∧ isGroup1PseudoSquare n ∧ bigOmega n = 2) ∨
    (isGroup2PureP2 n ∧ isGroup2EvenOmegaPB n ∧ isGroup2PseudoEvenPB n ∧ bigOmega n = 2)

-- L790–L880: Smooth Model-B r = -1 cancellation, q-smooth recurrences, log-free ratio
def smoothWindowSum (U : ℕ) (S : ℕ → Prop) [DecidablePred S] (w : ℕ → ℚ) : ℚ
def modelBRankWeight (r : ℚ) (w : ℕ → ℚ) (n : ℕ) : ℚ
theorem smoothWindowSum_modelB_neg_one_add_eq_two_sqf (U : ℕ) (S : ℕ → Prop) [DecidablePred S] (w : ℕ → ℚ) : ...
noncomputable def qSmoothTruncCompose (U : ℕ) (P : Polynomial ℤ) (k : ℕ) : Polynomial ℤ
noncomputable def qSmoothStepSQA (Φ_SQA : Polynomial ℤ) (q : ℕ) : Polynomial ℤ
noncomputable def qSmoothStepP2 (U : ℕ) (Φ_P2 Φ_PA : Polynomial ℤ) (q : ℕ) : Polynomial ℤ
noncomputable def qSmoothStepPSSQ (U B_max : ℕ) (Φ_PSSQ : Polynomial ℤ) (q : ℕ) : Polynomial ℤ
noncomputable def qSmoothStepCoupledPB (U : ℕ) (Φ_EvenPB Φ_OddPB : Polynomial ℤ) (q : ℕ) : Polynomial ℤ × Polynomial ℤ
theorem qSmoothStepCoupledPB_eval_one (U : ℕ) (Φ_EvenPB Φ_OddPB : Polynomial ℤ) (q : ℕ) : ...
theorem eft_logFree_euler_reconstitution {R : Type*} [CommRing R]
    (z inv1m inv2 : R) (h1m : (1 - z) * inv1m = 1) (h2 : (1 - z ^ 2) * inv2 = 1) : (1 + z) * inv2 = inv1m
def rationalFlickerCharRatio (S : Finset ℕ) (Λ : ℕ → ℚ) (χ : ℕ → ℤ) : ℚ
theorem rationalFlickerCharRatio_unit_denom_of_all_one
    (S : Finset ℕ) (Λ : ℕ → ℚ) (χ : ℕ → ℤ) (hall : ∀ n ∈ S, χ n = 1) : ...
```

---

### Group 5 — Complex Reciprocal Circle Pencil & Smooth-Sphere `Z_EFT` Bridge (`#085`, Research)

#### 5A. `Operations/ReciprocityRules/ComplexReciprocalRules.lean` (`#085`, 400 lines)
- **Namespace:** `ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules`
- **Public Imports (L3–L4):** `Operations.ReciprocityRules.ReciprocityRules`, `Topologies.ComplexExtensionTopology`
- **`LAW-4` Status:** **Quarantined `ℝ`/`ℂ`** (`quarantinedRC = true`).
- **Verified Public API:**

```lean
-- L14–L45: Möbius maps, Hilbert-90 unit, k-root tower lift
theorem conj_complexGridEmbed_normSq (t_wave r_slot : ℕ) :
    Complex.normSq (Topologies.ComplexExtensionTopology.complexGridEmbed t_wave r_slot) =
      (t_wave : ℝ) ^ 2 + (r_slot : ℝ) ^ 2
noncomputable def mobiusUnitInversion (s : ℂ) : ℂ := (1 - s) / s
noncomputable def mobiusUnitInversionInv (w : ℂ) : ℂ := 1 / (1 + w)
noncomputable def mobiusUnitDiskU (s : ℂ) : ℂ := 1 - 1 / s
noncomputable def hilbert90GridUnit (t_wave r_slot : ℕ) : ℂ
noncomputable def kRootTowerGridLift (k t_wave r_slot : ℕ) : ℂ :=
  ((k : ℂ) - 1) + (k : ℂ) * hilbert90GridUnit t_wave r_slot

-- L48–L257: Layers 1–3 (Möbius reflection, absorber match, nested k-root circle pencil |w - (k-1)| = k)
theorem mobiusUnitInversion_inv_and_reflection {s w : ℂ} :
    (s ≠ 0 → mobiusUnitInversionInv (mobiusUnitInversion s) = s) ∧
    (1 + w ≠ 0 → mobiusUnitInversion (mobiusUnitInversionInv w) = w) ∧
    (s ≠ 0 → s ≠ 1 → mobiusUnitInversion s * mobiusUnitInversion (1 - s) = 1)
theorem mobiusUnitDiskU_neg_and_absorber_eq {s u : ℂ} :
    (s ≠ 0 → mobiusUnitDiskU s = -mobiusUnitInversion s) ∧
    (u ≠ 1 → (1 / (1 - u)) * (1 - 1 / (1 - u)) = -u / (1 - u) ^ 2) ∧
    (u ≠ 1 → (1 / 4 : ℂ) - (-u / (1 - u) ^ 2) = ((1 + u) / (2 * (1 - u))) ^ 2)
theorem mobiusUnitInversion_kRoot_normSq_sub (k : ℝ) {s : ℂ} (hs : s ≠ 0) :
    Complex.normSq (mobiusUnitInversion s - ((k : ℂ) - 1)) - k ^ 2 =
      (1 - 2 * k * s.re) / Complex.normSq s
theorem mobiusUnitInversion_kRoot_circle_iff_and_hilbert90 {k : ℝ} {s : ℂ} (hk : k ≠ 0) (hs : s ≠ 0) :
    (Complex.normSq (mobiusUnitInversion s - ((k : ℂ) - 1)) = k ^ 2 ↔ s.re = 1 / (2 * k)) ∧
    (s.re = 1 / (2 * k) → (mobiusUnitInversion s - ((k : ℂ) - 1)) / (k : ℂ) = starRingEnd ℂ s / s)
theorem mobiusUnitInversion_criticalLine_iff_unitCircle {s : ℂ} (hs : s ≠ 0) :
    (Complex.normSq (mobiusUnitInversion s) = 1 ↔ s.re = 1 / 2) ∧
    (1 / 2 < s.re ↔ Complex.normSq (mobiusUnitInversion s) < 1) ∧
    (Complex.normSq (mobiusUnitDiskU s) = 1 ↔ s.re = 1 / 2) ∧
    (1 / 2 < s.re ↔ Complex.normSq (mobiusUnitDiskU s) < 1)
theorem mobiusUnitInversion_criticalStrip_crescent {s : ℂ} (hs : s ≠ 0) :
    (0 < s.re ↔ -1 < (mobiusUnitInversion s).re) ∧
    (s.re < 1 ↔ (1 / 4 : ℝ) < Complex.normSq (mobiusUnitInversion s + 1 / 2))
theorem hilbert90GridUnit_normSq_and_secant_re_im {t_wave r_slot : ℕ} (ht : 1 ≤ t_wave) : ...
theorem kRootTowerGridLift_maps_to_evenRoot_line {k t_wave r_slot : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t_wave) :
    Complex.normSq (kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1)) = (k : ℝ) ^ 2 ∧
    mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
      (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ)))

-- L267–L395: !0 Circle Switch J_R(z) = -R^2 / z & Signed 4-Quadrant Hilbert-90 Grid Switch
noncomputable def bangZeroCircleSwitch (R : ℝ) (z : ℂ) : ℂ := -((R : ℂ) ^ 2) / z
theorem bangZeroCircleSwitch_zero (R : ℝ) : bangZeroCircleSwitch R 0 = 0
theorem bangZeroCircleSwitch_involutive {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
    bangZeroCircleSwitch R (bangZeroCircleSwitch R z) = z
theorem bangZeroCircleSwitch_swaps_lpf_and_neg_gpf {d q : ℕ} (hd : 0 < d) (hq : 0 < q) : ...
theorem bangZeroCircleSwitch_pven_owner_to_neg_cofactor {n d u : ℕ} (hd : 0 < d) (hu : 0 < u) (h_fac : d * u = n) : ...
theorem bangZeroCircleSwitch_fixed_iff_neg_sq_absorber {R : ℝ} {z : ℂ} (hz : z ≠ 0) :
    bangZeroCircleSwitch R z = z ↔ z ^ 2 = -((R : ℂ) ^ 2)
theorem bangZeroCircleSwitch_unit_poles : ...
noncomputable def signedHilbert90GridSwitch (t r : ℤ) : ℂ
theorem signedHilbert90GridSwitch_compat_nat (t r : ℕ) : ...
theorem signedHilbert90GridSwitch_bangZero_axes_and_inv (t r : ℤ) : ...
```

#### 5B. `RiemannHypothesis/Research/SmoothFlickerWaveSetPoissonAndSphereBridge.lean` (845 lines)
- **Namespace:** `ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge`
- **Public Imports (L3–L10):**
  - `FlickerWaveform.PrimeFlicker_Definitions`
  - `FlickerWaveform.ExactSpeciesBridge`
  - `Operations.ReciprocityRules.ComplexReciprocalRules`
  - `RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge`
  - `RiemannHypothesis.Research.SmoothFlickerThetaAndDilatedConvBridge`
  - `RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge`
  - `Mathlib.Analysis.Fourier.PoissonSummation`
  - `Mathlib.Analysis.Calculus.SmoothSeries`
- **`LAW-4` Status:** **`ℝ`/`ℂ` Analytic** (permitted in `RiemannHypothesis/Research/`; **zero-debt** / unbaselined).
- **Verified Public API:**

```lean
-- L67–L68, L237–L474: WaveSet pulse & orthogonal bandpass Poisson smoothing
def wavesetOrthogonalBand (A p e t r : ℕ) : ℤ :=
  if e = 0 then 0 else (p : ℤ) * wavesetDepthPulse A p e t r - wavesetDepthPulse A p (e - 1) t r
theorem waveset_pulse_and_bandpass_poisson_smoothing
    {A p e r : ℕ} (hA : 1 ≤ A) (hp : 2 ≤ p) (he : 1 ≤ e) (hr : r < A) {X : ℝ} (hX : 0 < X)
    {φ : ℝ → ℂ} (hcont : Continuous φ) {b : ℝ} (hb : 1 < b)
    (hφ_dec : φ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b))
    (hF_dec : 𝓕 φ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b))
    (hsupp : ∀ y : ℝ, y ≤ 0 → φ y = 0) : ...

-- L481–L496, L576–L841: Analytic 5-marker zEFT5Marker & Smooth-Sphere / Weil Bridge
def fiveMarkerAssignment (u v₀ w h a : ℂ) : Fin 5 → ℂ
noncomputable def zEFT5Marker {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (W : ℕ)
    (s u v₀ w h a : ℂ) : ℂ
theorem zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (W : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun u : ℂ => zEFT5Marker χ W s u 0 0 1 1)
      (∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then χ (p : ZMod N) * ((p : ℂ) ^ (-s)) else 0) 0 ∧
    zEFT5Marker χ 1 s 1 1 1 1 1 = DirichletCharacter.LFunction χ s ∧
    zEFT5Marker χ 1 s 0 1 0 1 1 = DirichletCharacter.LFunction (χ ^ 2) (2 * s) ∧
    zEFT5Marker χ 1 s 1 0 0 1 1 = kFreeLFunctionContinuation χ 2 s ∧
    (∀ z : ℂ, z ≠ 0 → (‖mobiusUnitDiskU z‖ < 1 ↔ (1 / 2 : ℝ) < z.re)) ∧
    ‖mobiusUnitDiskU s‖ < 1 ∧
    (∀ {ι : Type} (S : Finset ι) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) {σ : ℝ}, 1 < σ →
      primePowerWeilSum (fun n => χ (n : ZMod N)) (shiftedGaussianConv S α t₀ x c) = ...)
```

---

### Group 6 — Mellin Absorber (`#122`) & Universal Epstein Theta Involution (Research)

#### 6A. `RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean` (`#122`, 831 lines)
- **Namespace:** `ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber`
- **Public Imports (L3–L14):** `RiemannHypothesis.ComplexBridge.DualChannelSQABackbone`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.{Complex,Series,DerivHyp}`, `Mathlib.Analysis.Calculus.{Deriv.Basic,SmoothSeries,ParametricIntegral}`, `Mathlib.MeasureTheory.Integral.Bochner.Set`, `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable`, `Mathlib.NumberTheory.LSeries.{RiemannZeta,DirichletContinuation,HardyZ}`
- **`LAW-4` Status:** **Quarantined `ℝ`/`ℂ`** (`quarantinedRC = true`, opt-in `RiemannHypothesisComplexBridge`, never in `defaultTargets`).
- **Anchor Observation:** Both `completedXiAbsorber` (L53–L59) and `completedCharAbsorber` (L62–L67) integrate over the fixed real split `Set.Ioi (1 : ℝ)` (i.e. fixed anchor `t_0 = 1`, principal `q = 1` for `ξ`), parameterized by `spectralAbsorberA z = 1/4 - z^2 = s(1 - s)`.
- **Verified Public API:**

```lean
-- L27–L67: Parity selector, spectral absorber, OFM wave, parity theta, completed absorbers
inductive CharParity where | even0 | odd1 deriving DecidableEq, Repr
noncomputable def spectralAbsorberA (z : ℂ) : ℂ := (1 / 4 : ℂ) - z ^ 2
noncomputable def absorberCoshKernel (A u : ℂ) : ℂ
noncomputable def ofmSignedThetaWave (q : ℕ) (χ : ℤ → ℤ) (t : ℝ) (θ : ℂ) : ℂ
noncomputable def parityThetaKernel (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (t : ℝ) : ℂ
noncomputable def completedXiAbsorber (A : ℂ) : ℂ
noncomputable def completedCharAbsorber (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (A : ℂ) : ℂ

-- L72–L100: Spectral geometry, cosh branch-cut elimination, Mathlib jacobiTheta match
theorem spectralAbsorberA_critical_line_and_siegel_window (s : ℂ) (t σ : ℝ) :
    spectralAbsorberA (s - (1 / 2 : ℂ)) = s * (1 - s) ∧
    spectralAbsorberA ((t : ℂ) * Complex.I) = (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ) ∧
    ((1 / 2 : ℝ) < σ → σ < 1 →
      spectralAbsorberA ((σ - 1 / 2 : ℝ) : ℂ) = ((σ * (1 - σ) : ℝ) : ℂ) ∧
      0 < σ * (1 - σ) ∧ σ * (1 - σ) < 1 / 4)
theorem absorberCoshKernel_eq_cosh (z u : ℂ) :
    absorberCoshKernel (spectralAbsorberA z) u = Complex.cosh (z * u)
theorem parityThetaKernel_principal_eq_jacobiTheta {t : ℝ} (_ht : 0 < t) :
    parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (Complex.I * (t : ℂ))

-- L468–L827: OFM wave identities, global entirety, Mathlib completedRiemannZeta₀/completedRiemannZeta bridge
theorem ofmWave_odd_eq_pure_sine {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t) (θ : ℂ)
    (h_odd : ∀ n : ℤ, χ (-n) = -χ n) (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) : ...
theorem odd_theta_eq_neg_I_deriv_ofmWave {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t)
    (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    -Complex.I * deriv (fun θ : ℂ => ofmSignedThetaWave q χ t θ) 0 = parityThetaKernel q χ .odd1 t
theorem completedAbsorbers_entire {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} (ε : CharParity)
    (h_zero : χ 0 = 0) (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    Differentiable ℂ completedXiAbsorber ∧ Differentiable ℂ (completedCharAbsorber q χ ε)
theorem completedXiAbsorber_eq_completedRiemannZeta₀ (s : ℂ) :
    completedXiAbsorber (s * (1 - s)) = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)
theorem completedXiAbsorber_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedXiAbsorber (s * (1 - s)) = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s
```

#### 6B. `RiemannHypothesis/Research/EpsteinThetaInvolutionAndMellinBridge.lean` (813 lines)
- **Namespace:** `ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge`
- **Public Imports (L3–L4):** `RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge`, `RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge`
- **`LAW-4` Status:** **`ℝ`/`ℂ` Analytic** (permitted in `RiemannHypothesis/Research/`; baselined with `lia = 4` at L119, L207, L294, L460 — safe to import from new zero-debt modules).
- **Supporting Upstream Signature (`RealThetaKernelAndAntiderivFTC.lean` L23–L25):**
  `def IsRealCharLift (D : ℕ) (χ : DirichletCharacter ℂ D) (χZ : ℤ → ℤ) : Prop := (∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod D)) ∧ (∀ n : ℤ, χZ n = 0 ∨ χZ n = 1 ∨ χZ n = -1)`.
- **Verified Public API:**

```lean
-- L53–L76: Epstein polynomial series, scaled WaveSet-Lambert g(u), class-number constants
noncomputable def epsteinPolySeries (D : ℕ) (χZ : ℤ → ℤ) (P : ℝ → ℝ) (u : ℝ) : ℝ
noncomputable def epsteinWaveG (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ
noncomputable def epsteinWaveGDeriv (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ
noncomputable def epsteinWaveGDeriv2 (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ
noncomputable def epsteinClassConstantC (D : ℕ) (χZ : ℤ → ℤ) : ℝ  -- -2 * g'(0)
noncomputable def epsteinClassNumberH (D : ℕ) (wD : ℝ) (χZ : ℤ → ℤ) : ℝ

-- L78–L163: Divisor-sum compatibility & local summability bounds
theorem quadDivisorSum_eq_epsteinDivisorSum (χZ : ℤ → ℤ) (k : ℕ) : ...
theorem epsteinWaveG_eq_polySeries (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ...
theorem summable_nat_pow_exp_neg_lin (d : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) : ...
theorem epsteinPolySeries_local_bound {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ} ... : ...

-- L284–L338: Elementary C² ODE & decay bounds
theorem epsteinWaveG_hasDerivAt_ode_and_decay {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) : ...

-- L343–L396: Universal Epstein Theta Involution across ALL odd real primitive ℚ(√-D)
theorem epsteinWaveG_involution {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (u : ℝ) :
    epsteinWaveG D χZ u - epsteinWaveG D χZ (-u) =
      epsteinClassConstantC D χZ * (Real.exp (-(u / 2)) - Real.exp (u / 2))

-- L450–L807: Exact Fubini convolution + Legendre Gamma duplication to (-ζ(σ)) * L(χ, σ)
theorem integral_dedekindQuadExpKernel_cosh_eq_zeta_L {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) ≤ σ) (hσ_lt : σ < 1) :
    0 < (-riemannZeta (σ : ℂ)).re ∧
    (-riemannZeta (σ : ℂ)).im = 0 ∧
    IntegrableOn (fun u : ℝ => dedekindQuadExpKernel D χZ u * Real.cosh ((σ - 1 / 2) * u)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh ((σ - 1 / 2) * u)) =
      σ * (1 - σ) * Real.sqrt (D : ℝ) * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ *
        (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re
```

---

## 3. Build Discovery (`lakefile.toml`) & Hygiene Audit Contract (`audit_eft_skeleton_and_hygiene.py`)

### 3.1 How New `RiemannHypothesis/Research/*.lean` Files Are Discovered
- There is **NO** `RiemannHypothesis/Research/RiemannHypothesisResearch.lean` or `RiemannHypothesis/Research.lean` root aggregator file on disk (verified: `0` root aggregator files; `294` active `.lean` files live directly under `RiemannHypothesis/Research/`).
- Discovery is handled purely by **`lakefile.toml` L101–L105**:
  ```toml
  # Opt-in Stage 10 GRH Research Extensions (NEVER in defaultTargets):
  [[lean_lib]]
  name = "RiemannHypothesisResearch"
  roots = ["RiemannHypothesis.Research"]
  globs = ["RiemannHypothesis.Research.+"]
  ```
- Any new file placed at `RiemannHypothesis/Research/<Stem>.lean` is **automatically discovered** by `lake build RiemannHypothesisResearch` or individually via `lake build RiemannHypothesis.Research.<Stem>` / `lake env lean -D warningAsError=true RiemannHypothesis/Research/<Stem>.lean`, with **zero edits** to `lakefile.toml` (which is SHA-256 / structurally protected by `audit_eft_skeleton_and_hygiene.py` L1122–L1201).

### 3.2 Exact Enforcement Rules in `Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py` (`v1.16.0`)

`run_audit` skips `RESEARCH_SUBTREE_PREFIXES = {("Goldbach", "Research"), ("Goldbach", "AnalyticLegacy"), ("TwinPrimes", "Research"), ("RiemannHypothesis", "Research")}` in the 159-module canonical check (L619–L624, L1037–L1038) and audits them in **`run_research_audit`** (L893–L994, triggered by `--audit-research`):

1. **Zero-Tolerance Hard Blocks (executable code, post comment/string stripping, L930–L939):**
   - Bare `#print axioms` (must never appear in library/research `.lean` files; centralize in `AxiomAudit.lean`).
   - `RESEARCH_ZERO_TOLERANCE_TOKENS` (L664–L673): `sorry`, `admit`, `native_decide`, `bv_decide`, `grind`, `sorryAx`, `ofReduceBool`, `trustCompiler`.
   - Custom `axiom` declarations (`^\s*(?:private |protected )?axiom\b`).
   - Legacy namespaces/imports (`ESZeros`, `ES_Zeros`, `FiveUP`, `FiberSpace`).
2. **`LAW-4` Transitive `ℝ`/`ℂ` Gate (L941–L945):**
   - Enforced **exclusively** on `Goldbach/Research/` and `TwinPrimes/Research/`.
   - **`RiemannHypothesis/Research/` is explicitly exempt from the discrete-only gate** and may freely import `ℝ`/`ℂ`, `Mathlib.Analysis.*`, `Topologies.ComplexExtensionTopology`, `Operations.ReciprocityRules.ComplexReciprocalRules`, and `RiemannHypothesis.ComplexBridge.*`.
   - *(Note: If any new discrete-only helper is meant to be shared with Goldbach/Twin later, keep it free of `ℝ`/`ℂ` like `EvenOmegaSquareAndPBExactFlicker.lean`.)*
3. **Zero-Debt Ratchet for Unbaselined (All New) Files (L674–L681, L947–L975):**
   - Baseline file: `Tracking/Build_Audits/research_legacy_baseline_v1_15_3.json` (`520` total scanned files, `271` baselined with legacy debt, `249` zero-debt).
   - Tracked ratchet metrics (`RESEARCH_RATCHET_TOKENS` + line cap):
     - `lia`, `omega`, `decide`, `maxHeartbeats`, `maxRecDepth` (count in executable code)
     - `lines_gt_900` (`1` if `line_count > 900`, else `0`; project `GEMINI.md` convention keeps files strictly `< 900` lines)
   - **Any new file (absent from `research_legacy_baseline_v1_15_3.json`) MUST have `0` debt across ALL 6 metrics** — a single `lia`, `omega`, `decide`, `maxHeartbeats`, `maxRecDepth`, or line count `> 900` triggers `Research ratchet failure (...)` and fails the audit!
   - Importing a baselined file (such as `EpsteinThetaInvolutionAndMellinBridge.lean`, which carries `lia = 4`) does **not** transfer its ratchet debt to the importer, because token counts are per-file.
4. **Lean 4.36 Module Header & Public Imports:**
   - Although `run_research_audit` does not regex-check `module` / `public import` / `@[expose] public section` on research files (that regex block at L1268–L1291 runs only on the 159 canonical modules), **294 / 294** existing `RiemannHypothesis/Research/*.lean` files use the Lean 4.36 module skeleton (`module`, `public import ...`, `set_option autoImplicit false`, `namespace ExactFlickerTheorem.RiemannHypothesis.Research.<Stem>`, `@[expose] public section`, ..., `end`, `end ExactFlickerTheorem.RiemannHypothesis.Research.<Stem>`).
   - Every new file MUST use this exact header so Lean 4.36 exposes definitions/theorems to downstream `public import`s and obeys `[leanOptions] autoImplicit = false`.
   - For maximal `GEMINI.md` cleanliness (matching canonical modules), also keep `0` occurrences of forbidden tokens inside comments/docstrings.

---

## 4. Explicit Map of the `Ω = 2` Seam Between Integer Space `ℤ` and Imaginary Space `iℤ ⊂ ℤ[i] ↪ ℂ`

Depth **`Ω(n) = 2`** is the unique structural hinge where (a) composite modular zero-fibers vanish, (b) negative-ray homogeneous factorization breaks and forces an exact `90°` lift into imaginary space `iℤ`, (c) the `sAmp` slot of `GaussCanonicalRSC` isolates pure imaginary roots `±iT` while keeping real spines `rSpine = cPhase = 1`, and (d) the sub-cubic rough Exact Flicker polynomial collapses `100%` onto `SQ-A ⊔ P-2` (`Ω = 2`).

| Layer & Module | Exact Verified Theorem / Declaration | Mathematical Role at the `Ω = 2` Seam |
|---|---|---|
| **1. Modular Signature Boundary** (`#011` T7 L320 + `#012` T6 L59, **T8 L113–L191**) | `t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero`: `fmsPmsZeroSurplus n = 0 ↔ bigOmega n = 2` (for composite `n ≥ 2`) | Exact characterization of `Ω(n) = 2` purely via **modular signatures**: `FMS` and `PMS` zero-sets coincide (`compositeZeroFiberSet n = ∅`, `τ(n) = ω(n) + 2`) **iff** `n` is a prime square `p²` (`ω = 1, Ω = 2`) or distinct semiprime `p·q` (`ω = 2, Ω = 2`). Every deeper depth `Ω ≥ 3` creates composite zero-fibers (`Σ₀(n) > 0`). |
| **2. Signed Quotient & Dual-Clock Isolation** (`#130` L83–L115, L119–L184) | `signed_neg_zero_phase_carry`, `second_clock_projects_to_first_clock`, `pure_sqa_iff_r2_zero_and_natAbs_q2_eq_one` | Lifts `FMS` across `!0` into `{Q_ℤ, r_ℕ}` without losing quotient sign (`GUARD-44`): pure `SQ-A` (`±p²`, `Ω = 2`) is uniquely isolated on the second clock by `r₂(x) = 0 ∧ |Q₂(x)| = 1` with sign-preserving reflection `-(Q·F) ↦ (-Q, 0)`. |
| **3. Negative-Grid Failure & Quarter-Turn Rotor** (`#146` L68–L95, L304–L371, L401–L442) | `negGridRealizabilityOf` (`.negImaginaryForcedEven`), `omegaQuarterTurnRotor_sq_eq_liouville_and_mod4`, `neg_grid_homogeneous_iff_odd_bigOmega`, `neg_semiprime_quotient_exits_neg_grid` | **The exact `ℤ → iℤ` bifurcation:** by `V4-N01`, a negative integer `-n` admits a homogeneous negative prime-factor product `∏(-q_r) = -n` **iff** `Ω(n)` is **odd** (`1, 3, 5, ...`). At the minimal even composite depth **`Ω = 2`**, `-p·q` and `-p²` fall into `.negImaginaryForcedEven`: dividing `-pq` by `-p` exits to `+q > 0` (`V4-N02`), while the quarter-turn rotor assigns each prime factor `+i` (`i^1 = (0, 1)`), so **two** turns land at `i^2 = (-1, 0)` (`(i·p)(i·q) = (-p·q, 0)`), whose square recovers Liouville `R² = ((-1)^Ω, 0)`. |
| **4. Forced Imaginary Square-Amplitude Bridge** (`#139` L29–L107, L139–L193) | `GaussCanonicalRSC` (`rSpine, cPhase : ℤ`, `sAmp : GaussInt`), `no_real_int_pure_square_for_neg_pseudoprime`, `neg_pseudosquare_forces_pure_imag_sAmp`, `neg_pseudosquare_restores_chi4_minus_one` | Specializing `Ω = 2` to pure squares `±T²`: real integers cannot solve `1 · S² · 1³ = -T²`; inside `GaussCanonicalRSC`, `evalGaussRSC g = (-T², 0)` **iff** `sAmp.re = 0 ∧ sAmp.im² = T²` (`sAmp = ±iT ∈ iℤ`). Simultaneously, `-T²` restores the missing `χ₄ = -1` and `11 mod 12` (`R11`) channels absent from `+T²` (`χ₄ = +1`, `R1`). |
| **5. Complex & Spectral Lift** (`#129` L243, `#015` L62, `#141` L34–L80, `#148` L31–L87, `#085` L267–L341) | `discrete_neg_square_absorber`, `gaussIntToComplex`, `spectralAbsorberA_critical_line_isomorphism`, `quarter_turn_euler_factor_identity`, `bangZeroCircleSwitch_fixed_iff_neg_sq_absorber` | `gaussIntToComplex : ℤ[i] →+* ℂ` pushes the `Ω = 2` imaginary amplitude `±iT` onto the imaginary axis of `ℂ`, where: (i) `#085` `J_R(z) = -R²/z` fixes precisely `z = ±iR` (`z² = -R²`); (ii) `#148` turns `1/(1 - i z_p)` into `(1 + i z_p)/(1 + z_p²)` (flipping the `Ω = 2` square Euler denominator `1 - z_p² ↦ 1 + z_p²`); (iii) `#141` maps `z² < 0` on `#122` `spectralAbsorberA z = 1/4 - z²` bijectively to the Riemann critical line `Re(s) = 1/2` (`z = i t, t ≠ 0`). |
| **6. Sub-Cubic Rough Exact Flicker Boundary** (`EvenOmegaSquareAndPBExactFlicker` L317–L529, L731–L782) | `wavesetFlicker_walshHadamard_and_evenOmega_partition`, `sub_cubic_rough_composite_pure_group1_or_group2a` | In the pure-discrete WaveSet flicker polynomial, `evOmegaParity` extracts `(-1)^Ω(X)` and partitions all even-`Ω` composites into `PS_SQ ⊔ EvenΩ-PB ⊔ MixedEvenΩ`. Below the cubic horizon (`n < q_next³`), **100%** of rough composites collapse strictly onto **`Ω = 2`**: either Group 1a (`SQ-A = PS_SQ`, `k=0, B=1, ℓ=0`) or Group 2a (`PureP(2) = P-2 ⊂ EvenΩ-PB`, `k=2, B=0, ℓ=0`) — precisely the two `Σ₀(n) = 0` branches of `#012` T8, and the exact discrete counterpart of `zEFT5Marker χ 1 s 0 1 0 1 1 = L(χ², 2s)` and `zEFT5Marker χ 1 s 1 0 0 1 1 = kFreeLFunctionContinuation χ 2 s` in Group 5B! |

---

## 5. Immediate Authoring Guardrails for New Modules in `RiemannHypothesis/Research/`

1. **Zero-Debt Discipline:** Every new file in `RiemannHypothesis/Research/` is unbaselined and MUST satisfy: `≤ 900` lines (`< 900` preferred), `0` `lia`, `0` `omega`, `0` `decide`, `0` `grind`, `0` `sorry`/`admit`/`native_decide`/`bv_decide`, `0` custom `axiom`, `0` `#print axioms`, `0` `maxHeartbeats`/`maxRecDepth`.
2. **Header Convention:** Start every new file with `module`, explicit `public import`s (omitting `ExactFlickerTheorem.`), `set_option autoImplicit false`, `namespace ExactFlickerTheorem.RiemannHypothesis.Research.<Stem>`, `@[expose] public section`, closing with `end` and `end ExactFlickerTheorem.RiemannHypothesis.Research.<Stem>`.
3. **Clean Import Fan-In:** All 12 audited modules (plus `#141` and `#148`) can be imported cleanly into `RiemannHypothesis/Research/` without any circularity or `LAW-4` violation, while canonical modules `#001`–`#159` and `lakefile.toml` remain completely untouched.
