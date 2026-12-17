import Topologies.EuclideanFractionSignatures
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import ExactSpecies.RSC_canonicalDefinitions
import Topologies.Domains.SignedIntegerDomains
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LosslessEuclideanEulerFractionQAMFPSKBridge

open Finset
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (FractionPair EuclideanFractionSignature MixedRadixPlace
   euclideanFractionSigExec reconstructUnreducedPairExec
   ef02_euclidean_scaleGcd_eq_gcd ef05_euclidean_unreduced_roundtrip
   factorialAnchor factorialAnchor_prod mixedRadixPlaceExec partialValueQ
   ef12_mixedRadix_fd2_exact_identity ef14_mixedRadix_zero_rem_exact_rat)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness mkWaveShearQuotientWitness)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (IndexedRSC5Tuple indexedRSC5Of)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt gaussNormSq)

/-!
# Lossless `#150` Euclidean & Factorial-Anchor (Euler) Fraction QAM / FPSK & `5UPCL-EF` (`v3.73.0`)

Pure discrete `ℕ` / `ℤ` / `ℚ` (`0` `ℝ`/`ℂ` imports, `0` forbidden tokens, `0` overrides).

Upgrades the QAM / FPSK and `5UPCL` I/Q pipeline onto `#150` `EuclideanFractionSignatures`:
  1. **Lossless `EFQAMSymbol` & Cayley Residual Locks 3–4:**
     Encodes unreduced complex rational `(I, Q)` pairs via `#150` `(headStep, tailSteps, scaleGcd)`
     with exact bit-for-bit unreduced round-trip (`0` quantization loss, `scaleGcd` preserved),
     proves full `#150` `scaleGcd = 1` irreducibility on primitive `#085` Cayley rational angles
     `((u² - v²)/(u² + v²), 2uv/(u² + v²))`, and proves Lock 4 exact lossless Weierstrass inverse
     recovery `sin/(1 + cos) = v/u` (`gcd(2uv, 2u²) = 2u`).
  2. **Lossless Factorial-Anchor (Euler-Fraction) `EulerFracFPSKRecord`:**
     Wires `#150` `factorialAnchor` terminating Euler fractions (`rem = 0` at depth `m` for any
     denominator dividing `m!`) directly onto `#013` `WaveShearQuotientWitness`, `#026`
     `IndexedRSC5Tuple`, and `GaussInt` with zero-collision injectivity & prime-bank divisibility lock.
  3. **Exact `8 × 8` Integer Sequency-WHT (`H8`) & Lossless `5UPCL-EF` `(Q, r)` I/Q Codec:**
     Proves `H8 · H8ᵀ = 8 · I₈` over `ℤ`, exact integer Parseval conservation `∑ Y_b² = 8 ∑ x_i²`,
     and bit-exact lossless `(Q, r)` round-trip (`0` EVM loss, `0` `L5` zero-flattening).
-/

-- ============================================================================
-- Section 1: Lossless `#150` Euclidean-Fraction QAM & Cayley Lock 4
-- ============================================================================

/-- Lossless pure-discrete QAM symbol carrying scale-preserving `#150` Euclidean `(Q, r)` signatures. -/
structure EFQAMSymbol where
  sigI : EuclideanFractionSignature
  sigQ : EuclideanFractionSignature
  deriving DecidableEq, Repr

/-- Encode an unreduced complex rational I/Q pair `(xI, xQ)` into a lossless `EFQAMSymbol`. -/
def encodeEFQAM (xI xQ : FractionPair) : EFQAMSymbol :=
  { sigI := euclideanFractionSigExec xI, sigQ := euclideanFractionSigExec xQ }

/-- Decode an `EFQAMSymbol` back into its exact unreduced `((uI, vI), (uQ, vQ))` coordinates. -/
def decodeEFQAM (sym : EFQAMSymbol) : Option ((ℤ × ℕ) × (ℤ × ℕ)) :=
  match reconstructUnreducedPairExec sym.sigI.headStep sym.sigI.tailSteps sym.sigI.scaleGcd,
        reconstructUnreducedPairExec sym.sigQ.headStep sym.sigQ.tailSteps sym.sigQ.scaleGcd with
  | some pI, some pQ => some (pI, pQ)
  | _, _ => none

/-- **Lossless `#150` EF-QAM Bit-Exact Round-Trip (`0` EVM Loss, `scaleGcd` Preserved):** -/
theorem efQAM_lossless_roundtrip (xI xQ : FractionPair) :
    decodeEFQAM (encodeEFQAM xI xQ) = some ((xI.u, xI.v), (xQ.u, xQ.v)) ∧
    (encodeEFQAM xI xQ).sigI.scaleGcd = Int.gcd xI.u xI.v ∧
    (encodeEFQAM xI xQ).sigQ.scaleGcd = Int.gcd xQ.u xQ.v := by
  refine ⟨?_, ef02_euclidean_scaleGcd_eq_gcd xI, ef02_euclidean_scaleGcd_eq_gcd xQ⟩
  unfold decodeEFQAM encodeEFQAM
  rw [ef05_euclidean_unreduced_roundtrip xI, ef05_euclidean_unreduced_roundtrip xQ]

/-- **Zero-Collision Injectivity of Lossless `encodeEFQAM` (preserving unreduced scales):** -/
theorem efQAM_encode_injective {xI₁ xQ₁ xI₂ xQ₂ : FractionPair}
    (h : encodeEFQAM xI₁ xQ₁ = encodeEFQAM xI₂ xQ₂) :
    (xI₁.u, xI₁.v) = (xI₂.u, xI₂.v) ∧ (xQ₁.u, xQ₁.v) = (xQ₂.u, xQ₂.v) := by
  have h1 := (efQAM_lossless_roundtrip xI₁ xQ₁).1
  have h2 := (efQAM_lossless_roundtrip xI₂ xQ₂).1
  rw [h] at h1
  have heq : ((xI₁.u, xI₁.v), (xQ₁.u, xQ₁.v)) = ((xI₂.u, xI₂.v), (xQ₂.u, xQ₂.v)) :=
    Option.some.inj (h1.symm.trans h2)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- **Cayley Residual Lock 3 (General Primitive Angle Irreducibility & Rational Unit Circle):**
For any coprime opposite-parity `(u, v : ℕ)` (`0 < u`, `v ≤ u`, `Nat.Coprime u v`, `Odd (u - v)`),
BOTH `cos θ = (u² - v²)/(u² + v²)` and `sin θ = (2uv)/(u² + v²)` are automatically irreducible
(`#150` `scaleGcd = 1`) and satisfy `cos² θ + sin² θ = 1` identically in `ℚ`. -/
theorem cayleyAngle_lock3_irreducible_and_circle {u v : ℕ}
    (hu : 0 < u) (hvu : v ≤ u) (hcop : Nat.Coprime u v) (hodd : Odd (u - v)) :
    (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 ∧
    (((u : ℚ) ^ 2 - (v : ℚ) ^ 2) / ((u : ℚ) ^ 2 + (v : ℚ) ^ 2)) ^ 2 +
      ((2 * (u : ℚ) * (v : ℚ)) / ((u : ℚ) ^ 2 + (v : ℚ) ^ 2)) ^ 2 = 1 ∧
    Nat.Coprime (u ^ 2 - v ^ 2) (u ^ 2 + v ^ 2) ∧
    Nat.Coprime (2 * u * v) (u ^ 2 + v ^ 2) := by
  have hv2 : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu 2
  have hpyth : (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by
    have hZ : (((u ^ 2 - v ^ 2 : ℕ) : ℤ)) ^ 2 + (2 * (u : ℤ) * (v : ℤ)) ^ 2 =
        ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) ^ 2 := by
      rw [Nat.cast_sub hv2]; push_cast; ring
    exact_mod_cast hZ
  have hQ : (((u : ℚ) ^ 2 - (v : ℚ) ^ 2) / ((u : ℚ) ^ 2 + (v : ℚ) ^ 2)) ^ 2 +
      ((2 * (u : ℚ) * (v : ℚ)) / ((u : ℚ) ^ 2 + (v : ℚ) ^ 2)) ^ 2 = 1 := by
    have hupos : (0 : ℚ) < (u : ℚ) := Nat.cast_pos.mpr hu
    have hden : (u : ℚ) ^ 2 + (v : ℚ) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hodd_sum : Odd (u ^ 2 + v ^ 2) := by
    have hodd_add : Odd (u + v) := by
      rcases hodd with ⟨k, hk⟩
      refine ⟨k + v, ?_⟩
      have := Nat.sub_add_cancel hvu; linarith
    have hmul_odd : Odd ((u - v) * (u + v)) := hodd.mul hodd_add
    have hdiff_sq : (u - v) * (u + v) = u ^ 2 - v ^ 2 := by
      have hZ : ((u - v : ℕ) : ℤ) * ((u + v : ℕ) : ℤ) = ((u ^ 2 - v ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hvu, Nat.cast_sub hv2]; push_cast; ring
      exact_mod_cast hZ
    rw [hdiff_sq] at hmul_odd
    rcases hmul_odd with ⟨k, hk⟩
    refine ⟨k + v ^ 2, ?_⟩
    have := Nat.sub_add_cancel hv2; linarith
  have hsum_pos : 0 < u ^ 2 + v ^ 2 := Nat.add_pos_left (pow_pos hu 2) (v ^ 2)
  have hno_p : ∀ p : ℕ, p.Prime → p ∣ u ^ 2 + v ^ 2 → p ≠ 2 ∧ (p ∣ u ↔ p ∣ v) := by
    intro p hp hpd
    have hne2 : p ≠ 2 := by
      intro h2; rw [h2] at hpd
      rcases hodd_sum with ⟨k, hk⟩; rcases hpd with ⟨m, hm⟩
      have hmod := congrArg (· % 2) (hk.symm.trans hm); simp at hmod
    refine ⟨hne2, ⟨fun hpu => ?_, fun hpv => ?_⟩⟩
    · exact hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpu (by norm_num))).mp hpd)
    · exact hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hpv (by norm_num))).mp hpd)
  refine ⟨hpyth, hQ, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd (u ^ 2 - v ^ 2) (u ^ 2 + v ^ 2)
    have hg_ge2 : 2 ≤ g := by
      have hg0 : g ≠ 0 := fun h0 => Nat.ne_of_gt hsum_pos (Nat.gcd_eq_zero_iff.mp h0).2
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hg0) with h1 | hlt
      · exact absurd h1.symm hne
      · exact hlt
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp1 : p ∣ u ^ 2 - v ^ 2 := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ u ^ 2 + v ^ 2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    obtain ⟨hne2, hiff⟩ := hno_p p hp hp2
    have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have hsum2 : (u ^ 2 - v ^ 2) + (u ^ 2 + v ^ 2) = 2 * u ^ 2 := by
      have := Nat.sub_add_cancel hv2; linarith
    have hpu : p ∣ u := hp.dvd_of_dvd_pow ((hcop2p.symm).dvd_of_dvd_mul_left (hsum2 ▸ dvd_add hp1 hp2))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu (hiff.mp hpu))
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd (2 * u * v) (u ^ 2 + v ^ 2)
    have hg_ge2 : 2 ≤ g := by
      have hg0 : g ≠ 0 := fun h0 => Nat.ne_of_gt hsum_pos (Nat.gcd_eq_zero_iff.mp h0).2
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hg0) with h1 | hlt
      · exact absurd h1.symm hne
      · exact hlt
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp1 : p ∣ 2 * u * v := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ u ^ 2 + v ^ 2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    obtain ⟨hne2, hiff⟩ := hno_p p hp hp2
    have hcop2p : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
      hne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have hpuv : p ∣ u * v := (hcop2p.symm).dvd_of_dvd_mul_left (by simpa [mul_assoc] using hp1)
    rcases hp.dvd_mul.mp hpuv with hpu | hpv
    · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu (hiff.mp hpu))
    · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hiff.mpr hpv) hpv)

/-- **Cayley Residual Lock 4 — Exact Lossless Weierstrass Inverse (`sin/(1 + cos) = v/u`):**
From `(cNum, sNum, den) = (u² - v², 2uv, u² + v²)`, the `#150` `scaleGcd` of `(sNum, den + cNum)`
equals `2 * u` identically, and dividing out recovers `(v, u)` bit-for-bit with zero floats! -/
theorem cayleyAngle_lock4_lossless_weierstrass_inverse {u v : ℕ}
    (hu : 0 < u) (hvu : v ≤ u) (hcop : Nat.Coprime u v) :
    let cNum := u ^ 2 - v ^ 2
    let sNum := 2 * u * v
    let den := u ^ 2 + v ^ 2
    let invDen := den + cNum
    have hinvPos : 0 < invDen := by
      dsimp only [invDen, den, cNum]
      exact Nat.add_pos_left (Nat.add_pos_left (pow_pos hu 2) _) _
    (euclideanFractionSigExec ⟨(sNum : ℤ), invDen, hinvPos⟩).scaleGcd = 2 * u ∧
    sNum / (2 * u) = v ∧ invDen / (2 * u) = u ∧
    ((sNum : ℚ) / (invDen : ℚ)) = (v : ℚ) / (u : ℚ) := by
  dsimp only
  have hv2 : v ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hvu 2
  have hinv_eq : u ^ 2 + v ^ 2 + (u ^ 2 - v ^ 2) = 2 * u * u := by
    have := Nat.sub_add_cancel hv2; linarith [show 2 * u * u = 2 * u ^ 2 by ring]
  have h2u_pos : 0 < 2 * u := by linarith
  have hgcd : (euclideanFractionSigExec ⟨((2 * u * v : ℕ) : ℤ), u ^ 2 + v ^ 2 + (u ^ 2 - v ^ 2),
      Nat.add_pos_left (Nat.add_pos_left (pow_pos hu 2) _) _⟩).scaleGcd = 2 * u := by
    rw [ef02_euclidean_scaleGcd_eq_gcd]
    simp only [Int.gcd, Int.natAbs_natCast, hinv_eq]
    rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
  refine ⟨hgcd, Nat.mul_div_right v h2u_pos, by rw [hinv_eq]; exact Nat.mul_div_right u h2u_pos, ?_⟩
  rw [hinv_eq]
  have huQ : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu)
  push_cast
  field_simp [huQ]

-- ============================================================================
-- Section 2: Lossless `#150` `factorialAnchor` (Euler-Fraction) FPSK Carrier
-- ============================================================================

/-- Lossless pure-discrete Factorial-Anchor (Euler-Fraction) FPSK record unifying
`#150` `factorialAnchor`, `#013` `(t_wave, r_slot, u_cof, rem)`, `#026` 5-tuple, and `GaussInt`. -/
structure EulerFracFPSKRecord where
  anchorDepth : ℕ
  eulerPlace : MixedRadixPlace
  t_wave : ℕ
  r_slot : ℕ
  u_cof : ℕ
  rem : ℕ
  species5 : IndexedRSC5Tuple
  gaussPt : GaussInt
  normSq : ℤ
  deriving DecidableEq, Repr

/-- Canonical constructor of `EulerFracFPSKRecord` at factorial anchor `m!`, probe `d`, and integer `n`. -/
def mkEulerFracFPSKRecord (m d n : ℕ) : EulerFracFPSKRecord :=
  let W := m.factorial
  let x : FractionPair := ⟨(n : ℤ), W, Nat.factorial_pos m⟩
  let z : GaussInt := ⟨(n / W : ℤ), (n % W : ℤ)⟩
  { anchorDepth := m
    eulerPlace := mixedRadixPlaceExec factorialAnchor x m
    t_wave := n / W
    r_slot := n % W
    u_cof := n / d
    rem := n % d
    species5 := indexedRSC5Of n
    gaussPt := z
    normSq := gaussNormSq z }

/-- **Exact Factorial-Anchor Euler-Fraction Termination (`rem = 0` at Depth `m`):**
For ANY numerator `u : ℤ` and denominator `m!`, `#150` `mixedRadixPlaceExec factorialAnchor`
terminates identically at depth `m` (`rem = 0`, `partialNum = u`, `partialValueQ = u / m!`). -/
theorem eulerFracFPSK_terminates_at_factorial_depth (u : ℤ) (m : ℕ) :
    let x : FractionPair := ⟨u, m.factorial, Nat.factorial_pos m⟩
    let P := mixedRadixPlaceExec factorialAnchor x m
    P.rem = 0 ∧ P.partialNum = u ∧ partialValueQ P = Rat.divInt u (m.factorial : ℤ) := by
  dsimp only
  set x : FractionPair := ⟨u, m.factorial, Nat.factorial_pos m⟩
  set P := mixedRadixPlaceExec factorialAnchor x m
  have hfd2 := ef12_mixedRadix_fd2_exact_identity factorialAnchor x m
  dsimp only at hfd2
  rw [factorialAnchor_prod] at hfd2
  have hrem_lt : P.rem < m.factorial := by
    have hlt := (ef14_mixedRadix_zero_rem_exact_rat factorialAnchor x m)
    clear hlt
    have hpos : 0 < m.factorial := Nat.factorial_pos m
    change (mixedRadixPlaceExec factorialAnchor x m).rem < x.v
    cases m with
    | zero =>
      simp only [mixedRadixPlaceExec]
      exact (Topologies.EuclideanFractionSignatures.ef01_signedQRPair_spec x).2
    | succ k =>
      exact (Topologies.EuclideanFractionSignatures.ef10_mixedRadix_digit_bound factorialAnchor x k).2
  have hdvd : (m.factorial : ℤ) ∣ (P.rem : ℤ) := ⟨u - P.partialNum, by linarith⟩
  have hrem0 : P.rem = 0 := by
    have hnat : m.factorial ∣ P.rem := Int.natCast_dvd_natCast.mp hdvd
    exact Nat.eq_zero_of_dvd_of_lt hnat hrem_lt
  have hnum : P.partialNum = u := by
    rw [hrem0, Int.natCast_zero, Int.add_zero] at hfd2
    have hposZ : (m.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos m))
    exact mul_right_cancel₀ hposZ (by linarith)
  have hrat := (ef14_mixedRadix_zero_rem_exact_rat factorialAnchor x m hrem0).1
  exact ⟨hrem0, hnum, hrat⟩

/-- **Zero-Collision Injectivity & `#013` Wave-Shear Alignment of `EulerFracFPSKRecord`:** -/
theorem eulerFracFPSK_injective_and_waveShear_aligned {m d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (mkEulerFracFPSKRecord m d) ∧
    (∀ n : ℕ, (mkEulerFracFPSKRecord m d n).eulerPlace.partialNum = (n : ℤ) ∧
      (mkEulerFracFPSKRecord m d n).eulerPlace.rem = 0) ∧
    (∀ n : ℕ, ∃ W : WaveShearQuotientWitness,
      W.A = m.factorial ∧ W.d = d ∧ W.cardinal = n ∧
      W.t_wave = (mkEulerFracFPSKRecord m d n).t_wave ∧
      W.r_slot = (mkEulerFracFPSKRecord m d n).r_slot ∧
      W.u_cof = (mkEulerFracFPSKRecord m d n).u_cof ∧
      W.rem = (mkEulerFracFPSKRecord m d n).rem) := by
  have hterm : ∀ n : ℕ, (mkEulerFracFPSKRecord m d n).eulerPlace.partialNum = (n : ℤ) ∧
      (mkEulerFracFPSKRecord m d n).eulerPlace.rem = 0 := fun n => by
    have h := eulerFracFPSK_terminates_at_factorial_depth (n : ℤ) m
    exact ⟨h.2.1, h.1⟩
  refine ⟨fun n₁ n₂ heq => ?_, hterm, fun n => ?_⟩
  · have h1 := (hterm n₁).1
    have h2 := (hterm n₂).1
    have hp : (mkEulerFracFPSKRecord m d n₁).eulerPlace.partialNum =
        (mkEulerFracFPSKRecord m d n₂).eulerPlace.partialNum :=
      congrArg (fun r => r.eulerPlace.partialNum) heq
    exact Int.ofNat.inj (h1.symm.trans (hp.trans h2))
  · have hWpos : 1 ≤ m.factorial := Nat.factorial_pos m
    obtain ⟨W, hWA, hWd, hWc, hqr⟩ := mkWaveShearQuotientWitness m.factorial hWpos d hd n
    have h1 := hWc; unfold WaveShearQuotientWitness.cardinal at h1; rw [hWA] at h1
    have hrlt : W.r_slot < m.factorial := hWA ▸ W.hr_lt
    refine ⟨W, hWA, hWd, hWc, ?_, ?_, congrArg Prod.fst hqr, congrArg Prod.snd hqr⟩
    · have hdiv := congrArg (· / m.factorial) h1
      rwa [add_comm, Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt hrlt, zero_add] at hdiv
    · have hmod := congrArg (· % m.factorial) h1
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt] at hmod

/-- **Factorial-Anchor Euler-Fraction Prime-Bank Clearing Lock:**
If `scaleGcd (n / m!) = 1`, then `n` is automatically indivisible by EVERY prime `p ≤ m`. -/
theorem eulerFracFPSK_factorial_prime_bank_lock {m n : ℕ}
    (hg : (euclideanFractionSigExec ⟨(n : ℤ), m.factorial, Nat.factorial_pos m⟩).scaleGcd = 1) :
    ∀ p : ℕ, p.Prime → p ≤ m → ¬ p ∣ n := by
  rw [ef02_euclidean_scaleGcd_eq_gcd] at hg
  have hcop : Nat.Coprime n m.factorial := by simpa [Int.gcd, Nat.Coprime] using hg
  intro p hp hpm hpn
  have hpf : p ∣ m.factorial := Nat.dvd_factorial hp.pos hpm
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpf)

-- ============================================================================
-- Section 3: Exact `8 × 8` Integer Sequency-WHT (`H8`) & Lossless `5UPCL-EF`
-- ============================================================================

/-- Exact integer entries (`±1`) of the sequency-ordered `8 × 8` Walsh–Hadamard matrix `H8`. -/
def h8Entry (r c : Fin 8) : ℤ :=
  match r.val, c.val with
  | 0, _ => 1
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 => 1 | 1, _ => -1
  | 2, 0 | 2, 1 | 2, 6 | 2, 7 => 1 | 2, _ => -1
  | 3, 0 | 3, 1 | 3, 4 | 3, 5 => 1 | 3, _ => -1
  | 4, 0 | 4, 3 | 4, 4 | 4, 7 => 1 | 4, _ => -1
  | 5, 0 | 5, 3 | 5, 5 | 5, 6 => 1 | 5, _ => -1
  | 6, 0 | 6, 2 | 6, 5 | 6, 7 => 1 | 6, _ => -1
  | _, 0 | _, 2 | _, 4 | _, 6 => 1 | _, _ => -1

/-- Forward exact integer `8`-point Sequency-WHT: `Y_b = ∑_{i=0}^7 H8(b, i) * x_i`. -/
def h8Fwd (x : Fin 8 → ℤ) (b : Fin 8) : ℤ :=
  ∑ i : Fin 8, h8Entry b i * x i

/-- Exact `(Q, r)` `5UPCL-EF` split of spectral band `b`: `(Y_b / 8, Y_b % 8)`. -/
def fiveupclEFEncodeBand (x : Fin 8 → ℤ) (b : Fin 8) : ℤ × ℤ :=
  (h8Fwd x b / 8, h8Fwd x b % 8)

/-- Exact `5UPCL-EF` inverse reconstruction from `(Q, r)` spectral bands (no rounding!). -/
def fiveupclEFDecode (qr : Fin 8 → ℤ × ℤ) (i : Fin 8) : ℤ :=
  (∑ b : Fin 8, h8Entry b i * (8 * (qr b).1 + (qr b).2)) / 8

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, Fin.forall_iff_succ.mpr ⟨h1, Fin.forall_iff_succ.mpr ⟨h2,
    Fin.forall_iff_succ.mpr ⟨h3, Fin.forall_iff_succ.mpr ⟨h4, Fin.forall_iff_succ.mpr ⟨h5,
      Fin.forall_iff_succ.mpr ⟨h6, Fin.forall_iff_succ.mpr ⟨h7, fun i => i.elim0⟩⟩⟩⟩⟩⟩⟩⟩

/-- **Exact Integer `H8 · H8ᵀ = 8 · I₈` Orthogonality (Row & Column, Zero Floats):** -/
theorem h8_orthogonality_exact (r₁ r₂ : Fin 8) :
    (∑ k : Fin 8, h8Entry r₁ k * h8Entry r₂ k) = (if r₁ = r₂ then 8 else 0) ∧
    (∑ b : Fin 8, h8Entry b r₁ * h8Entry b r₂) = (if r₁ = r₂ then 8 else 0) := by
  revert r₁ r₂
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact forall_fin8 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- **Exact Integer `H8` Parseval Energy Conservation (`∑ Y_b² = 8 * ∑ x_i²`):** -/
theorem h8_parseval_exact (x : Fin 8 → ℤ) :
    (∑ b : Fin 8, (h8Fwd x b) ^ 2) = 8 * (∑ i : Fin 8, (x i) ^ 2) := by
  have hcol : ∀ i j : Fin 8, (∑ b : Fin 8, h8Entry b i * h8Entry b j) = if i = j then 8 else 0 :=
    fun i j => (h8_orthogonality_exact i j).2
  calc ∑ b : Fin 8, (h8Fwd x b) ^ 2
      = ∑ b : Fin 8, (∑ i : Fin 8, h8Entry b i * x i) * (∑ j : Fin 8, h8Entry b j * x j) := by
          refine Finset.sum_congr rfl fun b _ => ?_; unfold h8Fwd; ring
    _ = ∑ b : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, (h8Entry b i * h8Entry b j) * (x i * x j) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 8, ∑ j : Fin 8, (∑ b : Fin 8, h8Entry b i * h8Entry b j) * (x i * x j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ i : Fin 8, ∑ j : Fin 8, (if i = j then (8 : ℤ) else 0) * (x i * x j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcol i j]
    _ = ∑ i : Fin 8, 8 * (x i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · intro j _ hne; simp [hne.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = 8 * ∑ i : Fin 8, (x i) ^ 2 := by rw [Finset.mul_sum]

/-- **Bit-Exact Lossless `5UPCL-EF` `(Q, r)` Round-Trip Theorem (`0` EVM Loss, `0` `L5` Flattening):**
For EVERY integer 8-sample vector `x : Fin 8 → ℤ`, encoding into exact `(Q, r)` bands and decoding
via `fiveupclEFDecode` recovers `x i` identically for every `i : Fin 8`! -/
theorem fiveupcl_ef_lossless_qr_roundtrip (x : Fin 8 → ℤ) :
    (∀ b : Fin 8, 8 * (fiveupclEFEncodeBand x b).1 + (fiveupclEFEncodeBand x b).2 = h8Fwd x b ∧
      0 ≤ (fiveupclEFEncodeBand x b).2 ∧ (fiveupclEFEncodeBand x b).2 < 8) ∧
    (∀ i : Fin 8, fiveupclEFDecode (fiveupclEFEncodeBand x) i = x i) := by
  have hband : ∀ b : Fin 8, 8 * (fiveupclEFEncodeBand x b).1 + (fiveupclEFEncodeBand x b).2 = h8Fwd x b ∧
      0 ≤ (fiveupclEFEncodeBand x b).2 ∧ (fiveupclEFEncodeBand x b).2 < 8 := fun b =>
    ⟨Int.mul_ediv_add_emod (h8Fwd x b) 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  refine ⟨hband, fun i => ?_⟩
  unfold fiveupclEFDecode
  have hcol : ∀ j : Fin 8, (∑ b : Fin 8, h8Entry b i * h8Entry b j) = if i = j then 8 else 0 :=
    fun j => (h8_orthogonality_exact i j).2
  have hsum : ∑ b : Fin 8, h8Entry b i * (8 * (fiveupclEFEncodeBand x b).1 + (fiveupclEFEncodeBand x b).2) =
      8 * x i := by
    calc ∑ b : Fin 8, h8Entry b i * (8 * (fiveupclEFEncodeBand x b).1 + (fiveupclEFEncodeBand x b).2)
        = ∑ b : Fin 8, h8Entry b i * h8Fwd x b :=
            Finset.sum_congr rfl fun b _ => by rw [(hband b).1]
      _ = ∑ b : Fin 8, ∑ j : Fin 8, (h8Entry b i * h8Entry b j) * x j := by
            refine Finset.sum_congr rfl fun b _ => ?_
            unfold h8Fwd; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 8, (∑ b : Fin 8, h8Entry b i * h8Entry b j) * x j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin 8, (if i = j then (8 : ℤ) else 0) * x j :=
            Finset.sum_congr rfl fun j _ => by rw [hcol j]
      _ = 8 * x i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hne; simp [hne.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Int.mul_ediv_cancel_left (x i) (by norm_num : (8 : ℤ) ≠ 0)]

/-- **Full Complex I/Q Lossless `5UPCL-EF` Frame Theorem (`0` Complex EVM² & Exact Parseval):** -/
theorem fiveupcl_ef_complex_iq_lossless_and_zero_evm (xI xQ : Fin 8 → ℤ) :
    (∀ i : Fin 8,
      (fiveupclEFDecode (fiveupclEFEncodeBand xI) i - xI i) ^ 2 +
      (fiveupclEFDecode (fiveupclEFEncodeBand xQ) i - xQ i) ^ 2 = 0) ∧
    (∑ b : Fin 8, ((h8Fwd xI b) ^ 2 + (h8Fwd xQ b) ^ 2)) =
      8 * (∑ i : Fin 8, ((xI i) ^ 2 + (xQ i) ^ 2)) := by
  have hI := (fiveupcl_ef_lossless_qr_roundtrip xI).2
  have hQ := (fiveupcl_ef_lossless_qr_roundtrip xQ).2
  refine ⟨fun i => by rw [hI i, hQ i]; ring, ?_⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, h8_parseval_exact xI, h8_parseval_exact xQ]

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LosslessEuclideanEulerFractionQAMFPSKBridge
