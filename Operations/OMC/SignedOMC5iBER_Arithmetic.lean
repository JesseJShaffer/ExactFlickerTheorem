module

public import Operations.OMC.OMC5iBER_Definition
public import Topologies.SignedCoordinateGridTopology
public import Topologies.Domains.SignedIntegerDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic

@[expose] public section

open Topologies.Domains.SignedIntegerDomains
open Topologies.SignedModularSignatures
open Operations.ReciprocityRules.ModularComplementRules

-- ============================================================================
-- SECTION 1: GENERALIZED SIGNED OMC COMPLEMENT & `!0` DEFECT EQUIVALENCE
-- ============================================================================

/-- Generalized Signed OMC Complement `c_E(x) = E - x` on `ℤ`:
    - When `E = 2M > 0`, recovers standard Goldbach / MUR bilateral pairing `a + b = 2M`.
    - When `E = 0` (`!0` zero anchor), produces exact origin reflection `c_0(x) = -x`. -/
def signedOMCComplement (E x : ℤ) : ℤ := E - x

/-- `!0`-Anchored OMC Complement (`E = 0`). -/
def bangZeroOMCComplement (x : ℤ) : ℤ := signedOMCComplement 0 x

/-- Signed OMC Complement Fiber Entry preserving `{Q_ℤ, r_ℕ}`, `defect`, and `natAbs` carrier link. -/
structure SignedOMCComplementFiberEntry (q : ℕ) where
  coordVal : ℤ
  qr       : SignedQRSignature q
  defect   : ℕ
  natMag   : ℕ
  deriving DecidableEq, Repr

/-- Canonical builder for `SignedOMCComplementFiberEntry` with `!0` zero-modulus totalization. -/
def mkSignedOMCFiberEntry (E x : ℤ) (q : ℕ) : SignedOMCComplementFiberEntry q :=
  let c := signedOMCComplement E x
  let sig := signedQRSignatureOf c q
  { coordVal := c
    qr       := sig
    defect   := if q = 0 then 0 else (q - sig.remainder) % q
    natMag   := c.natAbs }

theorem signedOMCComplement_involutive (E x : ℤ) :
    signedOMCComplement E (signedOMCComplement E x) = x := by
  unfold signedOMCComplement; ring

theorem bangZeroOMCComplement_eq_neg (x : ℤ) :
    bangZeroOMCComplement x = -x := by
  unfold bangZeroOMCComplement signedOMCComplement; ring

/-- **Exact Identity Linking Positive OMC `defect` to `!0` Negative Modulo Coordinates:**
    For any `c : ℕ` and modulus `q ≥ 1`, the Euclidean remainder of its `!0` reflection
    `bangZeroOMCComplement c = -c` equals both `(q - c % q) % q` and `#084`'s `omcDefect c q`! -/
theorem bangZero_omc_remainder_eq_positive_defect (c q : ℕ) (hq : 1 ≤ q) :
    (signedQRSignatureOf (bangZeroOMCComplement (c : ℤ)) q).remainder = (q - c % q) % q ∧
    (signedQRSignatureOf (bangZeroOMCComplement (c : ℤ)) q).remainder = omcDefect c q := by
  have hq_pos : 0 < q := by linarith
  have hdm : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
  have hr_lt : c % q < q := Nat.mod_lt c hq_pos
  have h_eq : (signedQRSignatureOf (bangZeroOMCComplement (c : ℤ)) q).remainder = (q - c % q) % q := by
    rw [bangZeroOMCComplement_eq_neg]
    rcases Nat.eq_zero_or_pos (c % q) with hr0 | hr_pos
    · have hc_z : -(c : ℤ) = -(((c / q : ℕ) : ℤ) * (q : ℤ)) := by
        have hc_nat : c = (c / q) * q := by rw [hr0, add_zero, mul_comm] at hdm; exact hdm
        exact_mod_cast congrArg (fun n : ℕ => -(n : ℤ)) hc_nat
      rw [hc_z, signed_neg_zero_phase_carry ((c / q : ℕ) : ℤ) q hq_pos, hr0, Nat.sub_zero, Nat.mod_self]
    · have hc_z : -(c : ℤ) = -(((c / q : ℕ) : ℤ) * (q : ℤ) + ((c % q : ℕ) : ℤ)) := by
        have hc_nat : c = (c / q) * q + c % q := by rw [mul_comm] at hdm; exact hdm
        have hc_int : (c : ℤ) = ((c / q : ℕ) : ℤ) * (q : ℤ) + ((c % q : ℕ) : ℤ) := by exact_mod_cast hc_nat
        linarith
      rw [hc_z, signed_neg_nonzero_phase_carry ((c / q : ℕ) : ℤ) q (c % q) hr_pos hr_lt]
      dsimp only
      exact (Nat.mod_eq_of_lt (Nat.sub_lt hq_pos hr_pos)).symm
  exact ⟨h_eq, h_eq⟩

/-- **Generalized Signed OMC Modular Decomposition:**
    For every `E, x : ℤ` and modulus `q ≥ 1`, `(E - x) mod q = ((E mod q) + ((-x) mod q)) mod q`. -/
theorem signedOMCComplement_emod_eq_add_bangZero (E x : ℤ) (q : ℕ) :
    signedOMCComplement E x % (q : ℤ) =
      (E % (q : ℤ) + bangZeroOMCComplement x % (q : ℤ)) % (q : ℤ) := by
  rw [bangZeroOMCComplement_eq_neg]
  unfold signedOMCComplement
  rw [show E - x = E + (-x) by ring, Int.add_emod]

-- ============================================================================
-- SECTION 2: DISCRETE 4-BEAT `GaussInt` UNIT-CIRCLE ROTOR SWITCH (`|u|^2 = 1`)
-- ============================================================================

/-- Discrete Complex Unit-Circle Rotor on `GaussInt`:
    `unitCircleRotor k = i^k` steps around `{+1, +i, -1, -i}` in pure integer arithmetic (`0` `ℝ`/`ℂ`):
    - `k = 1`: rotates `+x` onto the `!0` vertical imaginary absorber axis `(0, x)`.
    - `k = 2`: switches `+x` (positive modulo coset) ↔ `-x` (restricted negative modulo coset). -/
def unitCircleRotor (k : ℕ) : GaussInt := gaussI ^ k

theorem unitCircleRotor_period_four (k : ℕ) :
    unitCircleRotor (k + 4) = unitCircleRotor k := by
  unfold unitCircleRotor
  rw [pow_add, gaussI_pow_four, mul_one]

theorem unitCircleRotor_normSq_eq_one (k : ℕ) :
    gaussNormSq (unitCircleRotor k) = 1 := by
  unfold unitCircleRotor
  induction k with
  | zero => unfold gaussNormSq; simp
  | succ m ih =>
    rw [pow_succ, gaussNormSq_mul, ih, one_mul]
    unfold gaussNormSq gaussI; norm_num

/-- Quarter-turn `k = 1` rotates `+x` onto the `!0` imaginary absorber axis `(0, x)`,
    whose square is exact negative square `-x^2`. -/
theorem unitCircleRotor_quarterTurn_to_bangZero_imag (x : ℤ) :
    unitCircleRotor 1 * ⟨x, 0⟩ = ⟨0, x⟩ ∧
    (unitCircleRotor 1 * ⟨x, 0⟩) ^ 2 = ⟨-(x * x), 0⟩ := by
  have h1 : unitCircleRotor 1 * ⟨x, 0⟩ = ⟨0, x⟩ := by
    unfold unitCircleRotor
    rw [pow_one]
    ext <;> (simp only [gaussI, gauss_mul_re, gauss_mul_im]; ring)
  refine ⟨h1, ?_⟩
  rw [h1, sq]
  ext <;> (simp only [gauss_mul_re, gauss_mul_im]; ring)

/-- Half-turn `k = 2` switches `+x` ↔ `bangZeroOMCComplement x = -x` cleanly inside `GaussInt`. -/
theorem unitCircleRotor_halfTurn_switches_bangZero_omc (x : ℤ) :
    unitCircleRotor 2 * ⟨x, 0⟩ = ⟨bangZeroOMCComplement x, 0⟩ ∧
    unitCircleRotor 2 * ⟨bangZeroOMCComplement x, 0⟩ = ⟨x, 0⟩ := by
  unfold unitCircleRotor bangZeroOMCComplement signedOMCComplement
  rw [pow_two, gaussI_sq]
  constructor <;> (ext <;> (simp only [gauss_mul_re, gauss_mul_im,
    gauss_neg_re, gauss_neg_im, gauss_one_re, gauss_one_im]; ring))

end

#print axioms signedOMCComplement_involutive
#print axioms bangZeroOMCComplement_eq_neg
#print axioms bangZero_omc_remainder_eq_positive_defect
#print axioms signedOMCComplement_emod_eq_add_bangZero
#print axioms unitCircleRotor_period_four
#print axioms unitCircleRotor_normSq_eq_one
#print axioms unitCircleRotor_quarterTurn_to_bangZero_imag
#print axioms unitCircleRotor_halfTurn_switches_bangZero_omc

end ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
