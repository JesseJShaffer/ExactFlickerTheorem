module

public import Topologies.ModularSignatures
public import Topologies.PrimeModularSignatures
public import Topologies.SignedModularSignatures
public import Topologies.Domains.SignedIntegerDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.ModularSignatures
open ExactFlickerTheorem.Topologies.PrimeModularSignatures
open ExactFlickerTheorem.Topologies.SignedModularSignatures
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains

/-!
# Imaginary Modular Signatures (`GaussQRSignature` & `EisenQRSignature`, `LAW-4` Pure Discrete)

Pure-discrete algebraic bridge (`0` `ℝ`/`ℂ` imports) extending `#011`/`#012`/`#130` (`GUARD-44`
quotient-carry + `!0` totalization) to 2D commutative imaginary quadratic domains:
1. **`GaussQRSignature` (`ℤ[i]`):** rotated Voronoi division (`2 N(r) ≤ N(β)`), dual-clock
   `π^2 → π` projection, and primary `Q₁` unit decomposition (`μ₄`).
2. **`EisenInt` & `EisenQRSignature` (`ℤ[ω]`):** tighter hexagonal Voronoi bound (`3 N(r) ≤ N(β)`),
   `60°` wedge predicate (`S₆`), and joint Mod-12 `(χ₋₄, χ₋₃)` rail bijection.
-/

-- ============================================================================
-- SECTION 1: GAUSSIAN `GaussQRSignature`, DUAL-CLOCK PROJECTION & PRIMARY `Q₁`
-- ============================================================================

/-- Imaginary quotient-remainder carrier over `GaussInt` extending `#130` `SignedQRSignature`. -/
structure GaussQRSignature (β : GaussInt) where
  quotient  : GaussInt
  remainder : GaussInt
  deriving DecidableEq, Repr

/-- Half-open centered integer rounding `(2 * X + D) / (2 * D)`. -/
def roundHalfOpenZ (X D : ℤ) : ℤ :=
  (2 * X + D) / (2 * D)

theorem roundHalfOpenZ_abs_error_le {X D : ℤ} (hD : 0 < D) :
    |2 * X - 2 * D * roundHalfOpenZ X D| ≤ D ∧
    (2 * X - 2 * D * roundHalfOpenZ X D) ^ 2 ≤ D ^ 2 := by
  have h2D : 0 < 2 * D := by linarith
  have hdiv : 2 * D * roundHalfOpenZ X D + (2 * X + D) % (2 * D) = 2 * X + D := by
    unfold roundHalfOpenZ; exact Int.mul_ediv_add_emod (2 * X + D) (2 * D)
  have hrem0 : 0 ≤ (2 * X + D) % (2 * D) := Int.emod_nonneg _ (ne_of_gt h2D)
  have hrem_lt : (2 * X + D) % (2 * D) < 2 * D := Int.emod_lt_of_pos _ h2D
  have hdiff : 2 * X - 2 * D * roundHalfOpenZ X D = (2 * X + D) % (2 * D) - D := by linarith
  rw [hdiff]
  have habs : |(2 * X + D) % (2 * D) - D| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨habs, ?_⟩
  nlinarith

theorem gaussNormSq_nonneg (z : GaussInt) : 0 ≤ gaussNormSq z := by
  unfold gaussNormSq; exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

theorem gaussNormSq_eq_zero_iff (z : GaussInt) : gaussNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    unfold gaussNormSq at hz
    have hre : z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    have him : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
    ext <;> assumption
  · rintro rfl; simp [gaussNormSq]

theorem gaussNormSq_pos_iff (z : GaussInt) : 0 < gaussNormSq z ↔ z ≠ 0 := by
  have hnn := gaussNormSq_nonneg z
  have hz := gaussNormSq_eq_zero_iff z
  constructor
  · intro hp h0
    have hz0 : gaussNormSq z = 0 := hz.mpr h0
    linarith
  · intro hne
    rcases lt_or_eq_of_le hnn with hp | heq
    · exact hp
    · exact False.elim (hne (hz.mp heq.symm))

instance : NoZeroDivisors GaussInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hns : gaussNormSq a * gaussNormSq b = 0 := by
      rw [← gaussNormSq_mul, hab, (gaussNormSq_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp hns with ha | hb
    · exact Or.inl ((gaussNormSq_eq_zero_iff a).mp ha)
    · exact Or.inr ((gaussNormSq_eq_zero_iff b).mp hb)

/-- Totalized (`!0`-safe) rotated Voronoi modular signature in `ℤ[i]`. -/
def gaussQRSignature (α β : GaussInt) : GaussQRSignature β :=
  if β = 0 then ⟨0, 0⟩
  else
    let D := gaussNormSq β
    let p := α * gaussConj β
    let q : GaussInt := ⟨roundHalfOpenZ p.re D, roundHalfOpenZ p.im D⟩
    ⟨q, α - q * β⟩

theorem gaussQRSignature_bangZero (α : GaussInt) :
    gaussQRSignature α 0 = ⟨0, 0⟩ := by
  unfold gaussQRSignature; simp

theorem gaussQRSignature_reconstruct {α β : GaussInt} (hβ : β ≠ 0) :
    (gaussQRSignature α β).quotient * β + (gaussQRSignature α β).remainder = α := by
  unfold gaussQRSignature
  split_ifs with h0
  · exact False.elim (hβ h0)
  · dsimp only; ring

theorem gaussQRSignature_normSq_bound (α β : GaussInt) :
    2 * gaussNormSq (gaussQRSignature α β).remainder ≤ gaussNormSq β := by
  by_cases hβ : β = 0
  · subst hβ; simp [gaussQRSignature_bangZero, gaussNormSq]
  · unfold gaussQRSignature
    split_ifs
    dsimp only
    set D : ℤ := gaussNormSq β
    have hD : 0 < D := (gaussNormSq_pos_iff β).mpr hβ
    set p : GaussInt := α * gaussConj β
    set q : GaussInt := ⟨roundHalfOpenZ p.re D, roundHalfOpenZ p.im D⟩
    have hmul_conj : β * gaussConj β = ⟨D, 0⟩ := by
      ext
      · simp only [gauss_mul_re, gaussConj, D, gaussNormSq]; ring
      · simp only [gauss_mul_im, gaussConj]; ring
    have hkey : (α - q * β) * gaussConj β = p - q * ⟨D, 0⟩ := by
      calc (α - q * β) * gaussConj β = α * gaussConj β - q * (β * gaussConj β) := by ring
        _ = p - q * ⟨D, 0⟩ := by rw [hmul_conj]
    have hns_conj : gaussNormSq (gaussConj β) = D := by
      unfold gaussNormSq gaussConj; dsimp only [D]; unfold gaussNormSq; ring
    have hns_mul : gaussNormSq (α - q * β) * D = gaussNormSq (p - q * ⟨D, 0⟩) := by
      calc gaussNormSq (α - q * β) * D
          = gaussNormSq (α - q * β) * gaussNormSq (gaussConj β) := by rw [hns_conj]
        _ = gaussNormSq ((α - q * β) * gaussConj β) := (gaussNormSq_mul _ _).symm
        _ = gaussNormSq (p - q * ⟨D, 0⟩) := by rw [hkey]
    have hpq_re : (p - q * ⟨D, 0⟩).re = p.re - q.re * D := by simp
    have hpq_im : (p - q * ⟨D, 0⟩).im = p.im - q.im * D := by simp
    have hbd_re := (roundHalfOpenZ_abs_error_le (X := p.re) hD).2
    have hbd_im := (roundHalfOpenZ_abs_error_le (X := p.im) hD).2
    have h4re : 4 * (p.re - q.re * D) ^ 2 ≤ D ^ 2 := by
      have heq : (2 * p.re - 2 * D * roundHalfOpenZ p.re D) ^ 2 = 4 * (p.re - q.re * D) ^ 2 := by
        dsimp only [q]; ring
      linarith
    have h4im : 4 * (p.im - q.im * D) ^ 2 ≤ D ^ 2 := by
      have heq : (2 * p.im - 2 * D * roundHalfOpenZ p.im D) ^ 2 = 4 * (p.im - q.im * D) ^ 2 := by
        dsimp only [q]; ring
      linarith
    have h4mul : 4 * gaussNormSq (p - q * ⟨D, 0⟩) ≤ 2 * D ^ 2 := by
      unfold gaussNormSq; rw [hpq_re, hpq_im]; nlinarith
    rw [← hns_mul] at h4mul
    by_contra hgt
    have hneg : D - 2 * gaussNormSq (α - q * β) < 0 := by linarith
    nlinarith

/-- Dual-clock projection `π² → π` (`#130` Gaussian lift) + `SQ-A` unit quotient isolation. -/
theorem gaussQRSignature_second_clock_proj {α π : GaussInt} (hπ : π ≠ 0) :
    let sig2 := gaussQRSignature α (π * π)
    let sig1 := gaussQRSignature α π
    let r2_div := gaussQRSignature sig2.remainder π
    sig2.remainder = r2_div.quotient * π + r2_div.remainder ∧
    (sig2.quotient * π + r2_div.quotient) * π + r2_div.remainder = α ∧
    sig1.quotient * π + sig1.remainder = α ∧
    (r2_div.remainder = 0 → sig1.remainder = 0 ∧
      sig1.quotient = sig2.quotient * π + r2_div.quotient) := by
  dsimp only
  have hpi2 : π * π ≠ 0 := mul_ne_zero hπ hπ
  have hrec2 := gaussQRSignature_reconstruct hpi2 (α := α)
  have hrec1 := gaussQRSignature_reconstruct hπ (α := α)
  have hrec_r := gaussQRSignature_reconstruct hπ (α := (gaussQRSignature α (π * π)).remainder)
  refine ⟨hrec_r.symm, ?_, hrec1, fun hr0 => ?_⟩
  · calc ((gaussQRSignature α (π * π)).quotient * π +
            (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).quotient) * π +
            (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).remainder
        = (gaussQRSignature α (π * π)).quotient * (π * π) +
            ((gaussQRSignature (gaussQRSignature α (π * π)).remainder π).quotient * π +
              (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).remainder) := by ring
      _ = α := by rw [hrec_r, hrec2]
  · have hdiv_α : α = ((gaussQRSignature α (π * π)).quotient * π +
        (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).quotient) * π := by
      calc α = (gaussQRSignature α (π * π)).quotient * (π * π) +
              (gaussQRSignature α (π * π)).remainder := hrec2.symm
        _ = (gaussQRSignature α (π * π)).quotient * (π * π) +
              ((gaussQRSignature (gaussQRSignature α (π * π)).remainder π).quotient * π +
                (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).remainder) := by rw [hrec_r]
        _ = ((gaussQRSignature α (π * π)).quotient * π +
              (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).quotient) * π := by
            rw [hr0, add_zero]; ring
    set q' : GaussInt := (gaussQRSignature α (π * π)).quotient * π +
      (gaussQRSignature (gaussQRSignature α (π * π)).remainder π).quotient
    have hdiff : (q' - (gaussQRSignature α π).quotient) * π = (gaussQRSignature α π).remainder := by
      calc (q' - (gaussQRSignature α π).quotient) * π
          = (q' * π) - (gaussQRSignature α π).quotient * π := by ring
        _ = α - (gaussQRSignature α π).quotient * π := by rw [← hdiv_α]
        _ = ((gaussQRSignature α π).quotient * π + (gaussQRSignature α π).remainder) -
              (gaussQRSignature α π).quotient * π := by rw [hrec1]
        _ = (gaussQRSignature α π).remainder := by ring
    have hbd := gaussQRSignature_normSq_bound α π
    have hns : gaussNormSq (q' - (gaussQRSignature α π).quotient) * gaussNormSq π =
        gaussNormSq (gaussQRSignature α π).remainder := by
      rw [← gaussNormSq_mul, hdiff]
    have hq0 : q' - (gaussQRSignature α π).quotient = 0 := by
      by_contra hne
      have h1 : 1 ≤ gaussNormSq (q' - (gaussQRSignature α π).quotient) :=
        (gaussNormSq_pos_iff _).mpr hne
      have hπ_pos : 0 < gaussNormSq π := (gaussNormSq_pos_iff π).mpr hπ
      have : gaussNormSq π ≤ gaussNormSq (gaussQRSignature α π).remainder := by
        rw [← hns]; exact le_mul_of_one_le_left hπ_pos.le h1
      linarith
    have hq_eq : (gaussQRSignature α π).quotient = q' := by
      calc (gaussQRSignature α π).quotient = q' - (q' - (gaussQRSignature α π).quotient) := by ring
        _ = q' := by rw [hq0, sub_zero]
    rw [hq_eq, sub_self, zero_mul] at hdiff
    exact ⟨hdiff.symm, hq_eq⟩

theorem pure_sqa_gauss_iff {α π : GaussInt} (hπ : π ≠ 0) :
    (∃ u : GaussInt, gaussNormSq u = 1 ∧ α = u * (π * π)) ↔
    (gaussQRSignature α (π * π)).remainder = 0 ∧
      gaussNormSq (gaussQRSignature α (π * π)).quotient = 1 := by
  have hpi2 : π * π ≠ 0 := mul_ne_zero hπ hπ
  constructor
  · rintro ⟨u, hu, hα⟩
    have hrec := gaussQRSignature_reconstruct hpi2 (α := α)
    have hdiff : (u - (gaussQRSignature α (π * π)).quotient) * (π * π) =
        (gaussQRSignature α (π * π)).remainder := by
      calc (u - (gaussQRSignature α (π * π)).quotient) * (π * π)
          = u * (π * π) - (gaussQRSignature α (π * π)).quotient * (π * π) := by ring
        _ = α - (gaussQRSignature α (π * π)).quotient * (π * π) := by rw [← hα]
        _ = ((gaussQRSignature α (π * π)).quotient * (π * π) +
              (gaussQRSignature α (π * π)).remainder) -
              (gaussQRSignature α (π * π)).quotient * (π * π) := by rw [hrec]
        _ = (gaussQRSignature α (π * π)).remainder := by ring
    have hbd := gaussQRSignature_normSq_bound α (π * π)
    have hns : gaussNormSq (u - (gaussQRSignature α (π * π)).quotient) *
        gaussNormSq (π * π) = gaussNormSq (gaussQRSignature α (π * π)).remainder := by
      rw [← gaussNormSq_mul, hdiff]
    have hq0 : u - (gaussQRSignature α (π * π)).quotient = 0 := by
      by_contra hne
      have h1 : 1 ≤ gaussNormSq (u - (gaussQRSignature α (π * π)).quotient) :=
        (gaussNormSq_pos_iff _).mpr hne
      have hp : 0 < gaussNormSq (π * π) := (gaussNormSq_pos_iff _).mpr hpi2
      have : gaussNormSq (π * π) ≤ gaussNormSq (gaussQRSignature α (π * π)).remainder := by
        rw [← hns]; exact le_mul_of_one_le_left hp.le h1
      linarith
    have hqu : (gaussQRSignature α (π * π)).quotient = u := by
      calc (gaussQRSignature α (π * π)).quotient
          = u - (u - (gaussQRSignature α (π * π)).quotient) := by ring
        _ = u := by rw [hq0, sub_zero]
    rw [hq0, zero_mul] at hdiff
    exact ⟨hdiff.symm, hqu ▸ hu⟩
  · rintro ⟨hr, hq⟩
    refine ⟨(gaussQRSignature α (π * π)).quotient, hq, ?_⟩
    have hrec := gaussQRSignature_reconstruct hpi2 (α := α)
    calc α = (gaussQRSignature α (π * π)).quotient * (π * π) +
              (gaussQRSignature α (π * π)).remainder := hrec.symm
      _ = (gaussQRSignature α (π * π)).quotient * (π * π) := by rw [hr, add_zero]

/-- Canonical first-quadrant primary representative predicate `Q₁ = {re > 0 ∧ im ≥ 0}`. -/
def gaussInPrimaryQ1 (z : GaussInt) : Prop :=
  0 < z.re ∧ 0 ≤ z.im

def gaussPrimaryUnit (z : GaussInt) : GaussInt :=
  if 0 < z.re ∧ 0 ≤ z.im then 1
  else if z.re ≤ 0 ∧ 0 < z.im then gaussI
  else if z.re < 0 ∧ z.im ≤ 0 then -1
  else -gaussI

def gaussPrimaryPart (z : GaussInt) : GaussInt :=
  gaussConj (gaussPrimaryUnit z) * z

theorem gaussPrimaryDecompose {z : GaussInt} (hz : z ≠ 0) :
    gaussNormSq (gaussPrimaryUnit z) = 1 ∧
    gaussInPrimaryQ1 (gaussPrimaryPart z) ∧
    gaussPrimaryUnit z * gaussPrimaryPart z = z := by
  have hunit : ∀ u : GaussInt, u = 1 ∨ u = gaussI ∨ u = -1 ∨ u = -gaussI →
      gaussNormSq u = 1 ∧ u * gaussConj u = 1 := by
    rintro u (rfl | rfl | rfl | rfl) <;> refine ⟨?_, ?_⟩
    · rfl
    · ext <;> simp [gaussConj]
    · rfl
    · ext <;> simp [gaussConj, gaussI]
    · rfl
    · ext <;> simp [gaussConj]
    · simp [gaussNormSq, gaussI]
    · ext <;> simp [gaussConj, gaussI]
  unfold gaussPrimaryPart gaussPrimaryUnit gaussInPrimaryQ1
  split_ifs with h1 h2 h3
  · obtain ⟨hn, hm⟩ := hunit 1 (Or.inl rfl)
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩
    simpa [gaussConj] using h1
  · obtain ⟨hn, hm⟩ := hunit gaussI (Or.inr (Or.inl rfl))
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩
    simp only [gaussConj, gaussI, gauss_mul_re, gauss_mul_im, zero_mul]
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · obtain ⟨hn, hm⟩ := hunit (-1) (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩
    simp only [gaussConj, gauss_neg_re, gauss_one_re, gauss_neg_im, gauss_one_im, neg_zero,
      gauss_mul_re, gauss_mul_im, zero_mul, sub_zero, add_zero]
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · obtain ⟨hn, hm⟩ := hunit (-gaussI) (Or.inr (Or.inr (Or.inr rfl)))
    have hre_nn : 0 ≤ z.re := by
      by_contra hlt
      have hlt' : z.re < 0 := not_le.mp hlt
      by_cases him : 0 < z.im
      · exact h2 ⟨hlt'.le, him⟩
      · exact h3 ⟨hlt', not_lt.mp him⟩
    have him_neg : z.im < 0 := by
      by_contra hge
      have him0 : 0 ≤ z.im := not_lt.mp hge
      by_cases hre0 : z.re = 0
      · by_cases him0' : z.im = 0
        · exact hz (by ext <;> assumption)
        · exact h2 ⟨hre0.le, lt_of_le_of_ne him0 (Ne.symm him0')⟩
      · exact h1 ⟨lt_of_le_of_ne hre_nn (Ne.symm hre0), him0⟩
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩
    simp only [gaussConj, gaussI, gauss_neg_re, gauss_neg_im, gauss_mul_re, gauss_mul_im,
      neg_neg, one_mul]
    exact ⟨by linarith, by linarith⟩

theorem gaussPrimaryQ1_product_unit_carry {a b : GaussInt}
    (ha : gaussInPrimaryQ1 a) (hb : gaussInPrimaryQ1 b) :
    gaussInPrimaryQ1 (a * b) ∨ gaussInPrimaryQ1 ((-gaussI) * (a * b)) := by
  by_cases hre : 0 < (a * b).re
  · left
    refine ⟨hre, ?_⟩
    simp only [gauss_mul_im]
    exact add_nonneg (mul_nonneg ha.1.le hb.2) (mul_nonneg ha.2 hb.1.le)
  · right
    have him_pos : 0 < (a * b).im := by
      simp only [gauss_mul_im]
      rcases eq_or_lt_of_le ha.2 with ha0 | ha_pos
      · rcases eq_or_lt_of_le hb.2 with hb0 | hb_pos
        · exfalso; apply hre; simp only [gauss_mul_re, ← ha0, ← hb0, mul_zero, sub_zero]
          exact mul_pos ha.1 hb.1
        · have : a.re * b.im + a.im * b.re = a.re * b.im := by rw [← ha0]; ring
          rw [this]; exact mul_pos ha.1 hb_pos
      · nlinarith [ha.1, hb.1, ha_pos, hb.2]
    refine ⟨?_, ?_⟩
    · simp only [gaussI, gauss_neg_re, gauss_mul_re, zero_mul, neg_mul, one_mul, zero_sub]
      linarith
    · simp only [gaussI, gauss_neg_im, gauss_mul_im, zero_mul, neg_mul, one_mul,
        zero_add, Left.nonneg_neg_iff]
      exact not_lt.mp hre

-- ============================================================================
-- SECTION 2: `EisenInt` (`ℤ[ω]`), `EisenQRSignature` (`3 N(r) ≤ N(β)`) & MOD-12 SPLIT
-- ============================================================================

/-- Eisenstein integer `re + om * ω` (`ω² + ω + 1 = 0`). -/
@[ext] structure EisenInt where
  re : ℤ
  om : ℤ
  deriving DecidableEq, Repr

def eisenOmega : EisenInt := ⟨0, 1⟩
def eisenConj (z : EisenInt) : EisenInt := ⟨z.re - z.om, -z.om⟩
def eisenNormSq (z : EisenInt) : ℤ := z.re * z.re - z.re * z.om + z.om * z.om

instance : Zero EisenInt where zero := ⟨0, 0⟩
instance : One EisenInt where one := ⟨1, 0⟩
instance : Add EisenInt where add a b := ⟨a.re + b.re, a.om + b.om⟩
instance : Neg EisenInt where neg a := ⟨-a.re, -a.om⟩
instance : Sub EisenInt where sub a b := ⟨a.re - b.re, a.om - b.om⟩
instance : Mul EisenInt where
  mul a b := ⟨a.re * b.re - a.om * b.om, a.re * b.om + a.om * b.re - a.om * b.om⟩

@[simp] lemma eisen_zero_re : (0 : EisenInt).re = 0 := rfl
@[simp] lemma eisen_zero_om : (0 : EisenInt).om = 0 := rfl
@[simp] lemma eisen_one_re : (1 : EisenInt).re = 1 := rfl
@[simp] lemma eisen_one_om : (1 : EisenInt).om = 0 := rfl
@[simp] lemma eisen_add_re (a b : EisenInt) : (a + b).re = a.re + b.re := rfl
@[simp] lemma eisen_add_om (a b : EisenInt) : (a + b).om = a.om + b.om := rfl
@[simp] lemma eisen_neg_re (a : EisenInt) : (-a).re = -a.re := rfl
@[simp] lemma eisen_neg_om (a : EisenInt) : (-a).om = -a.om := rfl
@[simp] lemma eisen_sub_re (a b : EisenInt) : (a - b).re = a.re - b.re := rfl
@[simp] lemma eisen_sub_om (a b : EisenInt) : (a - b).om = a.om - b.om := rfl
@[simp] lemma eisen_mul_re (a b : EisenInt) : (a * b).re = a.re * b.re - a.om * b.om := rfl
@[simp] lemma eisen_mul_om (a b : EisenInt) :
    (a * b).om = a.re * b.om + a.om * b.re - a.om * b.om := rfl

instance : CommRing EisenInt where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  one := 1
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

theorem eisenOmega_minpoly : eisenOmega ^ 2 + eisenOmega + 1 = 0 := by
  ext <;> simp [eisenOmega, pow_two]

theorem eisenNormSq_nonneg (z : EisenInt) : 0 ≤ eisenNormSq z := by
  unfold eisenNormSq
  nlinarith [sq_nonneg (2 * z.re - z.om), sq_nonneg z.om]

theorem eisenNormSq_eq_zero_iff (z : EisenInt) : eisenNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    unfold eisenNormSq at hz
    have h4 : (2 * z.re - z.om) ^ 2 + 3 * z.om ^ 2 = 0 := by linarith
    have hom : z.om = 0 := by nlinarith [sq_nonneg (2 * z.re - z.om), sq_nonneg z.om]
    have hre : z.re = 0 := by nlinarith [sq_nonneg (2 * z.re - z.om)]
    ext <;> assumption
  · rintro rfl; simp [eisenNormSq]

theorem eisenNormSq_pos_iff (z : EisenInt) : 0 < eisenNormSq z ↔ z ≠ 0 := by
  have hnn := eisenNormSq_nonneg z
  have hz := eisenNormSq_eq_zero_iff z
  constructor
  · intro hp h0
    have hz0 : eisenNormSq z = 0 := hz.mpr h0
    linarith
  · intro hne
    rcases lt_or_eq_of_le hnn with hp | heq
    · exact hp
    · exact False.elim (hne (hz.mp heq.symm))

theorem eisenNormSq_mul (a b : EisenInt) :
    eisenNormSq (a * b) = eisenNormSq a * eisenNormSq b := by
  unfold eisenNormSq; simp; ring

/-- Canonical `60°` Eisenstein primary wedge `S₆ = {om < re ∧ 0 ≤ om}`. -/
def eisenInPrimaryWedge (z : EisenInt) : Prop :=
  z.om < z.re ∧ 0 ≤ z.om

/-- Hexagonal quotient-remainder carrier over `EisenInt` (`!0` totalized). -/
structure EisenQRSignature (β : EisenInt) where
  quotient  : EisenInt
  remainder : EisenInt
  deriving DecidableEq, Repr

def bestEisenCorner (α β q₀ : EisenInt) : EisenInt :=
  let c00 := q₀
  let c10 := q₀ + ⟨1, 0⟩
  let c01 := q₀ + ⟨0, 1⟩
  let c11 := q₀ + ⟨1, 1⟩
  let pick2 := fun u v : EisenInt =>
    if eisenNormSq (α - u * β) ≤ eisenNormSq (α - v * β) then u else v
  pick2 (pick2 c00 c10) (pick2 c01 c11)

/-- Totalized hexagonal Euclidean signature in `ℤ[ω]` (`3 N(r) ≤ N(β)`). -/
def eisenQRSignature (α β : EisenInt) : EisenQRSignature β :=
  if β = 0 then ⟨0, 0⟩
  else
    let D := eisenNormSq β
    let p := α * eisenConj β
    let q₀ : EisenInt := ⟨p.re / D, p.om / D⟩
    let q := bestEisenCorner α β q₀
    ⟨q, α - q * β⟩

theorem eisenQRSignature_bangZero (α : EisenInt) :
    eisenQRSignature α 0 = ⟨0, 0⟩ := by
  unfold eisenQRSignature; simp

theorem eisenQRSignature_reconstruct {α β : EisenInt} (hβ : β ≠ 0) :
    (eisenQRSignature α β).quotient * β + (eisenQRSignature α β).remainder = α := by
  unfold eisenQRSignature
  split_ifs with h0
  · exact False.elim (hβ h0)
  · dsimp only; ring

private lemma eisen_region1_bound {u v D : ℤ}
    (hv0 : 0 ≤ v) (hvu : v ≤ u) (h1 : 2 * u - v ≤ D) (h2 : u + v ≤ D) :
    3 * (u * u - u * v + v * v) ≤ D * D := by
  set a : ℤ := D - (2 * u - v)
  set b : ℤ := D - (u + v)
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have haD : a ≤ D := by dsimp only [a]; linarith
  have hbD : b ≤ D := by dsimp only [b]; linarith
  have hid : 3 * (D * D - 3 * (u * u - u * v + v * v)) =
      3 * (a * (D - a) + b * (D - b) + a * b) := by
    dsimp only [a, b]; ring
  have hpos : 0 ≤ 3 * (a * (D - a) + b * (D - b) + a * b) := by nlinarith
  linarith

private lemma eisen_rhombus_voronoi_bound {x y D : ℤ}
    (hx0 : 0 ≤ x) (hxD : x ≤ D) (hy0 : 0 ≤ y) (hyD : y ≤ D) :
    3 * (x * x - x * y + y * y) ≤ D * D ∨
    3 * ((x - D) * (x - D) - (x - D) * y + y * y) ≤ D * D ∨
    3 * (x * x - x * (y - D) + (y - D) * (y - D)) ≤ D * D ∨
    3 * ((x - D) * (x - D) - (x - D) * (y - D) + (y - D) * (y - D)) ≤ D * D := by
  have htri : ∀ u v : ℤ, 0 ≤ v → v ≤ u → u ≤ D →
      3 * (u * u - u * v + v * v) ≤ D * D ∨
      3 * ((u - D) * (u - D) - (u - D) * v + v * v) ≤ D * D ∨
      3 * ((u - D) * (u - D) - (u - D) * (v - D) + (v - D) * (v - D)) ≤ D * D := by
    intro u v hv0 hvu huD
    by_cases h1 : 2 * u - v ≤ D
    · by_cases h2 : u + v ≤ D
      · exact Or.inl (eisen_region1_bound hv0 hvu h1 h2)
      · right; right
        have hreg := eisen_region1_bound (u := D - v) (v := D - u) (D := D)
          (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
    · by_cases h2 : 2 * v ≤ u
      · right; left
        have hreg := eisen_region1_bound (u := D - u + v) (v := v) (D := D)
          hv0 (by linarith) (by linarith) (by linarith)
        linarith
      · right; right
        have hreg := eisen_region1_bound (u := D - v) (v := D - u) (D := D)
          (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
  by_cases hyx : y ≤ x
  · rcases htri x y hy0 hyx hxD with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · have hxy : x ≤ y := le_of_not_ge hyx
    rcases htri y x hx0 hxy hyD with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem eisenQRSignature_normSq_bound (α β : EisenInt) :
    3 * eisenNormSq (eisenQRSignature α β).remainder ≤ eisenNormSq β := by
  by_cases hβ : β = 0
  · subst hβ; simp [eisenQRSignature_bangZero, eisenNormSq]
  · unfold eisenQRSignature
    split_ifs
    dsimp only
    set D : ℤ := eisenNormSq β
    have hD : 0 < D := (eisenNormSq_pos_iff β).mpr hβ
    set p : EisenInt := α * eisenConj β
    set q₀ : EisenInt := ⟨p.re / D, p.om / D⟩
    set q := bestEisenCorner α β q₀
    have hmul_conj : β * eisenConj β = ⟨D, 0⟩ := by
      ext
      · simp only [eisen_mul_re, eisenConj, D, eisenNormSq]; ring
      · simp only [eisen_mul_om, eisenConj]; ring
    have hns_conj : eisenNormSq (eisenConj β) = D := by
      unfold eisenNormSq eisenConj; dsimp only [D]; unfold eisenNormSq; ring
    have hns_eq : ∀ u : EisenInt, eisenNormSq (α - u * β) * D = eisenNormSq (p - u * ⟨D, 0⟩) := fun u => by
      have hkey : (α - u * β) * eisenConj β = p - u * ⟨D, 0⟩ := by
        calc (α - u * β) * eisenConj β = α * eisenConj β - u * (β * eisenConj β) := by ring
          _ = p - u * ⟨D, 0⟩ := by rw [hmul_conj]
      calc eisenNormSq (α - u * β) * D
          = eisenNormSq (α - u * β) * eisenNormSq (eisenConj β) := by rw [hns_conj]
        _ = eisenNormSq ((α - u * β) * eisenConj β) := (eisenNormSq_mul _ _).symm
        _ = eisenNormSq (p - u * ⟨D, 0⟩) := by rw [hkey]
    have hbest_le : eisenNormSq (α - q * β) ≤ eisenNormSq (α - q₀ * β) ∧
        eisenNormSq (α - q * β) ≤ eisenNormSq (α - (q₀ + ⟨1, 0⟩) * β) ∧
        eisenNormSq (α - q * β) ≤ eisenNormSq (α - (q₀ + ⟨0, 1⟩) * β) ∧
        eisenNormSq (α - q * β) ≤ eisenNormSq (α - (q₀ + ⟨1, 1⟩) * β) := by
      dsimp only [q, bestEisenCorner]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    set x : ℤ := p.re % D
    set y : ℤ := p.om % D
    have hx0 : 0 ≤ x := Int.emod_nonneg _ (ne_of_gt hD)
    have hy0 : 0 ≤ y := Int.emod_nonneg _ (ne_of_gt hD)
    have hxD : x ≤ D := (Int.emod_lt_of_pos _ hD).le
    have hyD : y ≤ D := (Int.emod_lt_of_pos _ hD).le
    have hdx : p.re - q₀.re * D = x := by
      have := Int.mul_ediv_add_emod p.re D
      dsimp only [q₀, x]; linarith
    have hdy : p.om - q₀.om * D = y := by
      have := Int.mul_ediv_add_emod p.om D
      dsimp only [q₀, y]; linarith
    have hc00 : eisenNormSq (p - q₀ * ⟨D, 0⟩) = x * x - x * y + y * y := by
      unfold eisenNormSq
      have hr : (p - q₀ * ⟨D, 0⟩).re = x := by simp only [eisen_sub_re, eisen_mul_re, mul_zero, sub_zero]; exact hdx
      have ho : (p - q₀ * ⟨D, 0⟩).om = y := by simp only [eisen_sub_om, eisen_mul_om, mul_zero, sub_zero, zero_add]; exact hdy
      rw [hr, ho]
    have hc10 : eisenNormSq (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩) = (x - D) * (x - D) - (x - D) * y + y * y := by
      unfold eisenNormSq
      have hr : (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩).re = x - D := by
        simp only [eisen_sub_re, eisen_mul_re, eisen_add_re, mul_zero, sub_zero]; linarith
      have ho : (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩).om = y := by
        simp only [eisen_sub_om, eisen_mul_om, eisen_add_om, mul_zero, sub_zero, zero_add]; linarith
      rw [hr, ho]
    have hc01 : eisenNormSq (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩) = x * x - x * (y - D) + (y - D) * (y - D) := by
      unfold eisenNormSq
      have hr : (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩).re = x := by
        simp only [eisen_sub_re, eisen_mul_re, eisen_add_re, add_zero, mul_zero, sub_zero]; exact hdx
      have ho : (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩).om = y - D := by
        simp only [eisen_sub_om, eisen_mul_om, eisen_add_om, mul_zero, sub_zero, zero_add]; linarith
      rw [hr, ho]
    have hc11 : eisenNormSq (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩) =
        (x - D) * (x - D) - (x - D) * (y - D) + (y - D) * (y - D) := by
      unfold eisenNormSq
      have hr : (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩).re = x - D := by
        simp only [eisen_sub_re, eisen_mul_re, eisen_add_re, mul_zero, sub_zero]; linarith
      have ho : (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩).om = y - D := by
        simp only [eisen_sub_om, eisen_mul_om, eisen_add_om, mul_zero, sub_zero, zero_add]; linarith
      rw [hr, ho]
    have hmin_le : 3 * eisenNormSq (α - q * β) * D ≤ D * D := by
      rcases eisen_rhombus_voronoi_bound hx0 hxD hy0 hyD with h | h | h | h
      · rw [← hc00, ← hns_eq] at h; nlinarith [hbest_le.1]
      · rw [← hc10, ← hns_eq] at h; nlinarith [hbest_le.2.1]
      · rw [← hc01, ← hns_eq] at h; nlinarith [hbest_le.2.2.1]
      · rw [← hc11, ← hns_eq] at h; nlinarith [hbest_le.2.2.2]
    by_contra hgt
    have hneg : D - 3 * eisenNormSq (α - q * β) < 0 := by linarith
    nlinarith

/-- Mod-3 Legendre character `χ₋₃(x) ∈ {0, 1, -1}` pairing with `#129` `chi4Int`. -/
def chi3Int (x : ℤ) : ℤ :=
  if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1

/-- Exact Mod-12 `(χ₋₄, χ₋₃)` bijection separating `#012` `mod12UnitRailsFinset = {1, 5, 7, 11}`. -/
theorem mod12JointCharSplit :
    (chi4Int 1, chi3Int 1) = (1, 1) ∧
    (chi4Int 5, chi3Int 5) = (1, -1) ∧
    (chi4Int 7, chi3Int 7) = (-1, 1) ∧
    (chi4Int 11, chi3Int 11) = (-1, -1) ∧
    ∀ a ∈ mod12UnitRailsFinset, ∀ b ∈ mod12UnitRailsFinset,
      (chi4Int (a : ℤ), chi3Int (a : ℤ)) = (chi4Int (b : ℤ), chi3Int (b : ℤ)) → a = b := by
  have hc4 : chi4Int 1 = 1 ∧ chi4Int 5 = 1 ∧ chi4Int 7 = -1 ∧ chi4Int 11 = -1 := by
    norm_num [chi4Int]
  have hc3 : chi3Int 1 = 1 ∧ chi3Int 5 = -1 ∧ chi3Int 7 = 1 ∧ chi3Int 11 = -1 := by
    norm_num [chi3Int]
  refine ⟨by rw [hc4.1, hc3.1], by rw [hc4.2.1, hc3.2.1], by rw [hc4.2.2.1, hc3.2.2.1],
    by rw [hc4.2.2.2, hc3.2.2.2], fun a ha b hb heq => ?_⟩
  simp only [mod12UnitRailsFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; norm_num [chi4Int, chi3Int] at heq)

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
