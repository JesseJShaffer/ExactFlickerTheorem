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

private lemma int_mul_self_nonneg (a : ℤ) : 0 ≤ a * a :=
  (Int.le_total 0 a).elim (fun h => Int.mul_nonneg h h)
    (fun h => Int.neg_mul_neg a a ▸ Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h))

private lemma int_sq_nonneg (a : ℤ) : 0 ≤ a ^ 2 := by
  rw [pow_two]; exact int_mul_self_nonneg a

private lemma int_le_of_sub_nonneg {a b : ℤ} (h : 0 ≤ b - a) : a ≤ b :=
  Int.sub_nonneg.mp h

private lemma int_sub_nonneg_of_le {a b : ℤ} (h : a ≤ b) : 0 ≤ b - a :=
  Int.sub_nonneg.mpr h

private lemma int_not_lt_of_le {a b : ℤ} (h : a ≤ b) : ¬ (b < a) :=
  fun hlt => Int.lt_irrefl a (Int.lt_of_le_of_lt h hlt)

private lemma int_le_of_not_lt {a b : ℤ} (h : ¬ (b < a)) : a ≤ b :=
  if hle : a ≤ b then hle
  else False.elim (h ((Int.lt_or_eq_of_le ((Int.le_total a b).resolve_left hle)).resolve_right
    (fun heq => hle (heq ▸ Int.le_refl a))))

private lemma int_lt_of_not_le {a b : ℤ} (h : ¬ (b ≤ a)) : a < b :=
  (Int.lt_or_eq_of_le (int_le_of_not_lt (fun hlt => h (Int.le_of_lt hlt)))).resolve_right
    (fun heq => h (heq ▸ Int.le_refl a))

private lemma int_lt_of_le_of_ne {a b : ℤ} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  (Int.lt_or_eq_of_le hle).resolve_right hne

private lemma int_mul_nonneg_cancel_pos_right {a c : ℤ} (hc : 0 < c) (h : 0 ≤ a * c) : 0 ≤ a :=
  int_le_of_not_lt (fun ha_neg =>
    have hneg : a * c < 0 := Int.mul_neg_of_neg_of_pos ha_neg hc
    Int.lt_irrefl 0 (Int.lt_of_le_of_lt h hneg))

theorem roundHalfOpenZ_abs_error_le {X D : ℤ} (hD : 0 < D) :
    |2 * X - 2 * D * roundHalfOpenZ X D| ≤ D ∧
    (2 * X - 2 * D * roundHalfOpenZ X D) ^ 2 ≤ D ^ 2 := by
  have h2D : 0 < 2 * D := by
    rw [show 2 * D = D + D by ring]; exact Int.add_pos hD hD
  have hdiv : 2 * D * roundHalfOpenZ X D + (2 * X + D) % (2 * D) = 2 * X + D := by
    unfold roundHalfOpenZ; exact Int.mul_ediv_add_emod (2 * X + D) (2 * D)
  have hrem0 : 0 ≤ (2 * X + D) % (2 * D) := Int.emod_nonneg _ (Int.ne_of_gt h2D)
  have hrem_lt : (2 * X + D) % (2 * D) < 2 * D := Int.emod_lt_of_pos _ h2D
  have hdiff : 2 * X - 2 * D * roundHalfOpenZ X D = (2 * X + D) % (2 * D) - D := by
    calc 2 * X - 2 * D * roundHalfOpenZ X D
        = (2 * X + D) - D - 2 * D * roundHalfOpenZ X D := by ring
      _ = (2 * D * roundHalfOpenZ X D + (2 * X + D) % (2 * D)) - D - 2 * D * roundHalfOpenZ X D := by
          rw [hdiv]
      _ = (2 * X + D) % (2 * D) - D := by ring
  rw [hdiff]
  set r := (2 * X + D) % (2 * D)
  have hlo : -D ≤ r - D := by
    rw [← Int.zero_add (-D), show r - D = r + (-D) by ring]
    exact Int.add_le_add_right hrem0 (-D)
  have hhi : r - D ≤ D := by
    apply int_le_of_sub_nonneg
    rw [show D - (r - D) = 2 * D - r by ring]
    exact int_sub_nonneg_of_le (Int.le_of_lt hrem_lt)
  have habs : |r - D| ≤ D := abs_le.mpr ⟨hlo, hhi⟩
  refine ⟨habs, ?_⟩
  apply int_le_of_sub_nonneg
  rw [show D ^ 2 - (r - D) ^ 2 = (2 * D - r) * r by ring]
  exact Int.mul_nonneg (int_sub_nonneg_of_le (Int.le_of_lt hrem_lt)) hrem0

theorem gaussNormSq_nonneg (z : GaussInt) : 0 ≤ gaussNormSq z := by
  unfold gaussNormSq; exact Int.add_nonneg (int_mul_self_nonneg z.re) (int_mul_self_nonneg z.im)

theorem gaussNormSq_eq_zero_iff (z : GaussInt) : gaussNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    unfold gaussNormSq at hz
    have hre_sq : z.re * z.re = 0 := by
      have h1 : z.re * z.re ≤ 0 := by
        apply int_le_of_sub_nonneg
        rw [show 0 - z.re * z.re = z.im * z.im - (z.re * z.re + z.im * z.im) by ring, hz, Int.sub_zero]
        exact int_mul_self_nonneg z.im
      exact Int.le_antisymm h1 (int_mul_self_nonneg z.re)
    have him_sq : z.im * z.im = 0 := by
      have h1 : z.im * z.im ≤ 0 := by
        apply int_le_of_sub_nonneg
        rw [show 0 - z.im * z.im = z.re * z.re - (z.re * z.re + z.im * z.im) by ring, hz, Int.sub_zero]
        exact int_mul_self_nonneg z.re
      exact Int.le_antisymm h1 (int_mul_self_nonneg z.im)
    have hre : z.re = 0 := (Int.mul_eq_zero.mp hre_sq).elim id id
    have him : z.im = 0 := (Int.mul_eq_zero.mp him_sq).elim id id
    ext <;> assumption
  · rintro rfl; simp [gaussNormSq]

theorem gaussNormSq_pos_iff (z : GaussInt) : 0 < gaussNormSq z ↔ z ≠ 0 := by
  have hnn := gaussNormSq_nonneg z
  have hz := gaussNormSq_eq_zero_iff z
  constructor
  · intro hp h0
    have hz0 : gaussNormSq z = 0 := hz.mpr h0
    rw [hz0] at hp
    exact Int.lt_irrefl 0 hp
  · intro hne
    rcases Int.lt_or_eq_of_le hnn with hp | heq
    · exact hp
    · exact False.elim (hne (hz.mp heq.symm))

instance : NoZeroDivisors GaussInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hns : gaussNormSq a * gaussNormSq b = 0 := by
      rw [← gaussNormSq_mul, hab, (gaussNormSq_eq_zero_iff 0).mpr rfl]
    rcases Int.mul_eq_zero.mp hns with ha | hb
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
      rw [← heq]; exact hbd_re
    have h4im : 4 * (p.im - q.im * D) ^ 2 ≤ D ^ 2 := by
      have heq : (2 * p.im - 2 * D * roundHalfOpenZ p.im D) ^ 2 = 4 * (p.im - q.im * D) ^ 2 := by
        dsimp only [q]; ring
      rw [← heq]; exact hbd_im
    have h4mul : 4 * gaussNormSq (p - q * ⟨D, 0⟩) ≤ 2 * D ^ 2 := by
      unfold gaussNormSq; rw [hpq_re, hpq_im]
      rw [show 4 * ((p.re - q.re * D) * (p.re - q.re * D) + (p.im - q.im * D) * (p.im - q.im * D)) =
          4 * (p.re - q.re * D) ^ 2 + 4 * (p.im - q.im * D) ^ 2 by ring,
        show 2 * D ^ 2 = D ^ 2 + D ^ 2 by ring]
      exact Int.add_le_add h4re h4im
    rw [← hns_mul] at h4mul
    have h2 : 0 ≤ (D - 2 * gaussNormSq (α - q * β)) * D := by
      have hsub := int_sub_nonneg_of_le h4mul
      have hfact : 2 * D ^ 2 - 4 * (gaussNormSq (α - q * β) * D) =
          2 * ((D - 2 * gaussNormSq (α - q * β)) * D) := by ring
      rw [hfact] at hsub
      exact int_le_of_not_lt (fun hlt =>
        have hlt2 : 2 * ((D - 2 * gaussNormSq (α - q * β)) * D) < 0 := by
          rw [show 2 * ((D - 2 * gaussNormSq (α - q * β)) * D) =
              ((D - 2 * gaussNormSq (α - q * β)) * D) + ((D - 2 * gaussNormSq (α - q * β)) * D) by ring]
          exact Int.add_neg hlt hlt
        Int.lt_irrefl 0 (Int.lt_of_le_of_lt hsub hlt2))
    exact int_le_of_sub_nonneg (int_mul_nonneg_cancel_pos_right hD h2)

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
      have hle : gaussNormSq π ≤ gaussNormSq (gaussQRSignature α π).remainder := by
        calc gaussNormSq π = 1 * gaussNormSq π := (Int.one_mul _).symm
          _ ≤ gaussNormSq (q' - (gaussQRSignature α π).quotient) * gaussNormSq π :=
              Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hπ_pos)
          _ = gaussNormSq (gaussQRSignature α π).remainder := hns
      have h2le : 2 * gaussNormSq π ≤ 2 * gaussNormSq (gaussQRSignature α π).remainder := by
        rw [show 2 * gaussNormSq π = gaussNormSq π + gaussNormSq π by ring,
          show 2 * gaussNormSq (gaussQRSignature α π).remainder =
            gaussNormSq (gaussQRSignature α π).remainder + gaussNormSq (gaussQRSignature α π).remainder by ring]
        exact Int.add_le_add hle hle
      have hlt2 : gaussNormSq π < 2 * gaussNormSq π := by
        calc gaussNormSq π = 0 + gaussNormSq π := (Int.zero_add _).symm
          _ < gaussNormSq π + gaussNormSq π := Int.add_lt_add_right hπ_pos _
          _ = 2 * gaussNormSq π := by ring
      exact Int.lt_irrefl (gaussNormSq π) (Int.lt_of_lt_of_le hlt2 (Int.le_trans h2le hbd))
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
      have hle : gaussNormSq (π * π) ≤ gaussNormSq (gaussQRSignature α (π * π)).remainder := by
        calc gaussNormSq (π * π) = 1 * gaussNormSq (π * π) := (Int.one_mul _).symm
          _ ≤ gaussNormSq (u - (gaussQRSignature α (π * π)).quotient) * gaussNormSq (π * π) :=
              Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hp)
          _ = gaussNormSq (gaussQRSignature α (π * π)).remainder := hns
      have h2le : 2 * gaussNormSq (π * π) ≤ 2 * gaussNormSq (gaussQRSignature α (π * π)).remainder := by
        rw [show 2 * gaussNormSq (π * π) = gaussNormSq (π * π) + gaussNormSq (π * π) by ring,
          show 2 * gaussNormSq (gaussQRSignature α (π * π)).remainder =
            gaussNormSq (gaussQRSignature α (π * π)).remainder +
              gaussNormSq (gaussQRSignature α (π * π)).remainder by ring]
        exact Int.add_le_add hle hle
      have hlt2 : gaussNormSq (π * π) < 2 * gaussNormSq (π * π) := by
        calc gaussNormSq (π * π) = 0 + gaussNormSq (π * π) := (Int.zero_add _).symm
          _ < gaussNormSq (π * π) + gaussNormSq (π * π) := Int.add_lt_add_right hp _
          _ = 2 * gaussNormSq (π * π) := by ring
      exact Int.lt_irrefl (gaussNormSq (π * π)) (Int.lt_of_lt_of_le hlt2 (Int.le_trans h2le hbd))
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
    simp only [gaussConj, gaussI, gauss_mul_re, gauss_mul_im]
    exact ⟨by rw [show 0 * z.re - -1 * z.im = z.im by ring]; exact h2.2,
      by rw [show 0 * z.im + -1 * z.re = -z.re by ring]; exact Int.neg_nonneg_of_nonpos h2.1⟩
  · obtain ⟨hn, hm⟩ := hunit (-1) (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩
    simp only [gaussConj, gauss_neg_re, gauss_one_re, gauss_neg_im, gauss_one_im, neg_zero,
      gauss_mul_re, gauss_mul_im, zero_mul, sub_zero, add_zero]
    exact ⟨by rw [neg_mul, one_mul]; exact Int.neg_pos_of_neg h3.1,
      by rw [neg_mul, one_mul]; exact Int.neg_nonneg_of_nonpos h3.2⟩
  · obtain ⟨hn, hm⟩ := hunit (-gaussI) (Or.inr (Or.inr (Or.inr rfl)))
    have hre_nn : 0 ≤ z.re := by
      by_contra hlt
      have hlt' : z.re < 0 := int_lt_of_not_le hlt
      by_cases him : 0 < z.im
      · exact h2 ⟨Int.le_of_lt hlt', him⟩
      · exact h3 ⟨hlt', int_le_of_not_lt him⟩
    have him_neg : z.im < 0 := by
      by_contra hge
      have him0 : 0 ≤ z.im := int_le_of_not_lt hge
      by_cases hre0 : z.re = 0
      · by_cases him0' : z.im = 0
        · exact hz (by ext <;> assumption)
        · exact h2 ⟨hre0 ▸ Int.le_refl 0, int_lt_of_le_of_ne him0 (fun h => him0' h.symm)⟩
      · exact h1 ⟨int_lt_of_le_of_ne hre_nn (fun h => hre0 h.symm), him0⟩
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩
    simp only [gaussConj, gaussI, gauss_neg_re, gauss_neg_im, gauss_mul_re, gauss_mul_im,
      neg_neg]
    exact ⟨by rw [show -0 * z.re - 1 * z.im = -z.im by ring]; exact Int.neg_pos_of_neg him_neg,
      by rw [show -0 * z.im + 1 * z.re = z.re by ring]; exact hre_nn⟩

theorem gaussPrimaryQ1_product_unit_carry {a b : GaussInt}
    (ha : gaussInPrimaryQ1 a) (hb : gaussInPrimaryQ1 b) :
    gaussInPrimaryQ1 (a * b) ∨ gaussInPrimaryQ1 ((-gaussI) * (a * b)) := by
  by_cases hre : 0 < (a * b).re
  · left
    refine ⟨hre, ?_⟩
    simp only [gauss_mul_im]
    exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt ha.1) hb.2)
      (Int.mul_nonneg ha.2 (Int.le_of_lt hb.1))
  · right
    have him_pos : 0 < (a * b).im := by
      simp only [gauss_mul_im]
      rcases Int.lt_or_eq_of_le ha.2 with ha_pos | ha0
      · have h1 : 0 ≤ a.re * b.im := Int.mul_nonneg (Int.le_of_lt ha.1) hb.2
        have h2 : 0 < a.im * b.re := Int.mul_pos ha_pos hb.1
        rw [← Int.zero_add 0]
        exact Int.add_lt_add_of_le_of_lt h1 h2
      · rcases Int.lt_or_eq_of_le hb.2 with hb_pos | hb0
        · have : a.re * b.im + a.im * b.re = a.re * b.im := by rw [← ha0]; ring
          rw [this]; exact Int.mul_pos ha.1 hb_pos
        · exfalso; apply hre; simp only [gauss_mul_re, ← ha0, ← hb0, mul_zero, sub_zero]
          exact Int.mul_pos ha.1 hb.1
    refine ⟨?_, ?_⟩
    · simp only [gaussI, gauss_neg_re, gauss_mul_re, zero_mul, neg_mul, one_mul, zero_sub,
        neg_neg]
      exact him_pos
    · simp only [gaussI, gauss_neg_im, gauss_mul_im, zero_mul, neg_mul, one_mul, zero_add]
      exact Int.neg_nonneg_of_nonpos (int_le_of_not_lt hre)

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

private lemma int_mul_pos_cancel_left {c a : ℤ} (hc : 0 < c) (h : c * a = 0) : a = 0 :=
  (Int.mul_eq_zero.mp h).resolve_left (Int.ne_of_gt hc)

private lemma int_four_mul_nonneg_cancel {a : ℤ} (h : 0 ≤ 4 * a) : 0 ≤ a :=
  int_mul_nonneg_cancel_pos_right (Int.ofNat_lt.mpr (Nat.succ_pos 3)) (by rw [Int.mul_comm]; exact h)

theorem eisenNormSq_nonneg (z : EisenInt) : 0 ≤ eisenNormSq z := by
  have h4 : 0 ≤ 4 * eisenNormSq z := by
    have hid : 4 * eisenNormSq z = (2 * z.re - z.om) * (2 * z.re - z.om) + 3 * (z.om * z.om) := by
      unfold eisenNormSq; ring
    rw [hid]
    exact Int.add_nonneg (int_mul_self_nonneg _)
      (Int.mul_nonneg (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos 2))) (int_mul_self_nonneg _))
  exact int_four_mul_nonneg_cancel h4

theorem eisenNormSq_eq_zero_iff (z : EisenInt) : eisenNormSq z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h4 : (2 * z.re - z.om) * (2 * z.re - z.om) + 3 * (z.om * z.om) = 0 := by
      have hid : 4 * eisenNormSq z = (2 * z.re - z.om) * (2 * z.re - z.om) + 3 * (z.om * z.om) := by
        unfold eisenNormSq; ring
      rw [← hid, hz, Int.mul_zero]
    have h1 : 0 ≤ (2 * z.re - z.om) * (2 * z.re - z.om) := int_mul_self_nonneg _
    have h2 : 0 ≤ 3 * (z.om * z.om) :=
      Int.mul_nonneg (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos 2))) (int_mul_self_nonneg _)
    have hom3 : 3 * (z.om * z.om) = 0 := by
      have hle : 3 * (z.om * z.om) ≤ 0 := by
        apply int_le_of_sub_nonneg
        rw [show 0 - 3 * (z.om * z.om) = (2 * z.re - z.om) * (2 * z.re - z.om) -
            ((2 * z.re - z.om) * (2 * z.re - z.om) + 3 * (z.om * z.om)) by ring, h4, Int.sub_zero]
        exact h1
      exact Int.le_antisymm hle h2
    have hom_sq : z.om * z.om = 0 := int_mul_pos_cancel_left (Int.ofNat_lt.mpr (Nat.succ_pos 2)) hom3
    have hom : z.om = 0 := (Int.mul_eq_zero.mp hom_sq).elim id id
    rw [hom] at h4
    simp only [Int.mul_zero, Int.sub_zero, Int.add_zero] at h4
    have h2re : 2 * z.re = 0 := (Int.mul_eq_zero.mp h4).elim id id
    have hre : z.re = 0 := int_mul_pos_cancel_left (Int.ofNat_lt.mpr (Nat.succ_pos 1)) h2re
    ext <;> assumption
  · rintro rfl; simp [eisenNormSq]

theorem eisenNormSq_pos_iff (z : EisenInt) : 0 < eisenNormSq z ↔ z ≠ 0 := by
  have hnn := eisenNormSq_nonneg z
  have hz := eisenNormSq_eq_zero_iff z
  constructor
  · intro hp h0
    have hz0 : eisenNormSq z = 0 := hz.mpr h0
    rw [hz0] at hp
    exact Int.lt_irrefl 0 hp
  · intro hne
    rcases Int.lt_or_eq_of_le hnn with hp | heq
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
  have ha0 : 0 ≤ a := int_sub_nonneg_of_le h1
  have hb0 : 0 ≤ b := int_sub_nonneg_of_le h2
  have haD : 0 ≤ D - a := by
    rw [show D - a = 2 * u - v by dsimp only [a]; ring]
    exact int_sub_nonneg_of_le (Int.le_trans hvu (by
      apply int_le_of_sub_nonneg; rw [show 2 * u - u = u by ring]
      exact Int.le_trans hv0 hvu))
  have hbD : 0 ≤ D - b := by
    rw [show D - b = u + v by dsimp only [b]; ring]
    exact Int.add_nonneg (Int.le_trans hv0 hvu) hv0
  have hid : 3 * (D * D - 3 * (u * u - u * v + v * v)) =
      3 * (a * (D - a) + b * (D - b) + a * b) := by
    dsimp only [a, b]; ring
  have hpos : 0 ≤ 3 * (a * (D - a) + b * (D - b) + a * b) :=
    Int.mul_nonneg (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos 2)))
      (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg ha0 haD) (Int.mul_nonneg hb0 hbD))
        (Int.mul_nonneg ha0 hb0))
  rw [← hid] at hpos
  exact int_le_of_sub_nonneg (int_mul_nonneg_cancel_pos_right (Int.ofNat_lt.mpr (Nat.succ_pos 2))
    (by rw [Int.mul_comm]; exact hpos))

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
        have h2lt : D < u + v := int_lt_of_not_le h2
        have hreg := eisen_region1_bound (u := D - v) (v := D - u) (D := D)
          (int_sub_nonneg_of_le huD)
          (int_le_of_sub_nonneg (by rw [show (D - v) - (D - u) = u - v by ring]; exact int_sub_nonneg_of_le hvu))
          (int_le_of_sub_nonneg (by rw [show D - (2 * (D - v) - (D - u)) = 2 * v - u by ring]; exact int_sub_nonneg_of_le (by
            apply int_le_of_sub_nonneg; rw [show 2 * v - u = (u + v) - (2 * u - v) by ring]
            exact int_sub_nonneg_of_le (Int.le_trans h1 (Int.le_of_lt h2lt)))))
          (int_le_of_sub_nonneg (by rw [show D - ((D - v) + (D - u)) = (u + v) - D by ring]; exact int_sub_nonneg_of_le (Int.le_of_lt h2lt)))
        rw [show (u - D) * (u - D) - (u - D) * (v - D) + (v - D) * (v - D) =
            (D - v) * (D - v) - (D - v) * (D - u) + (D - u) * (D - u) by ring]
        exact hreg
    · have h1lt : D < 2 * u - v := int_lt_of_not_le h1
      by_cases h2 : 2 * v ≤ u
      · right; left
        have hreg := eisen_region1_bound (u := D - u + v) (v := v) (D := D)
          hv0
          (int_le_of_sub_nonneg (by rw [show (D - u + v) - v = D - u by ring]; exact int_sub_nonneg_of_le huD))
          (int_le_of_sub_nonneg (by rw [show D - (2 * (D - u + v) - v) = (2 * u - v) - D by ring]; exact int_sub_nonneg_of_le (Int.le_of_lt h1lt)))
          (int_le_of_sub_nonneg (by rw [show D - ((D - u + v) + v) = u - 2 * v by ring]; exact int_sub_nonneg_of_le h2))
        rw [show (u - D) * (u - D) - (u - D) * v + v * v =
            (D - u + v) * (D - u + v) - (D - u + v) * v + v * v by ring]
        exact hreg
      · right; right
        have h2lt : u < 2 * v := int_lt_of_not_le h2
        have huvD : D ≤ u + v := by
          apply int_le_of_sub_nonneg
          rw [show u + v - D = ((2 * u - v) - D) + (2 * v - u) by ring]
          exact Int.add_nonneg (int_sub_nonneg_of_le (Int.le_of_lt h1lt)) (int_sub_nonneg_of_le (Int.le_of_lt h2lt))
        have hreg := eisen_region1_bound (u := D - v) (v := D - u) (D := D)
          (int_sub_nonneg_of_le huD)
          (int_le_of_sub_nonneg (by rw [show (D - v) - (D - u) = u - v by ring]; exact int_sub_nonneg_of_le hvu))
          (int_le_of_sub_nonneg (by rw [show D - (2 * (D - v) - (D - u)) = 2 * v - u by ring]; exact int_sub_nonneg_of_le (Int.le_of_lt h2lt)))
          (int_le_of_sub_nonneg (by rw [show D - ((D - v) + (D - u)) = u + v - D by ring]; exact int_sub_nonneg_of_le huvD))
        rw [show (u - D) * (u - D) - (u - D) * (v - D) + (v - D) * (v - D) =
            (D - v) * (D - v) - (D - v) * (D - u) + (D - u) * (D - u) by ring]
        exact hreg
  by_cases hyx : y ≤ x
  · rcases htri x y hy0 hyx hxD with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · have hxy : x ≤ y := Int.le_of_lt (int_lt_of_not_le hyx)
    rcases htri y x hx0 hxy hyD with h | h | h
    · exact Or.inl (by rw [show x * x - x * y + y * y = y * y - y * x + x * x by ring]; exact h)
    · exact Or.inr (Or.inr (Or.inl (by rw [show x * x - x * (y - D) + (y - D) * (y - D) = (y - D) * (y - D) - (y - D) * x + x * x by ring]; exact h)))
    · exact Or.inr (Or.inr (Or.inr (by rw [show (x - D) * (x - D) - (x - D) * (y - D) + (y - D) * (y - D) = (y - D) * (y - D) - (y - D) * (x - D) + (x - D) * (x - D) by ring]; exact h)))

private lemma bestEisenCorner_le (α β q₀ : EisenInt) :
    eisenNormSq (α - bestEisenCorner α β q₀ * β) ≤ eisenNormSq (α - q₀ * β) ∧
    eisenNormSq (α - bestEisenCorner α β q₀ * β) ≤ eisenNormSq (α - (q₀ + ⟨1, 0⟩) * β) ∧
    eisenNormSq (α - bestEisenCorner α β q₀ * β) ≤ eisenNormSq (α - (q₀ + ⟨0, 1⟩) * β) ∧
    eisenNormSq (α - bestEisenCorner α β q₀ * β) ≤ eisenNormSq (α - (q₀ + ⟨1, 1⟩) * β) := by
  let f : EisenInt → ℤ := fun u => eisenNormSq (α - u * β)
  have hpick : ∀ u v : EisenInt,
      f (if f u ≤ f v then u else v) ≤ f u ∧ f (if f u ≤ f v then u else v) ≤ f v := fun u v => by
    by_cases h : f u ≤ f v
    · rw [ite_eq_left h]; exact ⟨Int.le_refl _, h⟩
    · rw [ite_eq_right h]; exact ⟨Int.le_of_lt (int_lt_of_not_le h), Int.le_refl _⟩
  let u1 := if f q₀ ≤ f (q₀ + ⟨1, 0⟩) then q₀ else q₀ + ⟨1, 0⟩
  let u2 := if f (q₀ + ⟨0, 1⟩) ≤ f (q₀ + ⟨1, 1⟩) then q₀ + ⟨0, 1⟩ else q₀ + ⟨1, 1⟩
  have hu1 := hpick q₀ (q₀ + ⟨1, 0⟩)
  have hu2 := hpick (q₀ + ⟨0, 1⟩) (q₀ + ⟨1, 1⟩)
  have hq_spec := hpick u1 u2
  change f (bestEisenCorner α β q₀) ≤ f q₀ ∧ f (bestEisenCorner α β q₀) ≤ f (q₀ + ⟨1, 0⟩) ∧
    f (bestEisenCorner α β q₀) ≤ f (q₀ + ⟨0, 1⟩) ∧ f (bestEisenCorner α β q₀) ≤ f (q₀ + ⟨1, 1⟩)
  change f (if f u1 ≤ f u2 then u1 else u2) ≤ f u1 ∧
    f (if f u1 ≤ f u2 then u1 else u2) ≤ f u2 at hq_spec
  have hq_eq : bestEisenCorner α β q₀ = if f u1 ≤ f u2 then u1 else u2 := rfl
  rw [hq_eq]
  exact ⟨Int.le_trans hq_spec.1 hu1.1, Int.le_trans hq_spec.1 hu1.2,
    Int.le_trans hq_spec.2 hu2.1, Int.le_trans hq_spec.2 hu2.2⟩

private lemma eisen_voronoi_choose_corner (α β p q c00 c10 c01 c11 : EisenInt) (D x y : ℤ) (hD : 0 < D)
    (hx0 : 0 ≤ x) (hxD : x ≤ D) (hy0 : 0 ≤ y) (hyD : y ≤ D)
    (hns_eq : ∀ u : EisenInt, eisenNormSq (α - u * β) * D = eisenNormSq (p - u * ⟨D, 0⟩))
    (hq_best : eisenNormSq (α - q * β) ≤ eisenNormSq (α - c00 * β) ∧
      eisenNormSq (α - q * β) ≤ eisenNormSq (α - c10 * β) ∧
      eisenNormSq (α - q * β) ≤ eisenNormSq (α - c01 * β) ∧
      eisenNormSq (α - q * β) ≤ eisenNormSq (α - c11 * β))
    (hc00 : eisenNormSq (p - c00 * ⟨D, 0⟩) = x * x - x * y + y * y)
    (hc10 : eisenNormSq (p - c10 * ⟨D, 0⟩) = (x - D) * (x - D) - (x - D) * y + y * y)
    (hc01 : eisenNormSq (p - c01 * ⟨D, 0⟩) = x * x - x * (y - D) + (y - D) * (y - D))
    (hc11 : eisenNormSq (p - c11 * ⟨D, 0⟩) = (x - D) * (x - D) - (x - D) * (y - D) + (y - D) * (y - D)) :
    3 * eisenNormSq (α - q * β) ≤ D := by
  have hmul_best : ∀ u : EisenInt, eisenNormSq (α - q * β) ≤ eisenNormSq (α - u * β) →
      3 * eisenNormSq (α - q * β) * D ≤ 3 * eisenNormSq (p - u * ⟨D, 0⟩) := fun u hu => by
    have h1 : 3 * eisenNormSq (α - q * β) ≤ 3 * eisenNormSq (α - u * β) :=
      Int.mul_le_mul_of_nonneg_left hu (Int.le_of_lt (Int.ofNat_lt.mpr (Nat.succ_pos 2)))
    have h2 : 3 * eisenNormSq (α - q * β) * D ≤ 3 * eisenNormSq (α - u * β) * D :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hD)
    calc 3 * eisenNormSq (α - q * β) * D
        ≤ 3 * eisenNormSq (α - u * β) * D := h2
      _ = 3 * (eisenNormSq (α - u * β) * D) := Int.mul_assoc _ _ _
      _ = 3 * eisenNormSq (p - u * ⟨D, 0⟩) := by rw [hns_eq u]
  have hmin_le : 3 * eisenNormSq (α - q * β) * D ≤ D * D := by
    rcases eisen_rhombus_voronoi_bound hx0 hxD hy0 hyD with h | h | h | h
    · have h' : 3 * eisenNormSq (p - c00 * ⟨D, 0⟩) ≤ D * D := by rw [hc00]; exact h
      exact Int.le_trans (hmul_best c00 hq_best.1) h'
    · have h' : 3 * eisenNormSq (p - c10 * ⟨D, 0⟩) ≤ D * D := by rw [hc10]; exact h
      exact Int.le_trans (hmul_best c10 hq_best.2.1) h'
    · have h' : 3 * eisenNormSq (p - c01 * ⟨D, 0⟩) ≤ D * D := by rw [hc01]; exact h
      exact Int.le_trans (hmul_best c01 hq_best.2.2.1) h'
    · have h' : 3 * eisenNormSq (p - c11 * ⟨D, 0⟩) ≤ D * D := by rw [hc11]; exact h
      exact Int.le_trans (hmul_best c11 hq_best.2.2.2) h'
  have hsub : 0 ≤ (D - 3 * eisenNormSq (α - q * β)) * D := by
    rw [show (D - 3 * eisenNormSq (α - q * β)) * D = D * D - 3 * eisenNormSq (α - q * β) * D by ring]
    exact int_sub_nonneg_of_le hmin_le
  exact int_le_of_sub_nonneg (int_mul_nonneg_cancel_pos_right hD hsub)

private lemma eisen_qr_bound_aux (α β : EisenInt) (hβ : β ≠ 0)
    (D : ℤ) (hD_eq : D = eisenNormSq β)
    (p : EisenInt) (hp_eq : p = α * eisenConj β)
    (q₀ : EisenInt) (hq0_re : q₀.re = p.re / D) (hq0_om : q₀.om = p.om / D)
    (q : EisenInt) (hq_eq : q = bestEisenCorner α β q₀) :
    3 * eisenNormSq (α - q * β) ≤ D := by
  have hD : 0 < D := hD_eq ▸ (eisenNormSq_pos_iff β).mpr hβ
  have hmul_conj : β * eisenConj β = ⟨D, 0⟩ := by
    ext
    · simp only [eisen_mul_re, eisenConj, hD_eq, eisenNormSq]; ring
    · simp only [eisen_mul_om, eisenConj]; ring
  have hns_conj : eisenNormSq (eisenConj β) = D := by
    rw [hD_eq]; unfold eisenNormSq eisenConj; ring
  have hns_eq : ∀ u : EisenInt, eisenNormSq (α - u * β) * D = eisenNormSq (p - u * ⟨D, 0⟩) := fun u => by
    have hkey : (α - u * β) * eisenConj β = p - u * ⟨D, 0⟩ := by
      calc (α - u * β) * eisenConj β = α * eisenConj β - u * (β * eisenConj β) := by ring
        _ = p - u * ⟨D, 0⟩ := by rw [hmul_conj, hp_eq]
    calc eisenNormSq (α - u * β) * D
        = eisenNormSq (α - u * β) * eisenNormSq (eisenConj β) := by rw [hns_conj]
      _ = eisenNormSq ((α - u * β) * eisenConj β) := (eisenNormSq_mul _ _).symm
      _ = eisenNormSq (p - u * ⟨D, 0⟩) := by rw [hkey]
  have hbest_le : eisenNormSq (α - q * β) ≤ eisenNormSq (α - q₀ * β) ∧
      eisenNormSq (α - q * β) ≤ eisenNormSq (α - (q₀ + ⟨1, 0⟩) * β) ∧
      eisenNormSq (α - q * β) ≤ eisenNormSq (α - (q₀ + ⟨0, 1⟩) * β) ∧
      eisenNormSq (α - q * β) ≤ eisenNormSq (α - (q₀ + ⟨1, 1⟩) * β) := by
    rw [hq_eq]; exact bestEisenCorner_le α β q₀
  have hxy : ∃ x y : ℤ, x = p.re % D ∧ y = p.om % D := ⟨p.re % D, p.om % D, rfl, rfl⟩
  rcases hxy with ⟨x, y, hx_eq, hy_eq⟩
  have hx0 : 0 ≤ x := hx_eq ▸ Int.emod_nonneg _ (Int.ne_of_gt hD)
  have hy0 : 0 ≤ y := hy_eq ▸ Int.emod_nonneg _ (Int.ne_of_gt hD)
  have hxD : x ≤ D := hx_eq ▸ Int.le_of_lt (Int.emod_lt_of_pos _ hD)
  have hyD : y ≤ D := hy_eq ▸ Int.le_of_lt (Int.emod_lt_of_pos _ hD)
  have hdx : p.re - q₀.re * D = x := by
    have hdiv : p.re = q₀.re * D + x := by
      calc p.re = D * (p.re / D) + p.re % D := (Int.mul_ediv_add_emod p.re D).symm
        _ = q₀.re * D + x := by rw [← hq0_re, ← hx_eq, Int.mul_comm]
    rw [hdiv]; ring
  have hdy : p.om - q₀.om * D = y := by
    have hdiv : p.om = q₀.om * D + y := by
      calc p.om = D * (p.om / D) + p.om % D := (Int.mul_ediv_add_emod p.om D).symm
        _ = q₀.om * D + y := by rw [← hq0_om, ← hy_eq, Int.mul_comm]
    rw [hdiv]; ring
  have hc00 : eisenNormSq (p - q₀ * ⟨D, 0⟩) = x * x - x * y + y * y := by
    unfold eisenNormSq
    have hr : (p - q₀ * ⟨D, 0⟩).re = x := by
      calc (p - q₀ * ⟨D, 0⟩).re = p.re - (q₀.re * D - q₀.om * 0) := rfl
        _ = p.re - q₀.re * D := by ring
        _ = x := hdx
    have ho : (p - q₀ * ⟨D, 0⟩).om = y := by
      calc (p - q₀ * ⟨D, 0⟩).om = p.om - (q₀.re * 0 + q₀.om * D - q₀.om * 0) := rfl
        _ = p.om - q₀.om * D := by ring
        _ = y := hdy
    rw [hr, ho]
  have hc10 : eisenNormSq (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩) = (x - D) * (x - D) - (x - D) * y + y * y := by
    unfold eisenNormSq
    have hr : (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩).re = x - D := by
      calc (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩).re = p.re - ((q₀.re + 1) * D - (q₀.om + 0) * 0) := rfl
        _ = (p.re - q₀.re * D) - D := by ring
        _ = x - D := by rw [hdx]
    have ho : (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩).om = y := by
      calc (p - (q₀ + ⟨1, 0⟩) * ⟨D, 0⟩).om = p.om - ((q₀.re + 1) * 0 + (q₀.om + 0) * D - (q₀.om + 0) * 0) := rfl
        _ = p.om - q₀.om * D := by ring
        _ = y := hdy
    rw [hr, ho]
  have hc01 : eisenNormSq (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩) = x * x - x * (y - D) + (y - D) * (y - D) := by
    unfold eisenNormSq
    have hr : (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩).re = x := by
      calc (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩).re = p.re - ((q₀.re + 0) * D - (q₀.om + 1) * 0) := rfl
        _ = p.re - q₀.re * D := by ring
        _ = x := hdx
    have ho : (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩).om = y - D := by
      calc (p - (q₀ + ⟨0, 1⟩) * ⟨D, 0⟩).om = p.om - ((q₀.re + 0) * 0 + (q₀.om + 1) * D - (q₀.om + 1) * 0) := rfl
        _ = (p.om - q₀.om * D) - D := by ring
        _ = y - D := by rw [hdy]
    rw [hr, ho]
  have hc11 : eisenNormSq (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩) =
      (x - D) * (x - D) - (x - D) * (y - D) + (y - D) * (y - D) := by
    unfold eisenNormSq
    have hr : (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩).re = x - D := by
      calc (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩).re = p.re - ((q₀.re + 1) * D - (q₀.om + 1) * 0) := rfl
        _ = (p.re - q₀.re * D) - D := by ring
        _ = x - D := by rw [hdx]
    have ho : (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩).om = y - D := by
      calc (p - (q₀ + ⟨1, 1⟩) * ⟨D, 0⟩).om = p.om - ((q₀.re + 1) * 0 + (q₀.om + 1) * D - (q₀.om + 1) * 0) := rfl
        _ = (p.om - q₀.om * D) - D := by ring
        _ = y - D := by rw [hdy]
    rw [hr, ho]
  refine eisen_voronoi_choose_corner α β p q q₀ (q₀ + ⟨1, 0⟩) (q₀ + ⟨0, 1⟩) (q₀ + ⟨1, 1⟩)
    D x y hD hx0 hxD hy0 hyD hns_eq ?_ ?_ ?_ ?_ ?_
  · exact hbest_le
  · exact hc00
  · exact hc10
  · exact hc01
  · exact hc11

theorem eisenQRSignature_normSq_bound (α β : EisenInt) :
    3 * eisenNormSq (eisenQRSignature α β).remainder ≤ eisenNormSq β := by
  by_cases hβ : β = 0
  · subst hβ; simp [eisenQRSignature_bangZero, eisenNormSq]
  · unfold eisenQRSignature
    rw [ite_eq_right hβ]
    exact eisen_qr_bound_aux α β hβ (eisenNormSq β) rfl (α * eisenConj β) rfl
      ⟨(α * eisenConj β).re / eisenNormSq β, (α * eisenConj β).om / eisenNormSq β⟩ rfl rfl
      (bestEisenCorner α β ⟨(α * eisenConj β).re / eisenNormSq β, (α * eisenConj β).om / eisenNormSq β⟩) rfl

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
