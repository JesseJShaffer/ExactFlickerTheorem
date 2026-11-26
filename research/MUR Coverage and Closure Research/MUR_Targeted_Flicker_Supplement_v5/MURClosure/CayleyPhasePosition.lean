import Operations.MUR.MURWaveSymmetricSumRules
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact position and lifted phase of a native radius

The midpoint and natural radius are retained as the physical address. The
circle coordinates are a faithful encoding at a fixed positive midpoint.
The integral computes the lifted phase of that encoding; it introduces no
new candidate addresses and makes no survival or coverage assertion.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.Operations.MUR.MURWaveSymmetricSumRules
  (murRadiusTanPhiQ)

/-- Rational coordinate formulas evaluated at the original natural address. -/
noncomputable def nativeCayleyPosition (M r : ℕ) : ℝ × ℝ :=
  (((M : ℝ) ^ 2 - (r : ℝ) ^ 2) / ((M : ℝ) ^ 2 + (r : ℝ) ^ 2),
    2 * (M : ℝ) * (r : ℝ) / ((M : ℝ) ^ 2 + (r : ℝ) ^ 2))

/-- A real lift of the angle, built from the actual native rational tangent. -/
noncomputable def nativeCayleyPhase (M r : ℕ) : ℝ :=
  2 * Real.arctan (murRadiusTanPhiQ M r : ℝ)

private theorem cayley_den_pos {M : ℕ} (hM : 0 < M) (r : ℕ) :
    0 < (M : ℝ) ^ 2 + (r : ℝ) ^ 2 := by
  have h : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

/-- The native tangent casts to the same exact real quotient. -/
theorem nativeCayleyPhase_eq (M r : ℕ) :
    nativeCayleyPhase M r = 2 * Real.arctan ((r : ℝ) / (M : ℝ)) := by
  simp [nativeCayleyPhase, murRadiusTanPhiQ]

/-- Every encoded physical radius lies on the unit circle. -/
theorem nativeCayleyPosition_unit {M : ℕ} (hM : 0 < M) (r : ℕ) :
    (nativeCayleyPosition M r).1 ^ 2 + (nativeCayleyPosition M r).2 ^ 2 = 1 := by
  have hd := (cayley_den_pos hM r).ne'
  dsimp [nativeCayleyPosition]
  field_simp [hd]
  ring

/-- The chart recovers the native midpoint/radius slope exactly. -/
theorem nativeCayleyPosition_slope {M : ℕ} (hM : 0 < M) (r : ℕ) :
    (nativeCayleyPosition M r).2 / (1 + (nativeCayleyPosition M r).1) =
      (r : ℝ) / (M : ℝ) := by
  have hd := (cayley_den_pos hM r).ne'
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : 1 + (nativeCayleyPosition M r).1 =
      2 * (M : ℝ) ^ 2 / ((M : ℝ) ^ 2 + (r : ℝ) ^ 2) := by
    dsimp [nativeCayleyPosition]
    field_simp [hd]
    ring
  rw [hx]
  dsimp [nativeCayleyPosition]
  field_simp [hd, hm]

/-- Retaining the midpoint recovers the original integer radius. -/
theorem nativeCayleyPosition_radius {M : ℕ} (hM : 0 < M) (r : ℕ) :
    (M : ℝ) * ((nativeCayleyPosition M r).2 /
      (1 + (nativeCayleyPosition M r).1)) = (r : ℝ) := by
  rw [nativeCayleyPosition_slope hM]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hm]

/-- Distinct radii at a fixed midpoint cannot collapse to one circle position. -/
theorem nativeCayleyPosition_injective {M : ℕ} (hM : 0 < M) :
    Function.Injective (nativeCayleyPosition M) := by
  intro r s heq
  have hr := nativeCayleyPosition_radius hM r
  have hs := nativeCayleyPosition_radius hM s
  rw [heq] at hr
  have hcast : (r : ℝ) = (s : ℝ) := hr.symm.trans hs
  exact_mod_cast hcast

/-- The chart preserves every finite physical bank's cardinality exactly. -/
theorem card_image_nativeCayleyPosition {M : ℕ} (hM : 0 < M) (T : Finset ℕ) :
    (T.image (nativeCayleyPosition M)).card = T.card := by
  classical
  exact Finset.card_image_of_injective T (nativeCayleyPosition_injective hM)

/-- The explicit lifted angle locates the exact rational circle coordinates. -/
theorem nativeCayleyPosition_trig {M : ℕ} (hM : 0 < M) (r : ℕ) :
    Real.cos (nativeCayleyPhase M r) = (nativeCayleyPosition M r).1 ∧
      Real.sin (nativeCayleyPhase M r) = (nativeCayleyPosition M r).2 := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hd := (cayley_den_pos hM r).ne'
  have ht : 1 + ((r : ℝ) / (M : ℝ)) ^ 2 ≠ 0 := by positivity
  rw [nativeCayleyPhase_eq]
  constructor
  · rw [Real.cos_two_mul, Real.cos_sq_arctan]
    dsimp [nativeCayleyPosition]
    field_simp [hm, hd, ht]
    ring
  · have hs : Real.sin (Real.arctan ((r : ℝ) / (M : ℝ))) =
        ((r : ℝ) / (M : ℝ)) * Real.cos (Real.arctan ((r : ℝ) / (M : ℝ))) := by
      apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
      simpa only [Real.tan_eq_sin_div_cos] using Real.tan_arctan ((r : ℝ) / (M : ℝ))
    rw [Real.sin_two_mul, hs]
    rw [show 2 * (((r : ℝ) / (M : ℝ)) * Real.cos (Real.arctan ((r : ℝ) / (M : ℝ)))) *
          Real.cos (Real.arctan ((r : ℝ) / (M : ℝ))) =
        2 * ((r : ℝ) / (M : ℝ)) * Real.cos (Real.arctan ((r : ℝ) / (M : ℝ))) ^ 2 by ring]
    rw [Real.cos_sq_arctan]
    dsimp [nativeCayleyPosition]
    field_simp [hm, hd, ht]

/-- The physical nonnegative radius interval stays in one quarter arc. -/
theorem nativeCayleyPhase_quarter {M r : ℕ} (hM : 0 < M) (hr : r ≤ M) :
    0 ≤ nativeCayleyPhase M r ∧ nativeCayleyPhase M r ≤ Real.pi / 2 := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg r) hm.le
  have hr1 : (r : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hr)
  have hlo := Real.arctan_nonneg.mpr hr0
  have hhi := Real.arctan_mono hr1
  rw [Real.arctan_one] at hhi
  rw [nativeCayleyPhase_eq]
  constructor <;> linarith

/-- The lifted phase preserves the order of physical radii at a fixed midpoint. -/
theorem nativeCayleyPhase_strictMono {M : ℕ} (hM : 0 < M) :
    StrictMono (nativeCayleyPhase M) := by
  intro r s hrs
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiv : (r : ℝ) / (M : ℝ) < (s : ℝ) / (M : ℝ) :=
    (div_lt_div_iff_of_pos_right hm).mpr (by exact_mod_cast hrs)
  rw [nativeCayleyPhase_eq, nativeCayleyPhase_eq]
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono hdiv) (by norm_num)

/-- An exact oriented phase integral, with both original physical endpoints retained. -/
theorem nativeCayleyPhase_integral (M r s : ℕ) :
    (∫ x : ℝ in (r : ℝ)..(s : ℝ),
      2 * (M : ℝ) / ((M : ℝ) ^ 2 + x ^ 2)) =
        nativeCayleyPhase M s - nativeCayleyPhase M r := by
  simp_rw [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul, integral_div_sq_add_sq]
  rw [nativeCayleyPhase_eq, nativeCayleyPhase_eq]
  ring

/-- Integrating from the zero-radius boundary reconstructs the actual circle position. -/
theorem nativeCayleyPosition_of_phase_integral {M : ℕ} (hM : 0 < M) (r : ℕ) :
    let θ := ∫ x : ℝ in (0 : ℝ)..(r : ℝ),
      2 * (M : ℝ) / ((M : ℝ) ^ 2 + x ^ 2)
    (Real.cos θ, Real.sin θ) = nativeCayleyPosition M r := by
  have hzero : nativeCayleyPhase M 0 = 0 := by simp [nativeCayleyPhase_eq]
  change (Real.cos (∫ x : ℝ in (0 : ℝ)..(r : ℝ),
      2 * (M : ℝ) / ((M : ℝ) ^ 2 + x ^ 2)),
    Real.sin (∫ x : ℝ in (0 : ℝ)..(r : ℝ),
      2 * (M : ℝ) / ((M : ℝ) ^ 2 + x ^ 2))) = _
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) from rfl, nativeCayleyPhase_integral, hzero, sub_zero]
  exact Prod.ext (nativeCayleyPosition_trig hM r).1 (nativeCayleyPosition_trig hM r).2

end FiveUP.MUR.ReciprocalCofactor
