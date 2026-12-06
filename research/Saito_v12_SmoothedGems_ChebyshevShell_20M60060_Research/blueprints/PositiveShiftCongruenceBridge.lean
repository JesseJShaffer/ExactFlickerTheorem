import Mathlib

namespace Saito.Run28.PositiveShift

/-- A physical taper that is nonzero on every sampled shift is onto.
    This applies separately on a reversal sector when the taper is symmetric. -/
theorem taper_onto {ι : Type*} (a : ι → ℝ) (ha : ∀ j, a j ≠ 0) :
    Function.Surjective (fun x : ι → ℝ => fun j => a j * x j) := by
  intro y
  refine ⟨fun j => y j / a j, ?_⟩
  funext j
  change a j * (y j / a j) = y j
  field_simp [ha j]

/-- Every value of a homogeneous form ratio remains attainable under
    simultaneous pullback by an onto coordinate map. -/
theorem quotient_range {V : Type*} (T : V → V) (h : Function.Surjective T)
    (q b : V → ℝ) :
    Set.range (fun x => q (T x) / b (T x)) =
      Set.range (fun y => q y / b y) := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨T x, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, by rw [hx]⟩

theorem two_sides (D W : ℝ) : W + (2*D-W) = 2*D := by ring

/-- The signed receiver for a common positive window and normalization. -/
theorem signed_groups (A S Z I : ℝ) (h : A = I + S + Z) :
    1 - (I-S) = 1-A+2*S+Z := by rw [h]; ring

end Saito.Run28.PositiveShift
