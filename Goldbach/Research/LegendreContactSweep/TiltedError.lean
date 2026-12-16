import Goldbach.Research.LegendreContactSweep.ReciprocalStep
import Goldbach.Research.LegendreContactSweep.SlideEnvelope

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {a b r x z y : ℚ}

theorem tilt_positive (hp : 0 < r) (hb : r ≤ b)
    (hl : r*x-r^2 ≤ z) (hu : z ≤ r*y+r^2) :
    x ≤ z*r⁻¹+b ∧ z*r⁻¹ ≤ y+b := by
  rw [← div_eq_mul_inv,← sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [hl,hu,mul_le_mul_of_nonneg_left hb hp.le]

theorem tilt_negative (hp : 0 < -r) (hb : -r ≤ b)
    (hl : r*x-r^2 ≤ z) (hu : z ≤ r*y+r^2) :
    z*r⁻¹ ≤ x+b ∧ y ≤ z*r⁻¹+b := by
  have he := tilt_positive (x := y) (y := x) (z := -z) hp hb
    (by linarith only [hu]) (by linarith only [hl])
  simpa only [inv_neg,neg_mul_neg] using he.symm

def sweepCost (K h : ℕ) (a b : ℚ) := (K:ℚ)*b+h+h*a⁻¹/4

def centeredSweep (X d e s H : ℕ) := ∑ i ∈ range H, (1 - 2 * clippedSaw X d e s i)

variable {d e s k K X j : ℕ}

theorem tilted_error (hd : 0 < d) (he : 0 < e) (hs : 0 < s)
    (ha : 0 < a) (hg : gapWindow (slideGap X d e s k j) K a b) :
    |centeredSweep X d e s (K+e*k)| ≤ sweepCost K (e*k) a b := by
  let f := fun i => parabolaDigit (clippedSaw X d e s i)
  let δ := slideGap X d e s k j
  let v := fun i => 1-2*clippedSaw X d e s i
  have hv : ∀ i, |v i| ≤ 1 := by
    intro i
    obtain ⟨h0,h1⟩ := clipped_unit hd he hs X i
    rw [abs_le]
    unfold v
    constructor <;> linarith only [h0,h1]
  have hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1/4 := fun i =>
    parabola_window (clipped_unit hd he hs X i).1 (clipped_unit hd he hs X i).2
  have hA := gap_abel f δ (e*k) hf ha (gap_mono X d e s k j hd hs) hg
  refine shift_squeeze (h := e*k) v _ _ hv hA ?_
  rcases hg with hg|hg
  · left
    intro i hi
    exact tilt_positive (ha.trans_le (hg i hi).1) (hg i hi).2
      (gap_quadratic hd he hs X k j i).1 (gap_quadratic hd he hs X k j i).2
  · right
    intro i hi
    apply tilt_negative
    · linarith only [ha,(hg i hi).2]
    · linarith only [(hg i hi).1]
    · exact (gap_quadratic hd he hs X k j i).1
    · exact (gap_quadratic hd he hs X k j i).2

theorem centered_trivial (hd : 0 < d) (he : 0 < e) (hs : 0 < s) (X H : ℕ) :
    |centeredSweep X d e s H| ≤ H := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range H, (1:ℚ) := by
      refine sum_le_sum fun i _ => ?_
      have h := clipped_unit hd he hs X i
      rw [abs_le]
      constructor <;> linarith only [h]
    _ = _ := by simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
