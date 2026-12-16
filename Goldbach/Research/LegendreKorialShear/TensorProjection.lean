import Goldbach.Research.LegendreKorialShear.TensorCorners

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def wedgeBoard (S T : Finset ℕ) (a b : ℕ → ℚ) (g : ℕ → ℕ → ℚ) :=
  (∑ i ∈ S, ∑ j ∈ S, rayMinor T b (fun q => a i*g j q - a j*g i q)) / 2

def labelWeight (p : ℕ) : ℚ := (p:ℚ)⁻¹

def nativeRectangles (A S T : Finset ℕ) : ℚ :=
  wedgeBoard S T labelWeight labelWeight
    (fun p q => labelWeight p * labelWeight q * (clippedTensor A p q:ℚ))

def jointCount (A : Finset ℕ) (p q : ℕ) : ℚ :=
  (strikeOn (strikeOn A p) q).card

theorem native_rectangle_identity (A S T : Finset ℕ)
    (hS : ∀ i ∈ S, 0 < i) (hT : ∀ q ∈ T, 0 < q)
    (hst : ∀ i ∈ S, ∀ q ∈ T, i ≠ q) :
    nativeRectangles A S T =
      wedgeBoard S T labelWeight labelWeight (jointCount A) := by
  unfold nativeRectangles wedgeBoard
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  unfold rayMinor
  congr 1
  refine sum_congr rfl fun q hq => sum_congr rfl fun t ht => ?_
  congr 1
  have c := clipped_tensor_corner A (hst i hi q hq) (hst j hj q hq)
    (hst i hi t ht) (hst j hj t ht)
  have r := congrArg (fun w => labelWeight i*labelWeight j*labelWeight q*labelWeight t*w) c
  have di : (i:ℚ) ≠ 0 := by exact_mod_cast (hS i hi).ne'
  have dj : (j:ℚ) ≠ 0 := by exact_mod_cast (hS j hj).ne'
  have dq : (q:ℚ) ≠ 0 := by exact_mod_cast (hT q hq).ne'
  have dt : (t:ℚ) ≠ 0 := by exact_mod_cast (hT t ht).ne'
  simp only [labelCorner,labelWeight,jointCount] at r ⊢
  field_simp at r ⊢
  linear_combination r

theorem wedge_swap (S T : Finset ℕ) (a b : ℕ → ℚ) (g : ℕ → ℕ → ℚ) :
    wedgeBoard S T a b g =
      rayNorm T b * (∑ q ∈ T, rayMinor S a (fun i => g i q))
      - rayMinor S a (fun i => ∑ q ∈ T, b q*g i q) := by
  have h (i j : ℕ) :
      ∑ q ∈ T, b q*(a i*g j q - a j*g i q) =
        a i*(∑ q ∈ T, b q*g j q) - a j*(∑ q ∈ T, b q*g i q) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have sw : (∑ i ∈ S, ∑ j ∈ S, rayNorm T (fun q => a i*g j q - a j*g i q)) =
      ∑ q ∈ T, ∑ i ∈ S, ∑ j ∈ S, (a i*g j q - a j*g i q)^2 := by
    rw [sum_comm (s := T) (t := S)]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold wedgeBoard
  simp only [ray_minor_identity T b,h,sum_sub_distrib,← mul_sum,sw]
  simp only [rayMinor,div_eq_mul_inv,← sum_mul]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
