import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FTDM_Orthogonal_WaveModulator.CosetTensorBridge
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

/-- Two depth-zero strands, on the physical rows after the head screen. -/
def clippedTensor (A : Finset ℕ) (p q : ℕ) : ℤ :=
  ∑ x ∈ A, multiStrandBurauTensor {p,q} (fun _ => 0) x

theorem clipped_tensor_count (A : Finset ℕ) {p q : ℕ} (hpq : p ≠ q) :
    clippedTensor A p q =
      (p:ℤ)*q*(strikeOn (strikeOn A p) q).card -
      p*(strikeOn A p).card - q*(strikeOn A q).card + A.card := by
  have one (x : ℕ) : multiStrandBurauTensor {p,q} (fun _ => 0) x =
      (p:ℤ)*q*(if p ∣ x ∧ q ∣ x then (1:ℤ) else 0) -
      p*(if p ∣ x then (1:ℤ) else 0) - q*(if q ∣ x then (1:ℤ) else 0) + 1 := by
    rw [multiStrandBurauTensor,prod_pair hpq]
    by_cases a : p ∣ x <;> by_cases b : q ∣ x <;>
      simp [depthBand,depthPulse,Int.natCast_dvd_natCast,a,b] <;> ring
  simp only [clippedTensor,one,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_boole,
    strikeOn,filter_filter,sum_const,nsmul_eq_mul,mul_one]

/-- The local two-by-two alternating difference in the two label directions. -/
def labelCorner (f : ℕ → ℕ → ℚ) (i j q t : ℕ) : ℚ :=
  f i q - f j q - f i t + f j t

theorem clipped_tensor_corner (A : Finset ℕ) {i j q t : ℕ}
    (hi : i ≠ q) (hj : j ≠ q) (hs : i ≠ t) (ht : j ≠ t) :
    labelCorner (fun p r => (clippedTensor A p r:ℚ)) i j q t =
      labelCorner (fun p r => (p:ℚ)*r*(strikeOn (strikeOn A p) r).card) i j q t := by
  simp only [labelCorner,clipped_tensor_count A hi,clipped_tensor_count A hj,
    clipped_tensor_count A hs,clipped_tensor_count A ht]
  push_cast
  ring

def rayNorm (S : Finset ℕ) (a : ℕ → ℚ) := ∑ i ∈ S, (a i)^2

def rayMinor (S : Finset ℕ) (a v : ℕ → ℚ) :=
  (∑ i ∈ S, ∑ j ∈ S, (a i*v j-a j*v i)^2) / 2

theorem ray_minor_identity (S : Finset ℕ) (a v : ℕ → ℚ) :
    rayMinor S a v = rayNorm S a * rayNorm S v - (∑ i ∈ S, a i*v i)^2 := by
  unfold rayMinor rayNorm
  rw [div_eq_iff (by norm_num : (2:ℚ) ≠ 0)]
  have h (i j : ℕ) : (a i*v j-a j*v i)^2 =
      a i^2*v j^2 + v i^2*a j^2 - 2*(a i*v i)*(a j*v j) := by ring
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

theorem ray_minor_nonneg (S : Finset ℕ) (a v : ℕ → ℚ) :
    0 ≤ rayMinor S a v := by
  unfold rayMinor
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
