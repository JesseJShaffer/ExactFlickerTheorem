import AxisStrands
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {D E : Finset ℕ} {L U P T d e R B p x m : ℕ}
open DirectRHMabsFiberSawtooth

def armTransfer (D : Finset ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ m ∈ cap2LcmImage D, lambda2Weight D m * f m

theorem arm_nonneg (D : Finset ℕ) (x : ℕ) : 0 ≤ axisArm D x := by
  rw [arm_square]
  exact sq_nonneg _

theorem arm_transpose (D S : Finset ℕ) (f : ℕ → ℚ) :
    armTransfer D (fun d => ∑ p ∈ S with d ∣ p, f p) =
      ∑ p ∈ S, axisArm D p * f p := by
  simp only [armTransfer,axisArm,mul_sum,sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
  by_cases h : m ∣ p <;> simp [divPulseQ,h]

theorem arm_clip (hd : QuadSupport D idQ) (hr : D ⊆ Icc 1 R) (hp : P ≤ T) :
    ∑ p ∈ Ioc P T, axisArm D p ≤ ((T-P:ℕ):ℚ)/totalG D idQ + (R:ℚ)^2 := by
  unfold axisArm
  rw [sum_comm,div_eq_mul_one_div _ (totalG D idQ),← lambda2_main_conservation hd]
  refine le_trans ?_ (add_le_add le_rfl (arm_width hd hr))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have h0 := (arm_support hd hr hm).1
  rw [← mul_sum,flicker_sawtooth_window_telescope h0 hp,mul_add,
    mul_div_assoc',mul_comm (lambda2Weight D m) ((T-P:ℕ):ℚ),mul_div_assoc]
  refine add_le_add le_rfl ?_
  exact (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
      (flicker_sawtooth_error_lt_one h0 P T).le)

theorem arm_variation (hd : QuadSupport D idQ) (hr : D ⊆ Icc 1 R)
    (f g : ℕ → ℚ) {M : ℚ} (hM : 0 ≤ M)
    (h : ∀ m ∈ cap2LcmImage D, |f m - g m| ≤ M) :
    |armTransfer D f - armTransfer D g| ≤ R^2*M := by
  rw [armTransfer,armTransfer,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (arm_width hd hr) hM))
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h m hm) (abs_nonneg _)

theorem arm_average (hd : QuadSupport D idQ) (q : ℚ) :
    armTransfer D (fun d => q/d) = q / totalG D idQ := by
  rw [armTransfer,div_eq_mul_one_div q (totalG D idQ),← lambda2_main_conservation hd,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
