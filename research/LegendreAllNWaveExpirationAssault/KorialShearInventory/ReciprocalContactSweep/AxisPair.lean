import AxisCells
import AxisStrands
import AxisTransfer
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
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

def axisPair (D E : Finset ℕ) (L U P T : ℕ) : ℚ :=
  ∑ p ∈ Ioc P T, axisArm D p * ∑ u ∈ Ioc (L/p) (U/p), axisArm E u

def axisExpected (D E : Finset ℕ) (L U P T : ℕ) : ℚ :=
  ∑ p ∈ Ioc P T, axisArm D p * ((((U-L:ℕ):ℚ)/p) / totalG E idQ)

theorem axis_cofactor (L U e : ℕ) (hp : 0 < p) :
    ∑ x ∈ Ioc L U, divPulseQ (p*e) x =
      ∑ u ∈ Ioc (L/p) (U/p) with e ∣ u, (1:ℚ) := by
  rw [← sum_filter_add_sum_filter_not (Ioc L U) (p ∣ ·),shear_sum L U hp]
  rw [sum_eq_zero (s := (Ioc L U).filter fun u => ¬p ∣ u),add_zero,sum_filter]
  · refine sum_congr rfl fun u _ => ?_
    simp only [divPulseQ,mul_dvd_mul_iff_left hp.ne']
  · intro x hx
    exact ite_eq_right fun h => (mem_filter.mp hx).2 ((dvd_mul_right p e).trans h)

theorem axis_pair_expand (D E : Finset ℕ) (L U P T : ℕ) :
    axisPair D E L U P T =
      armTransfer D fun d => armTransfer E (axisCells L U P T d) := by
  have h (d : ℕ) : armTransfer E (axisCells L U P T d) =
      ∑ p ∈ Ioc P T with d ∣ p, ∑ u ∈ Ioc (L/p) (U/p), axisArm E u := by
    simp only [armTransfer,axisCells,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hp' : 0 < p := Nat.zero_le P |>.trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
    simp_rw [← mul_sum,axis_cofactor L U _ hp']
    simpa only [armTransfer,mul_one] using
      arm_transpose E (Ioc (L/p) (U/p)) (fun _ => 1)
  simp_rw [h]
  exact (arm_transpose D _ _).symm

theorem axis_mean_expand (D : Finset ℕ) (he : QuadSupport E idQ) (L U P T : ℕ) :
    axisExpected D E L U P T =
      armTransfer D fun d => armTransfer E (axisDC L U P T d) := by
  have h (d : ℕ) : armTransfer E (axisDC L U P T d) =
      ∑ p ∈ Ioc P T with d ∣ p, (((U-L:ℕ):ℚ)/p)/totalG E idQ := by
    simp only [armTransfer,axisDC,mul_sum,Nat.cast_mul,← div_div]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => arm_average he (((U-L:ℕ):ℚ)/p)
  simp_rw [h]
  exact (arm_transpose D _ _).symm

theorem axis_pair_uniform {Y : ℕ} (hd : QuadSupport D idQ) (hr : D ⊆ Icc 1 R)
    (he : QuadSupport E idQ) (hs : E ⊆ Icc 1 Y)
    (hB : 2 ≤ B) (hP : P ≤ T) (hT : T ≤ 2*P) (hl : L ≤ U) (hx : T^2 ≤ L)
    (hspace : 8*B^7*R^4*Y^2*U ≤ P^3) :
    |axisPair D E L U P T - axisExpected D E L U P T| ≤ R^2*Y^2*(74*(P:ℚ)/B) := by
  rw [axis_pair_expand,axis_mean_expand D he,mul_assoc]
  refine arm_variation hd hr _ _ (by positivity) fun d hm =>
    arm_variation he hs _ _ (by positivity) fun e hk => ?_
  obtain ⟨hd0,hd1,_⟩ := arm_support hd hr hm
  obtain ⟨he0,he1,_⟩ := arm_support he hs hk
  rw [le_div_iff₀ (by positivity : (0:ℚ) < B),mul_comm]
  apply axis_uniform hd0 he0 hB hP hT hl hx
  refine le_trans ?_ hspace
  have ha := Nat.mul_le_mul he1 (Nat.pow_le_pow_left hd1 2)
  linarith only [Nat.mul_le_mul_left (8*B^7*U) ha]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
