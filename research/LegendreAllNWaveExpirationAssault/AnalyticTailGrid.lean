import AnalyticTailMeasure
import AnalyticReferenceTail
import ReferenceSubrulers
import ShiftedCrestBudget
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

noncomputable def tailGrid (N J : ℕ) : (ℕ → ℤ) →+ ℝ where
  toFun f := ↑(∑ i ∈ Ico J N, f (i+1)*rimArea N (i+1))
  map_zero' := by simp
  map_add' f g := by simp [add_mul,sum_add_distrib]

theorem tail_dominates (N J : ℕ) (f g : ℕ → ℤ)
    (h : ∀ j, 1 ≤ j → |f j| ≤ g j) : |tailGrid N J f| ≤ tailGrid N J g := by
  simp only [tailGrid,AddMonoidHom.coe_mk,ZeroHom.coe_mk,←Int.cast_abs,Int.cast_le]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ rimArea N (i+1) from Int.natCast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (h _ (Nat.succ_pos _)) (Int.natCast_nonneg _)

theorem tail_at_pulse {N J : ℕ} (hj : J ≤ N) (d : ℕ) :
    tailGrid N J (fun j => b_pulse_z j d) =
      (referenceLine N N d:ℝ) - referenceLine N J d := by
  simp only [tailGrid,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_Ico_eq_sub _ hj,Int.cast_sub,
    referenceLine]

theorem tail_measure_nonneg {N J : ℕ} (hj : J ≤ N) : 0 ≤ tailMeasure N J := by
  rw [tailMeasure,←tail_at_pulse hj]
  exact (abs_nonneg _).trans (tail_dominates _ _ 0 _ fun j hj' => by
    simp [(b_pulse_z_eq_one_iff_dvd hj' le_rfl).mpr (one_dvd j)])

theorem tail_pulse_error {F N e d J : ℕ} (hf : 30 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hd : 1 ≤ d) (hd' : d ≤ F)
    (hj : J ≤ N) (hu : N ≤ F*(J+1)) :
    F*|d*tailGrid N J (fun j => b_pulse_z j d) - tailMeasure N J| ≤ (N:ℝ)^2 := by
  have h : 2 ≤ F := le_trans (by norm_num) hf
  have hf0 : 0 < F := by linarith
  have h5 := Nat.le_self_pow (by norm_num : 5 ≠ 0) F
  have ht := reference_tail hd (hd'.trans h5) (reference_ruler_room h he hs hd hd').2.1
    hj (hu.trans (Nat.mul_le_mul_right _ h5))
  let R := fun j => (referenceLine N j 1:ℝ)-d*referenceLine N j d
  have hh : (F:ℝ)^5*|R N-R J| ≤ 30*d*(N:ℝ)^2 := by
    unfold R
    exact_mod_cast ht
  have hf' : (30:ℝ)*d*F ≤ (F:ℝ)^5 := by
    exact_mod_cast (Nat.mul_le_mul_right F (Nat.mul_le_mul hf hd')).trans
      (by rw [←sq,←pow_succ]; exact Nat.pow_le_pow_right hf0 (by norm_num))
  rw [tail_at_pulse hj,tailMeasure,show d*((referenceLine N N d:ℝ)-referenceLine N J d) -
    ((referenceLine N N 1:ℝ)-referenceLine N J 1) = -(R N-R J) by unfold R;ring,abs_neg]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<30*d by positivity)
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hf' (abs_nonneg _)).trans hh
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
