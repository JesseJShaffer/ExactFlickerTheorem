import ProjectiveSweep
import ProjectiveToll
import SparseRungs
import AnalyticSparseLoss
import AnalyticDenseReceiver
import SignedPressure

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
variable {N : ℕ}

/-- One allowance pays both the entire subunit tail and the dense
same-address contact scale. No prime-count input is needed. -/
theorem projective_reference_cost (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    64 * projectiveToll N ≤ referenceCells N := by
  have h1 : 46 ≤ sparseIndex N := Nat.le_sub_of_add_le hj
  have h2 := sparse_log_close hn (by linarith)
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  let j := sparseIndex N
  have he := (Rat.cast_le (K:=ℝ)).mpr (projective_shared_price (by linarith : 2 ≤ j) rfl
    (sparse_bracket hn (by linarith)).1)
  push_cast at he
  have h3 : (40*(j:ℝ)+25)*256*100663296 ≤ (2:ℝ)^j := by
    exact_mod_cast sparse_rung_cap h1
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_mul,Rat.cast_ofNat]
  refine le_trans ?_ (reference_linear_large (sparse_analytic_onset hn hj))
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤64)).trans ?_
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 64*((40*(j:ℝ)+25)*N)*(1572864*(256*2^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    _ = N*((40*(j:ℝ)+25)*256*100663296)*2^j := by ring
    _ ≤ N*(2:ℝ)^j*2^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = _ := by ring

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
