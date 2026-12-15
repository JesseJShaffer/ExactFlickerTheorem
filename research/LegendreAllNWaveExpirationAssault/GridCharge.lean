import MarkBill
import MarkHarmonic
import ExactCarryArea
import AddressTent
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Constant charge per integer in the same cofactor columns. -/
def flatGrid (N a H m : ℕ) : ℤ :=
  29*∑ i ∈ range N, levelMark i * phaseArea a H m (i+1)

theorem mark_cost (a H m i : ℕ) :
    (levelMark i : ℚ)*phaseArea a H m (i+1) ≤
      (levelMark i : ℚ)/(i+1:ℚ)*((m:ℚ)*H)+|(levelMark i:ℚ)| *((i:ℚ)+1)/4 := by
  have hj : (0:ℚ) < i+1 := by positivity
  have h : 4*|((i:ℚ)+1)*phaseArea a H m (i+1)-(m:ℚ)*H| ≤ ((i:ℚ)+1)*(i+1) := by
    exact_mod_cast phase_area_residual (Nat.succ_pos i) H a m
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (levelMark i:ℚ))
  have h'' := le_abs_self ((levelMark i:ℚ) *
    (((i:ℚ)+1)*phaseArea a H m (i+1)-(m:ℚ)*H))
  rw [abs_mul] at h''
  field_simp
  linarith only [h',h'']

theorem grid_components {N : ℕ} (hn : 2^25 ≤ N) (a H m : ℕ) :
    (flatGrid N a H m:ℚ) ≤ 29*(-((m:ℚ)*H)/16 + 27*N*N/400) := by
  have hh := sum_le_sum (s := range N) (fun i _ => mark_cost a H m i)
  rw [sum_add_distrib, ←sum_mul] at hh
  have hl : (∑ i ∈ range N, |(levelMark i:ℚ)| *((i:ℚ)+1)/4) =
      (∑ i ∈ range N, |(levelMark i:ℚ)| *((i:ℚ)+1))/4 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [hl] at hh
  have hb : 100*∑ i ∈ range N, |(levelMark i:ℚ)| *((i:ℚ)+1) ≤ 27*(N:ℚ)*N := by
    exact_mod_cast mark_bill hn
  have hu := mul_le_mul_of_nonneg_right (mark_harmonic (show 29 ≤ N by linarith))
    (show 0 ≤ (m:ℚ)*H by positivity)
  rw [flatGrid]
  push_cast
  linarith only [hh,hb,hu]

theorem grid_cap {N : ℕ} (hn : 2^25 ≤ N) (a : ℕ) :
    flatGrid N a (2*N-N/3) (N/3) ≤ 3*(N:ℤ)*↑(N/3) := by
  let m := N/3
  let H := 2*N-m
  have hN : (2:ℚ)^25 ≤ N := by exact_mod_cast hn
  have hm : (N:ℚ) ≤ 3*m+2 := by
    exact_mod_cast (show N ≤ 3*m+2 by
      dsimp [m];linarith [Nat.div_add_mod N 3, Nat.mod_lt N (by norm_num : 0 < 3)])
  have hh : 5*(N:ℚ) ≤ 3*H := by
    exact_mod_cast (show 5*N ≤ 3*H by
      dsimp [H,m];linarith [Nat.mul_div_le N 3,Nat.sub_add_cancel
        (show N/3 ≤ 2*N by linarith [Nat.mul_div_le N 3])])
  have hr : (flatGrid N a H m : ℚ) ≤ 3*(N:ℚ)*m := by
    apply (grid_components hn a H m).trans
    nlinarith only [hN, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N)]
  exact_mod_cast hr


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
