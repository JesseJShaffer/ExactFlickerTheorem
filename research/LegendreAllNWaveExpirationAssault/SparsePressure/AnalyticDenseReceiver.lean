import AnalyticSparseLoss
import AnalyticJointFloor
import AnalyticPressure
import ArcLinear
import SparseContacts
import SparsePrice
import SignedPressure
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
variable {N : ℕ}

theorem reference_linear_large (hn : 2^2048 ≤ N) :
    (N:ℝ)/(1572864*Real.log N) ≤ (referenceCells N:ℝ) := by
  have ha (i : ℕ) (hi : 94 ≤ i) (h : 2^i ≤ N) : 2^94 ≤ N :=
    (Nat.pow_le_pow_right Nat.two_pos hi).trans h
  have hl := ha 2048 (by norm_num) hn
  have hs : 3 ≤ N.sqrt := Nat.le_sqrt.mpr ((by norm_num : 3*3 ≤ (2:ℕ)^94).trans hl)
  have hN : 2 ≤ N := (by norm_num : 2≤3).trans (hs.trans (Nat.sqrt_le_self N))
  have h1 := Real.log_pos (show (1:ℝ) < N.sqrt by exact_mod_cast (show 1<N.sqrt by linarith))
  have h2 := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hr := Real.log_le_log (by positivity : (0:ℝ)<(N.sqrt:ℝ)^2)
    (show (N.sqrt:ℝ)^2 ≤ N by exact_mod_cast Nat.sqrt_le' N)
  rw [Real.log_pow,Nat.cast_ofNat] at hr
  have h3 : (N:ℝ) ≤ 32768*conicFirst N 3 := by exact_mod_cast initial_cell_linear hl
  refine le_trans ?_ (retained_cell_floor hs)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h3 h1.le,
    mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (conicFirst N 3))]

theorem sparse_reference_cost (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    sparseContacts N ≤ referenceCells N / 64 := by
  have hm := reference_linear_large (sparse_analytic_onset hn hj)
  have hu := sparse_log_cost hn hj
  have he : (N:ℝ)/(1572864*Real.log N) = 64*(N/(100663296*Real.log N)) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he] at hm
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_div,Rat.cast_ofNat]
  linarith only [hu,hm]

/-- The finite range keeps every sign. Only the asymptotic range spends
the full subunit contact bound and drops the corresponding expected cost. -/
theorem dense_pressure_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      if 53 ≤ Nat.log 2 (Nat.log 2 N) then densePressure N < 15/64*referenceCells N
      else signedPressure N < (1-pressureCut N)*referenceCells N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply pressure_reduction
  intro N hn
  specialize h N hn
  split at h
  · rename_i hj
    have h1 : 1<N := by linarith
    rw [pressureCut,ite_eq_left (sparse_analytic_onset h1 hj)]
    linarith only [h,sparse_one_sided N,sparse_reference_cost h1 hj]
  exact h

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
