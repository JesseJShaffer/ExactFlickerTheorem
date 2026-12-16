import ChartCharacters
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

/-- Preserve the last signed partial sum before discarding the endpoint. -/
theorem damped_cut_upper (f w : ℕ → ℝ) {C : ℝ} {a b : ℕ} (h : a ≤ b)
    (hf : ∀ n, a ≤ n → n ≤ b → ∑ j ∈ Ioc a n, f j ≤ C)
    (hp : 0 ≤ w (b+1)) (hw : ∀ j, a < j → w (j+1) ≤ w j) :
    ∑ j ∈ Ioc a b, f j*w j ≤ C*w (a+1) := by
  have hstep (n : ℕ) (hn : a ≤ n) (hnb : n ≤ b) :
      ∑ j ∈ Ioc a n, f j*w j ≤ C*w (a+1) + ((∑ j ∈ Ioc a n, f j)-C)*w (n+1) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hkb := (Nat.le_succ k).trans hnb
      rw [sum_Ioc_succ_top hk,sum_Ioc_succ_top hk]
      have hsum := hf (k+1) (hk.trans (Nat.le_succ k)) hnb
      rw [sum_Ioc_succ_top hk] at hsum
      linarith only [ih hkb,mul_nonneg (sub_nonneg.mpr hsum)
        (sub_nonneg.mpr (hw (k+1) (Nat.lt_succ_of_le hk)))]
  exact (hstep b h le_rfl).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf b h le_rfl)) hp))

theorem damped_chart_cut (w : ℕ → ℝ) {t a b : ℕ} {C : ℤ} (h : a ≤ b)
    (hf : ∀ n, |∑ j ∈ Ioc a n, chartSign t j| ≤ C)
    (hp : 0 ≤ w (b+1)) (hw : ∀ j, a < j → w (j+1) ≤ w j) :
    |∑ j ∈ Ioc a b, (chartSign t j:ℝ)*w j| ≤ C*w (a+1) := by
  have hu (n : ℕ) : |∑ j ∈ Ioc a n, (chartSign t j:ℝ)| ≤ C := by exact_mod_cast hf n
  apply abs_le.mpr
  constructor
  · have hlo := damped_cut_upper (fun j => -(chartSign t j:ℝ)) w (C:=C) h
      (fun n _ _ => by rw [sum_neg_distrib]; exact neg_le.mpr (abs_le.mp (hu n)).1) hp hw
    simp only [neg_mul,sum_neg_distrib] at hlo
    linarith only [hlo]
  exact damped_cut_upper (fun j => (chartSign t j:ℝ)) w h
    (fun n _ _ => (abs_le.mp (hu n)).2) hp hw

theorem damped_log_step {j : ℕ} (hj : 4 < j) :
    Real.log ((j+1:ℕ):ℝ)/((j+1:ℕ):ℝ) ≤ Real.log (j:ℝ)/j := by
  have h : (2:ℝ)^2 ≤ j := by exact_mod_cast (show 2^2 ≤ j by linarith)
  have hi : (0:ℝ)<j := by linarith
  have h1 := Real.log_le_log (by norm_num : (0:ℝ)<2^2) h
  rw [Real.log_pow] at h1
  norm_num at h1
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<(j+1)/j by positivity)
  rw [Real.log_div (by positivity) hi.ne'] at h2
  push_cast
  rw [div_le_div_iff₀ (by positivity) hi]
  linarith only [h1,log_two_atanh_threeTerm_sandwich.1,
    mul_le_mul_of_nonneg_right h2 hi.le,
    div_mul_cancel₀ ((j:ℝ)+1) hi.ne']

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
