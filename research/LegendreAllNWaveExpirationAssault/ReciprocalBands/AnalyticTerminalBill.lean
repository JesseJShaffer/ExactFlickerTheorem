import AnalyticClipTransfer
import AnalyticBandReserve
import ReciprocalColumnLimit
import ReciprocalTensorClip
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {b y p N D : ℕ}

theorem log_rung_below (D : ℕ) :
    Real.log ((D:ℝ)+1) ≤ (harmonicQ D:ℝ) := by
  unfold harmonicQ
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos d)]
    push_cast at ih ⊢
    have h := Real.log_le_sub_one_of_pos (by positivity :
      0 < (((d:ℝ)+1)+1)/(d+1))
    rw [Real.log_div (by positivity) (by positivity),add_div,div_self (by positivity)] at h
    linarith

theorem terminal_column_bound (N D : ℕ) (hp : 0 < p) :
    (clipBill (N*N/p) ((N*N+2*N)/p) D:ℝ) * (harmonicQ D:ℝ)^2 ≤
      2*N*(1/(p:ℝ))*(harmonicQ D:ℝ) + ((harmonicQ D:ℝ)+4*(D:ℝ)^2) := by
  by_cases hd : D = 0
  · subst D
    simp [harmonicQ]
  have hd' : 0 < (harmonicQ D:ℝ) := by exact_mod_cast band_harmonic_pos (Nat.pos_of_ne_zero hd)
  have hq := (abs_le.mp (two_end_shear_error (N*N) (N*N+2*N) hp)).2
  have ht : (((N*N+2*N)/p:ℕ):ℝ) - ((N*N/p:ℕ):ℝ) -
      (((N*N+2*N:ℕ):ℝ)-((N*N:ℕ):ℝ))/p ≤ 1 - 1/(p:ℝ) := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at ht
  unfold clipBill
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]
  have hh : (((N*N+2*N)/p:ℕ):ℝ) - ((N*N/p:ℕ):ℝ) ≤ 2*(N:ℝ)*(1/p)+1 := by
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht, inv_nonneg.mpr (Nat.cast_nonneg p : 0 ≤ (p:ℝ))]
  linarith only [mul_le_mul_of_nonneg_right hh hd'.le]

/-- Prices the complete terminal prime range in a single estimate. Subsequent
    gains from multiple placements and signed late rows are still available. -/
theorem terminal_bill_bound (hb : 2 ≤ b) (hy : b ≤ y) (N D : ℕ) :
    terminalBill N b y (fun _ => D) * (harmonicQ D:ℝ)^2 ≤
    2*(N:ℝ)*(Real.log (Real.log y / Real.log b)+3/Real.log b)*(harmonicQ D:ℝ) +
      (2*(y:ℝ)/Real.log b)*((harmonicQ D:ℝ)+4*(D:ℝ)^2) := by
  have hl := Real.log_pos (show (1:ℝ) < b by exact_mod_cast (show 1 < b by linarith))
  have hh : 0 ≤ (harmonicQ D:ℝ) := by unfold harmonicQ; positivity
  unfold terminalBill
  rw [sum_mul]
  refine (sum_le_sum (fun p hp => terminal_column_bound N D (mem_filter.mp hp).2.pos)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (reciprocal_prime_sum_elementary_bounds hb hy).2 (by positivity)) hh)
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mpr (priceBand_card hb y)) (by positivity))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
