import AnalyticSeventhScale
import AnalyticSparseLoss
import SparseRungs
import HeightInterior
import HeightRungs
import KorialChart
import KorialContacts
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
variable {N P d : ℕ}

theorem height_onset (hs : heightStart N) :
    10^12 ≤ Real.log (heightRoot N) := by
  have he : 2000000000000 ≤ Nat.log 2 N / 19 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr ((by norm_num : 2000000000000*19 ≤
      40000000000000).trans hs)
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  rw [heightRoot,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Real.log_nonneg (by norm_num)))
  push_cast
  linarith only [hl]

theorem height_rate_limit (hn : 1 < N) (hs : heightStart N) (P : ℕ) :
    heightRate (heightInterior N (heightRoot N^7) P) ≤ 999/1000 := by
  obtain ⟨hl,hu⟩ := height_root_rung hn
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [heightRate,Rat.cast_sum]
  push_cast
  have ht := seventh_bank_limit (height_onset hs) hl hu
  unfold recipPrimeSum at ht
  refine le_trans ?_ ht
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ (gapPrimes ..)) fun _ _ _ => by positivity

theorem height_share (hn : 1 < N) (hs : heightStart N) :
    (N:ℝ) ≤ 1000 * Real.log ((heightRoot N^7:ℕ):ℝ) *
        ((bundleRows N (heightRoot N^7)).card:ℝ) :=
  seventh_supply (height_onset hs) (height_root_rung hn).1 (N*N)

theorem height_log_cap (hn : 1 < N) (hs : heightStart N) :
    19 * Real.log ((heightRoot N^7:ℕ):ℝ) ≤ 7*(256 * (2:ℝ)^sparseIndex N) := by
  have hp : 0 < (heightRoot N:ℝ) := Nat.cast_pos.mpr (by unfold heightRoot; positivity)
  have he := Real.log_le_log (by positivity : (0:ℝ)<(heightRoot N:ℝ)^19)
    (show (heightRoot N:ℝ)^19 ≤ N by exact_mod_cast (height_root_rung hn).1)
  rw [Nat.cast_pow,Real.log_pow]
  rw [Real.log_pow] at he
  push_cast at he ⊢
  linarith only [he,sparse_log_close hn (height_fit hn hs).2.2]

theorem height_tail_share (hn : 1 < N) (hs : heightStart N) :
    heightTail N (heightRoot N^7) (heightCut N (heightSpan N)) ≤
      ((bundleRows N (heightRoot N^7)).card:ℚ)/2000 := by
  refine (height_rung_price hn hs).trans ?_
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  let g := (2:ℝ)^sparseIndex N
  let M := ((bundleRows N (heightRoot N^7)).card:ℝ)
  have h0 : 0 < g := by unfold g; positivity
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hh : (heightSpan N:ℝ)*1000000000 ≤ g := by
    unfold heightSpan g
    exact_mod_cast Nat.div_mul_le_self (2^sparseIndex N) 1000000000
  have hi : 19 * (N:ℝ) ≤ 1792000*g*M := by
    have he := mul_le_mul_of_nonneg_right (height_log_cap hn hs) hM
    unfold g M at *
    linarith only [he,height_share hn hs]
  change (heightSpan N:ℝ)*(5*N/g^2) ≤ M/2000
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) (heightSpan N)),
    mul_le_mul_of_nonneg_right hh (mul_nonneg h0.le hM),mul_nonneg (sq_nonneg g) hM]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
