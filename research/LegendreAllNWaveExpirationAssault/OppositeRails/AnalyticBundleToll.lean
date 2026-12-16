import ProjectiveSweep
import ProjectiveToll
import SparseRungs
import AnalyticSparseLoss
import KorialChart
import AnalyticStrikeSupply
import Goldbach.Research.FLogCurves.HeadScales
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

theorem bundle_log_toll (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    (projectiveToll N:ℝ) ≤ (N:ℝ)/(100663296*Real.log N) := by
  have h1 : 46 ≤ sparseIndex N := Nat.le_sub_of_add_le hj
  have h2 := sparse_log_close hn (by linarith)
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have he := (Rat.cast_le (K:=ℝ)).mpr (projective_shared_price (by linarith : 2 ≤ sparseIndex N) rfl
    (sparse_bracket hn (by linarith)).1)
  push_cast at he
  refine he.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  let j := sparseIndex N
  have h3 : (40*(j:ℝ)+25)*256*100663296 ≤ (2:ℝ)^j := by
    exact_mod_cast sparse_rung_cap h1
  calc
    _ ≤ (40*(j:ℝ)+25)*N*(100663296*(256*2^j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    _ = N*((40*(j:ℝ)+25)*256*100663296)*2^j := by ring
    _ ≤ N*(2:ℝ)^j*2^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = N*((2:ℝ)^j)^2 := by ring

theorem bundle_heads (hn : 30 ≤ N) :
    3 ≤ icbrtNat N ∧ icbrtNat N ≤ N.sqrt := by
  refine ⟨(FLogPLogGLogCurves.cube_head_iff ..).mpr (by linarith),Nat.le_sqrt.mpr ?_⟩
  rw [←sq]
  exact (Nat.pow_le_pow_right (show 0 < icbrtNat N from
    (FLogPLogGLogCurves.cube_head_iff 1 N).mpr (by linarith)) (by norm_num : 2 ≤ 3)).trans
      (icbrtNat_spec N).1

theorem bundle_onset (hn : 1<N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    10^12 ≤ Real.log (icbrtNat N) := by
  have h0 : 0 < Nat.log 2 N :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (show N≠0 by linarith)).mpr (by rw [pow_one]; exact hn)
  have hu : 4000000000000*3 ≤ Nat.log 2 N :=
    le_trans (by norm_num : 4000000000000*3 ≤ (2:ℕ)^53)
      ((Nat.le_log_iff_pow_le Nat.one_lt_two h0.ne').mp hj)
  have hd (i : ℕ) (hi : i*3 ≤ Nat.log 2 N) :
      (i:ℝ) * Real.log 2 ≤ Real.log (icbrtNat N) := by
    have he : 2^i ≤ icbrtNat N := by
      rw [FLogPLogGLogCurves.cube_head_iff,←pow_mul]
      exact (Nat.pow_le_pow_right Nat.two_pos hi).trans
        (Nat.pow_log_le_self 2 (by linarith))
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast he)
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  refine le_trans ?_ (hd _ hu)
  push_cast
  linarith only [hl]

/-- A single cube-root supply pays the subunit columns and the complete
dense diagonal together. Both are charged before any signed projection. -/
theorem bundle_pays_toll (hn : 30 ≤ N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    60*projectiveToll N ≤ ((bundleRows N (icbrtNat N)).card:ℚ) := by
  have h : 1<N := by linarith
  let b := icbrtNat N
  have hb : b^3 ≤ N := (icbrtNat_spec N).1
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by linarith [(bundle_heads hn).1] : 0 < b)
  have hl := Real.log_le_log (by positivity : 0<(b:ℝ)^3) (show (b:ℝ)^3≤N by exact_mod_cast hb)
  rw [Real.log_pow] at hl
  push_cast at hl
  have hu : (N:ℝ) ≤ 5000000 * Real.log b * ((bundleRows N b).card:ℝ) :=
    cube_clear_floor (bundle_onset h hj) hb (N*N)
  have hpos := Real.log_pos (show (1:ℝ)<N by exact_mod_cast h)
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  refine (mul_le_mul_of_nonneg_left (bundle_log_toll h hj) (by norm_num : (0:ℝ)≤60)).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  change _ ≤ ((bundleRows N b).card:ℝ) * _
  have ha : 300000000 * Real.log b ≤ 100663296 * Real.log N := by linarith
  linarith only [hu,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (bundleRows N b).card)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
