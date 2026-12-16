import TensorWindow
import TensorScale
import TensorFloor
import AnalyticPairStarts
import LagScale
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

theorem tensor_log_compare (hl : 99 ≤ Nat.log 2 N) :
    let k := tensorDepth N
    lagScale N ^ 2 ≤ 19*(2*k+2)*(k+2) := by
  let k := tensorDepth N
  have hk : 16 ≤ k := (tensor_scales hl).1
  have hm : lagScale N ≤ 6*k+10 := by
    have hr := Nat.mod_lt (Nat.log 2 N - 3) (by norm_num : 0 < 6)
    have h := Nat.mod_add_div (Nat.log 2 N - 3) 6
    have he := Nat.sub_add_cancel (show 3 ≤ Nat.log 2 N by linarith)
    unfold lagScale k tensorDepth
    linarith only [h,hr,he]
  apply (Nat.pow_le_pow_left hm 2).trans
  change (6*k+10)^2 ≤ 19*(2*k+2)*(k+2)
  linarith only [Nat.mul_le_mul_right k hk,hk]

/-- Fractional error on the physical carrier. The supply input concerns
    surviving head rows, independently of how many of them are prime. -/
theorem tensor_share (hl : 2^53 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    let A := headRows N b
    let P : ℚ := (A.filter Nat.Prime).card
    0 ≤ P - tensorFloor N b ∧
      (P - tensorFloor N b)*lagScale N ≤ 28500000000*A.card ∧
      300000*(P - tensorFloor N b) ≤ A.card := by
  let b := icbrtNat N
  let A := headRows N b
  let L : ℚ := lagScale N
  let k : ℚ := tensorDepth N
  let loss : ℚ := ((A.filter Nat.Prime).card:ℚ) - tensorFloor N b
  have h := (show 99 ≤ (2:ℕ)^53 by norm_num).trans hl
  obtain ⟨hp,he⟩ := tensor_window h
  have hp' : 0 ≤ loss := sub_nonneg.mpr hp
  have ha : (N:ℚ) ≤ 5000000 * L * A.card := by unfold L A b; exact_mod_cast cube_pair_floor hl
  have hw : L^2 ≤ 19*(2*k+2)*(k+2) := by
    have he' := tensor_log_compare h
    dsimp only at he'
    unfold L k
    exact_mod_cast he'
  have hg : (2:ℚ)^53 ≤ L := by
    unfold L lagScale
    exact_mod_cast hl.trans (Nat.le_add_right (Nat.log 2 N) 2)
  have hr : loss*L ≤ 28500000000*A.card := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num) hg)
    change loss*(2*k+2)*(k+2) ≤ 300*(N:ℚ) at he
    linarith only [mul_le_mul_of_nonneg_left hw hp',he,ha]
  change _ ∧ _ ∧ 300000*loss ≤ (A.card:ℚ)
  refine ⟨hp',hr,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hg hp',hr,hp']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
