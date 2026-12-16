import LagPower
import BalancedWidth
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N : ℕ}

theorem strip_depth (hl : 2^53 ≤ Nat.log 2 N) :
    1 ≤ lagDepth N 320000000 ∧ 14 ≤ Nat.log 2 N / 8 ∧
    2 * lagQuota N 320000000 * (2^(Nat.log 2 N / 8))^2 ≤ icbrtNat N := by
  let j := lagDepth N 320000000
  let k := Nat.log 2 N / 8
  have hj : 64000000000000*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hk : 8*k ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hn : N ≠ 0 := by rintro rfl; norm_num at hl
  refine ⟨(Nat.le_div_iff_mul_le (by norm_num : 0 < 200000*320000000)).mpr
    (le_trans (by norm_num) hl), (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).mpr
    (le_trans (by norm_num) hl), ?_⟩
  change 2*2^j*(2^k)^2 ≤ icbrtNat N
  apply le_icbrtNat_of_cube_le
  rw [←pow_succ',←pow_mul,←pow_add,←pow_mul]
  exact (Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (show (j+1+k*2)*3 ≤ Nat.log 2 N by linarith only [hl,hj,hk])).trans
    (Nat.pow_log_le_self 2 hn)

theorem strip_scales (hl : 2^53 ≤ Nat.log 2 N) :
    let k := Nat.log 2 N / 8
    let b := icbrtNat N
    let z := gridRoot N
    let M := lagQuota N 320000000
    2 ≤ M ∧ 14 ≤ k ∧ 2^k ≤ b ∧ (2^k)^2 ≤ b ∧
    b ≤ z ∧ 2*M*b ≤ z ∧ 2*M*z*(2^k)^2 ≤ N := by
  let k := Nat.log 2 N / 8
  let b := icbrtNat N
  let z := gridRoot N
  let M := lagQuota N 320000000
  obtain ⟨hj,hk,ht⟩ := strip_depth hl
  have hm : 2 ≤ M := (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by norm_num) hj)
  have hb : (2^k)^2 ≤ b := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*M)).trans ht
  have hz : b^2 ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [←pow_mul,show 2*3=3*2 by rfl,pow_mul]
    exact (Nat.pow_le_pow_left (icbrtNat_spec N).1 2).trans (by rw [sq]; exact Nat.le_add_right ..)
  have hw : 2*M ≤ b := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2^k)^2)).trans ht
  rw [sq] at hb hz
  refine ⟨hm,hk,(Nat.le_mul_self _).trans hb,by rw [sq]; exact hb,
    (Nat.le_mul_self _).trans hz,(Nat.mul_le_mul_right _ hw).trans hz,?_⟩
  change 2*M*z*(2^k)^2 ≤ N
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ ht).trans (two_cube_widths N)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
