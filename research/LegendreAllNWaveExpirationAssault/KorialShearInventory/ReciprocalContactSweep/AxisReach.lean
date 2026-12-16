import AxisStage
import SupplyScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
variable {n k : ℕ}

def axisLaunch (k : ℕ) : ℕ := 2*(2^(2*(102+36*k)))+4

theorem generated_late_product (j m : ℕ) : j^m ≤ genPrimorial (j+m) := by
  induction m with
  | zero => exact le_trans (by norm_num) (genPrimorial_two_le _)
  | succ m ih =>
    rw [pow_succ',← Nat.add_assoc,genPrimorial_succ]
    exact Nat.mul_le_mul (le_trans (by linarith : j ≤ j+m+1) (genPrimeAt_strictMono.id_le _)) ih

theorem axis_fits (hn : axisLaunch k ≤ n) : axisRoom n k := by
  let D := 102+36*k
  let j := 2^(2*D)
  have he : 2*j+4 ≤ n := hn
  have hs : 2^((n+4)*D) ≤ genPrimorial n := by
    have hu := generated_late_product j (n-j)
    rw [Nat.add_sub_of_le (by linarith : j ≤ n)] at hu
    refine le_trans ?_ hu
    unfold j
    rw [← pow_mul]
    apply Nat.pow_le_pow_right Nat.two_pos
    have hh : n+4 ≤ 2*(n-j) := by linarith only [he,Nat.sub_add_cancel (by linarith : j ≤ n)]
    linarith only [Nat.mul_le_mul_right D hh]
  unfold axisRoom axisHeight axisDepth
  rw [show 4 = (2:ℕ)^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  refine le_trans ?_ hs
  apply Nat.pow_le_pow_right Nat.two_pos
  unfold D
  exact le_of_eq (by ring)

theorem tip_small_loss (hn : 32768 ≤ n) :
    13*((n:ℚ)+4)/axisHeight n ≤ 1/100000 := by
  have ha := axis_height_bound n
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (show 0 < axisHeight n by linarith)) (by norm_num),one_mul]
  suffices h : 13*(n+4)*100000 ≤ axisHeight n by exact_mod_cast h
  refine le_trans ?_ ((unit_rung_power hn).trans
    (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right n 4)))
  refine le_trans ?_ (Nat.pow_le_pow_right (by positivity : 0 < n+2) (by norm_num : 3 ≤ 216))
  have h : 2600000 ≤ (n+2)^2 :=
    (by norm_num : 2600000 ≤ 32768^2).trans (Nat.pow_le_pow_left (by linarith) 2)
  linarith only [Nat.mul_le_mul_right (n+2) h,Nat.zero_le n]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
