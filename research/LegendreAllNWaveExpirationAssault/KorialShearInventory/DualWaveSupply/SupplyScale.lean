import WavePowerGain
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
open LegendreHeadCapAndAdaptiveGeode
variable {n c : ℕ}

theorem unit_tail_power (k : ℕ) : tailCost k ≤ 2^(k^2) := by
  induction k with
  | zero => simp [tailCost]
  | succ k ih =>
    rw [tailCost]
    exact (Nat.mul_le_mul_left _ ih).trans ((pow_add 2 (k+1) (k^2)).symm.trans_le
      (Nat.pow_le_pow_right Nat.two_pos (by nlinarith)))

theorem unit_crest_growth (k : ℕ) : 2^(12*k) ≤ genPrimorial (4096+k) := by
  induction k with
  | zero => exact le_trans (by norm_num) (genPrimorial_two_le _)
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,mul_comm,← Nat.add_assoc,genPrimorial_succ]
    exact Nat.mul_le_mul (le_trans (show 2^12 ≤ 4096+k+1 by linarith) (genPrimeAt_strictMono.id_le _)) ih

theorem unit_pow_left {i j k : ℕ} (h : i*j ≤ k) : (2^i)^j ≤ 2^k :=
  (pow_mul (2:ℕ) i j).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos h)

theorem unit_product_power {i j k : ℕ} (h : i+j = k) : 2^i*2^j = (2:ℕ)^k :=
  h ▸ (pow_add (2:ℕ) i j).symm

theorem unit_rung_power (hn : 32768 ≤ n) : (n+2)^216 ≤ 2^n := by
  induction hn with
  | refl =>
    calc
      _ ≤ (2^16)^216 := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ _ := unit_pow_left (by norm_num)
  | @step n hn ih =>
    change 32768 ≤ n at hn
    have hh : 512*(n+1+2) ≤ 513*(n+2) := by linarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 512^216 by positivity)
    rw [← mul_pow]
    refine (Nat.pow_le_pow_left hh _).trans ?_
    rw [mul_pow,pow_succ' 2 n,← mul_assoc]
    exact Nat.mul_le_mul (by norm_num) ih

theorem unit_crest_margin (hn : 32768 ≤ n) :
    2^(72*(n+1)+4160)*(n+2)^216 ≤ genPrimorial n ^ 7 := by
  have he : 4096+(n-4096) = n := Nat.add_sub_of_le (by linarith)
  have hp := unit_crest_growth (n-4096)
  rw [he] at hp
  refine (Nat.mul_le_mul_left _ (unit_rung_power hn)).trans ?_
  rw [← pow_add]
  refine le_trans ?_ (Nat.pow_le_pow_left hp 7)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by linarith only [hn,he])

theorem unit_scale_bound (hn : 32768 ≤ n) (hc : c ≤ scanY n 2) :
    2^(n+1)*c^2*(n+2)^3 ≤ genPrimorial n := by
  let W := genPrimorial n
  have h : c^144 ≤ 2^4160*W^65 := by
    refine (Nat.pow_le_pow_left hc 144).trans ((wave_head_power n 16).trans ?_)
    have hb : 9^16 * tailCost (4*16) ≤ 2^64 * 2^((4*16)^2) :=
      Nat.mul_le_mul (by norm_num) (unit_tail_power _)
    exact Nat.mul_le_mul_right _ (hb.trans_eq (unit_product_power (i := 64) (j := (4*16)^2) (k := 4160) rfl))
  have hh : (2^(n+1)*c^2*(n+2)^3)^72 ≤ W^72 := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    rw [show (n+1)*72 = 72*(n+1) by ring]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans ?_
    calc
      _ = 2^(72*(n+1)+4160)*(n+2)^216 * W^65 := by
        rw [pow_add 2 (72*(n+1)) 4160,← mul_assoc, mul_right_comm (2^(72*(n+1))*2^4160) (W^65)]
      _ ≤ W^7 * W^65 := Nat.mul_le_mul_right _ (unit_crest_margin hn)
      _ = _ := (pow_add W 7 65).symm
  exact le_of_pow_le_pow_left₀ (by norm_num : 72 ≠ 0) (Nat.zero_le _) hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
