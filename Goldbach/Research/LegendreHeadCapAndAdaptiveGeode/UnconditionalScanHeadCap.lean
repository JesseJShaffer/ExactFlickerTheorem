module

public import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
public import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode

@[expose] public section

open FirstWave LegendreCubeLPFGeode Park01Legendre942
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeProgressionPnPlusOneRules

/-- The generated successor cannot skip the integer Bertrand witness. -/
theorem genPrimeAt_lt_two_mul (k : ℕ) :
    genPrimeAt (k + 1) < 2 * genPrimeAt k := by
  obtain ⟨p,hp,lo,hi⟩ :=
    (kummer_centralBinomial_bertrand_witness (q := 2) (genPrimeAt_prime k).pos).2
  have h : genPrimeAt (k+1) ≤ p := le_of_not_gt fun lt =>
    (genPrimeAt_and_genPrimorial_spec k).2.2.2.2.2 p lo lt hp
  refine h.trans_lt (lt_of_le_of_ne hi ?_)
  intro e
  have hd : 2 ∣ p := by rw [e]; exact dvd_mul_right _ _
  have he := (hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by norm_num)
  linarith only [he,lo,(genPrimeAt_prime k).two_le]

/-- The k successive factors in the denominator pay for distances 1 through k. -/
def tailCost : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^(k+1) * tailCost k

theorem tail_step (b i k : ℕ)
    (ih : genPrimeAt (i+1)^k * genPrimorial b ≤ tailCost k * genPrimorial i) :
    genPrimeAt (i+2)^(k+1) * genPrimorial b <
      tailCost (k+1) * genPrimorial (i+1) := by
  have hb : 0 < genPrimorial b := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le b)
  calc
    _ < (2 * genPrimeAt (i+1))^(k+1) * genPrimorial b :=
      Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_left (genPrimeAt_lt_two_mul (i+1)) (Nat.succ_ne_zero _)) hb
    _ = 2^(k+1) * genPrimeAt (i+1) * (genPrimeAt (i+1)^k * genPrimorial b) := by
      rw [mul_pow, pow_succ (genPrimeAt (i+1))]; ring
    _ ≤ 2^(k+1) * genPrimeAt (i+1) * (tailCost k * genPrimorial i) :=
      Nat.mul_le_mul_left _ ih
    _ = _ := by rw [tailCost,genPrimorial_succ i]; ring

theorem generated_tail (b k : ℕ) :
    genPrimeAt (b+(k+1)+1)^(k+1) * genPrimorial b <
      tailCost (k+1) * genPrimorial (b+(k+1)) := by
  induction k with
  | zero => exact tail_step b b 0 (by simp [tailCost])
  | succ k ih => exact tail_step b (b+(k+1)) (k+1) ih.le

theorem earlier_mark_dvd {b n : ℕ} (h : b ≤ n) : genPrimorial b ∣ genPrimorial n := by
  induction h with
  | refl => exact dvd_refl _
  | step h ih => rw [genPrimorial_succ]; exact ih.trans (Nat.dvd_mul_left _ _)

theorem tail_eight_cross (n : ℕ) (hn : 16 ≤ n) :
    genPrimeAt (n+1)^8 * genPrimorial (n-8) < 2^36 * genPrimorial n := by
  have h := generated_tail (n-8) 7
  change genPrimeAt (n-8+8+1)^8 * genPrimorial (n-8) < 2^36 * genPrimorial (n-8+8) at h
  rwa [Nat.sub_add_cancel (show 8 ≤ n by linarith)] at h

theorem genPrimeAt_eighth_le_primorial_tail (n : ℕ) (hn : 16 ≤ n) :
    genPrimeAt (n+1)^8 < 2^36 * (genPrimorial n / genPrimorial (n-8)) := by
  apply Nat.lt_of_mul_lt_mul_right (a := genPrimorial (n-8))
  rw [mul_assoc (2^36), Nat.div_mul_cancel (earlier_mark_dvd (Nat.sub_le n 8))]
  exact tail_eight_cross n hn

theorem primorial_eighth_bound (n : ℕ) (hn : 16 ≤ n) :
    81 * genPrimeAt (n+1)^8 < 512^2 * genPrimorial n := by
  have hb : 8 ≤ n-8 := Nat.le_sub_of_add_le hn
  have hw : 0 < genPrimorial (n-8) := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le _)
  have hbase : genPrimorial 8 = 223092870 := rfl
  have scale : 81 * 2^36 ≤ 512^2 * genPrimorial (n-8) :=
    le_trans (by rw [hbase]; norm_num : 81 * 2^36 ≤ 512^2 * genPrimorial 8)
      (Nat.mul_le_mul_left _ (Nat.le_of_dvd hw (earlier_mark_dvd hb)))
  apply Nat.lt_of_mul_lt_mul_right (a := genPrimorial (n-8))
  calc
    _ = 81 * (genPrimeAt (n+1)^8 * genPrimorial (n-8)) := mul_assoc _ _ _
    _ < 81 * (2^36 * genPrimorial n) :=
      Nat.mul_lt_mul_of_pos_left (tail_eight_cross n hn) (by norm_num)
    _ = 81 * 2^36 * genPrimorial n := (mul_assoc _ _ _).symm
    _ ≤ 512^2 * genPrimorial (n-8) * genPrimorial n := Nat.mul_le_mul_right _ scale
    _ = _ := by ring

theorem base_scan_certificate (n r : ℕ) (hr : r*r ≤ genPrimorial n)
    (ht : scanTop n 2 ^ 2 < (3*r+1)^9) :
    scanTop n 2 ^ 2 < (3*(genPrimorial n).sqrt+1)^9 :=
  ht.trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (Nat.le_sqrt.mpr hr)) 1) 9)

/-- Each certificate uses a lower square-root witness and the generated scan itself. -/
theorem scan_base_ninth (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 15) :
    scanTop n 2 ^ 2 < (3*(genPrimorial n).sqrt+1)^9 := by
  interval_cases n
  · exact base_scan_certificate 2 5 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 3 14 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 4 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 5 173 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 6 714 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 7 3114 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 8 14936 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 9 80434 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 10 447839 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 11 2724103 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 12 17442771 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 13 114379899 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 14 784149081 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  · exact base_scan_certificate 15 5708691485 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

theorem scanTop_dual_lt (n : ℕ) :
    scanTop n 2 < 3 * genPrimeAt (n+1)^2 * genPrimorial n ^ 2 := by
  let W := genPrimorial n
  let q := genPrimeAt (n+1)
  have hW : 0 < W := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  have h8 : 2^2 * 2 ≤ q^2 * W := Nat.mul_le_mul
    (Nat.pow_le_pow_left (genPrimeAt_prime (n+1)).two_le 2) (genPrimorial_two_le n)
  have e : scanEnd n 2 + 2 < 3*q^2*W := by
    change (9*q^2*W+3)/4+2 < _
    linarith only [h8,Nat.div_mul_le_self (9*q^2*W+3) 4]
  calc
    _ ≤ (scanEnd n 2+2)*W := Nat.sub_le _ 1
    _ < 3*q^2*W*W := Nat.mul_lt_mul_of_pos_right e hW
    _ = 3*q^2*W^2 := by ring

theorem ninth_sqrt_floor (W : ℕ) (hw : 1 ≤ W) :
    512 * W^4 * (W.sqrt+1) ≤ (3*W.sqrt+1)^9 := by
  have h : 1 ≤ W.sqrt := Nat.le_sqrt.mpr hw
  have ht : W ≤ (W.sqrt+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt W).le
  calc
    _ ≤ 512 * ((W.sqrt+1)^2)^4 * (W.sqrt+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left ht _))
    _ = (2*(W.sqrt+1))^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by linarith) _

theorem scanTop_sq_lt_ninth_of_primorial_bound (n : ℕ)
    (h : 81 * genPrimeAt (n+1)^8 ≤ 512^2 * genPrimorial n) :
    scanTop n 2 ^ 2 < (3*(genPrimorial n).sqrt+1)^9 := by
  let W := genPrimorial n
  let q := genPrimeAt (n+1)
  have ht : W < (W.sqrt+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt W
  have he : 9*q^4 ≤ 512*(W.sqrt+1) := by
    apply (Nat.pow_le_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).mp
    rw [mul_pow, ← pow_mul, mul_pow]
    exact h.trans (Nat.mul_le_mul_left _ ht.le)
  calc
    _ < (3*q^2*W^2)^2 := Nat.pow_lt_pow_left (scanTop_dual_lt n) (by norm_num)
    _ = 9*q^4 * W^4 := by ring
    _ ≤ 512*(W.sqrt+1) * W^4 := Nat.mul_le_mul_right _ he
    _ = 512*W^4*(W.sqrt+1) := by ring
    _ ≤ _ := ninth_sqrt_floor W (le_trans (by norm_num) (genPrimorial_two_le n))

theorem scan_head_cap_unconditional_all_n_ge_2 (n : ℕ) (hn : 2 ≤ n) :
    scanTop n 2 < (scanCut n 2 + 1) * (3 * (genPrimorial n).sqrt + 1) ^ 3 := by
  apply scan_scale_of_ninth
  rcases le_or_gt n 15 with hi|hi
  · exact scan_base_ninth n hn hi
  · exact scanTop_sq_lt_ninth_of_primorial_bound n (primorial_eighth_bound n hi).le

theorem scanFits_unconditional_all_n_ge_2 (n : ℕ) (hn : 2 ≤ n) : scanFits n 2 :=
  scan_head_cap_unconditional_all_n_ge_2 n hn

end
end ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
