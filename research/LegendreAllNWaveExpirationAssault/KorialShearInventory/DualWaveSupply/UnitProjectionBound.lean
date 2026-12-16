import UnitProjectionRead
import UnitStrikeStep
import DualInventory
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n t m c r : ℕ}

theorem unit_strike_value (ht : 1 ≤ t) (hr : ClearLabel n c r)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) :
    let W := genPrimorial n
    ((unitStrikes W (t*W-1) ((t+2)*W-1) (r*m)).card:ℚ) =
      (2*(W.totient:ℚ)/r)*(1/m) + strikeError W (t*W-1) ((t+2)*W-1) (r*m) := by
  intro W
  have hw : 0 < W := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have hl := Nat.mul_pos ht hw
  have hu := Nat.mul_pos (show 0 < t+2 by linarith) hw
  have hw' : (0:ℚ) < W := Nat.cast_pos.mpr hw
  have hr' : (0:ℚ) < r := Nat.cast_pos.mpr hr.1
  have hm' : (0:ℚ) < m := Nat.cast_pos.mpr (clear_product hr hm).1
  rw [strikeError]
  push_cast [Nat.cast_sub hu,Nat.cast_sub hl]
  field_simp
  ring

theorem unit_column_value (ht : 1 ≤ t) (hc : 1 ≤ c) (hr : ClearLabel n c r) :
    unitColumn n t c r = uniformSupply n c / r + unitRemainder n t c r := by
  let D := cap2SetSelbergSupport n c
  let T := 2*((genPrimorial n).totient:ℚ)/(r:ℚ)
  have he : uniformSupply n c / r = T * ∑ m ∈ cap2LcmImage D, lambda2Weight D m / m := by
    rw [lambda2_main_conservation (cap2Set_quadSupport n c hc),uniformSupply,div_right_comm]
    simp [T,div_eq_mul_inv]
  rw [unit_column_read ht hr,he,mul_sum,unitRemainder,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [unit_strike_value ht hr hm]
  unfold T
  ring

theorem unit_remainder_abs (t : ℕ) (hr : ClearLabel n c r) :
    let D := cap2SetSelbergSupport n c
    |unitRemainder n t c r| ≤
      (2:ℚ)^(n+1) * ∑ m ∈ cap2LcmImage D, |lambda2Weight D m| := by
  intro D
  rw [unitRemainder,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul,mul_comm]
  have h := clear_product hr hm
  have hl : t*genPrimorial n-1 ≤ (t+2)*genPrimorial n-1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_add_right t 2)) 1
  exact mul_le_mul_of_nonneg_right (strike_error_generated n hl (Nat.mul_pos hr.1 h.1) h.2.2) (abs_nonneg _)

theorem unit_spectrum_width (n : ℕ) (hc : 1 ≤ c) :
    let D := cap2SetSelbergSupport n c
    ∑ m ∈ cap2LcmImage D, |lambda2Weight D m| ≤ (c:ℚ)^2 := by
  intro D
  have hs := cap2Set_quadSupport n c hc
  have ht : D.card ≤ c := by
    have hD : D ⊆ Icc 1 c := filter_subset _ _
    simpa using card_le_card hD
  calc
    _ ≤ ∑ m ∈ cap2LcmImage D, ∑ _p ∈ (D ×ˢ D).filter (fun p => p.1.lcm p.2 = m), (1:ℚ) := by
      refine sum_le_sum fun m _ => ?_
      unfold lambda2Weight
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
      obtain ⟨hd,he⟩ := mem_product.mp (mem_filter.mp ha).1
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (best_abs_le_one hs hd)).trans (best_abs_le_one hs he)
    _ = (D.card:ℚ)^2 := by
      rw [lcm_fiber_sum D (fun _ => 1)]
      simp [sq]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ht) 2

theorem unit_supply_bound (n : ℕ) (ht : 1 ≤ t) (hc : 1 ≤ c) :
    |unitProjection n t c - uniformSupply n c| ≤ (2:ℚ)^(n+1) * c^2 := by
  have hr : ClearLabel n c 1 := ⟨Nat.one_pos,Nat.coprime_one_left _,fun _ _ => Nat.coprime_one_left _⟩
  have he : unitProjection n t c = unitColumn n t c 1 := by simp [unitProjection,unitColumn]
  rw [he,unit_column_value ht hc hr,Nat.cast_one,div_one,add_sub_cancel_left]
  exact (unit_remainder_abs t hr).trans (mul_le_mul_of_nonneg_left (unit_spectrum_width n hc) (by positivity))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
