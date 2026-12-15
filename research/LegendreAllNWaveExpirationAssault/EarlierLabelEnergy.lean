import EarlierLabelCells
import UnitClippedEnergy
import ColumnSupport
import ChargedColumns
import PrefixUnitCrest
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion

theorem exposure_count (N : ℕ) (a : ℕ → ℤ) :
    (∑ p ∈ columnLabels N, ∑ i ∈ earlierCells N p, (a (i+1))^2) ≤
      ∑ i ∈ range N, (slotCount N i:ℤ)*(a (i+1))^2 := by
  simp only [earlierCells,sum_filter]
  rw [sum_comm]
  refine sum_le_sum (fun i _ => ?_)
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (card_le_card ?_)) (sq_nonneg _)
  exact fun _ h => (mem_filter.mp h).2.2

def earlierEnergy (N : ℕ) (a : ℕ → ℤ) :=
  ∑ p ∈ columnLabels N, (earlierRead N a p)^2

theorem all_stage_unit_energy {N n k : ℕ} (hd : 2^k ≤ genPrimeAt n)
    (hl : 2^k ≤ N) (hk : 2 ≤ k) :
    let W := genPrimorial n
    ((k:ℤ)+2)*earlierEnergy N (unitJump W) ≤
      2*(40*(Nat.log 2 N:ℤ)+40)^2*(↑(N/3):ℤ)^2 *
        ((20*(Nat.log 2 N:ℤ)+32)*N*((W:ℤ)-W.totient)^2) := by
  intro W
  have hn : 2 ≤ N := (le_trans (by norm_num : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk)).trans hl
  let B := 2*(40*(Nat.log 2 N:ℤ)+40)^2*(↑(N/3):ℤ)^2
  have hh : earlierEnergy N (unitJump W) ≤ B*clippedEnergy W N := by
    unfold earlierEnergy
    refine (sum_le_sum fun p h => earlier_price_square hn h (unitJump W)).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (exposure_count N _) (show 0 ≤ B by unfold B; positivity)
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (k:ℤ)+2)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (clipped_unit_bound hd hl hk) (show 0 ≤ B by unfold B; positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
