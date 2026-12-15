import UnitColumnPacking
import ColumnSupport
import ChargedColumns
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion

def unitVisits (N W : ℕ) :=
  ∑ j ∈ unitColumns W N, (markedColumn (N*N) (2*N) (j+1)).card

theorem packing_control {W D N : ℕ} (hb : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W) :
    earlyProduction D * unitVisits N W ≤ (Nat.log 2 (D*N)+2)*(3*N*D) := by
  let S := range D ×ˢ unitColumns W N
  have hs : S.image pairIndex ⊆ range (2^(Nat.log 2 (D*N)+1)) := by
    intro a ha
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have h : (i+1)*(j+1) ≤ D*N :=
      Nat.mul_le_mul (mem_range.mp hi) (mem_range.mp (mem_filter.mp hj).1)
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt
      (h.trans_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)))
  let v := fun t => 3*N*D/(t+1)
  calc
    _ = ∑ s ∈ S, D/(s.1+1)*(markedColumn (N*N) (2*N) (s.2+1)).card := by
      unfold S earlyProduction unitVisits
      rw [sum_product,sum_mul]
      exact sum_congr rfl (fun _ _ => mul_sum _ _ _)
    _ ≤ ∑ s ∈ S, v (pairIndex s) := by
      refine sum_le_sum fun s hs => packed_same_column ?_
      exact mem_range.mp (mem_filter.mp (mem_product.mp hs).2).1
    _ = ∑ a ∈ S.image pairIndex, v a := (sum_image (packed_injection hb)).symm
    _ ≤ ∑ a ∈ range (2^(Nat.log 2 (D*N)+1)), v a :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := octave_charge _ _

theorem packed_stage_visits {N k n : ℕ} (hd : 2^k ≤ genPrimeAt n) :
    (k+2)*unitVisits N (genPrimorial n) ≤ 6*N*(Nat.log 2 (2^k*N)+2) := by
  have h : ∀ p : ℕ, p.Prime → p ≤ 2^k → p ∣ genPrimorial n := fun p hp hle =>
    ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mpr (hle.trans hd)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  linarith only [Nat.mul_le_mul_right (unitVisits N (genPrimorial n)) (early_lower k),
    packing_control (N := N) h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
