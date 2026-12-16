import TransposedPairDebt
import MixedShearCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import UpperCompositeCover
import PairBalance
import PairExposure
import LiftedSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b q : ℕ}

def directedCost (q m : ℕ) : ℤ := 3*q*(m:ℤ)*((m:ℤ)-1)

def upperPool (N b : ℕ) (L : ℤ) : ℤ :=
  let S := gapPrimes b (gridRoot N)
  shearBase N b S L + ∑ q ∈ gapPrimes (gridRoot N) N,
    max 0 (directedCost q (strikeOn (headRows N b) q).card + shearLoss N b S L q)

/-- Keep only the pairs with two exterior prime partners in the first term.
The remaining high pairs have a lower witness in this same column. -/
def exteriorPool (N b : ℕ) (L : ℤ) : ℤ :=
  let S := gapPrimes b (gridRoot N)
  shearBase N b S L + ∑ q ∈ gapPrimes (gridRoot N) N,
    let m : ℤ := (strikeOn (headRows N b) q).card
    let e := (exteriorHits N b q).card
    directedCost q e + max 0 (3*q*(m+e-1)*(shearColumn N b S q).card + shearLoss N b S L q)

theorem directed_nonneg (q m : ℕ) : 0 ≤ directedCost q m := by
  unfold directedCost
  rcases Nat.eq_zero_or_pos m with h|h
  · simp [h]
  have hm : (1:ℤ) ≤ m := by exact_mod_cast h
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)

theorem upper_directed_sum (N b : ℕ) :
    3*(pairExposure (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) : ℤ) =
    ∑ q ∈ gapPrimes (gridRoot N) N, directedCost q (strikeOn (headRows N b) q).card := by
  rw [pairExposure,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  have e : netSlots (headRows N b) (fun _ => 1) q = (strikeOn (headRows N b) q).card := by
    simp [netSlots,strikeMass]
  rw [e,Nat.cast_mul,Nat.mul_sub_one,Nat.cast_sub (Nat.le_mul_self _)]
  unfold directedCost
  push_cast
  ring

/-- Pool opposite signs before taking any positive part. Every integer L works. -/
theorem pooled_upper_debit (hb : N < (b+1)^3) (h2 : 2 ≤ b) (L : ℤ) :
    (jointExposure N b (gridRoot N) : ℤ) ≤ upperPool N b L := by
  let S := gapPrimes b (gridRoot N)
  have hr : 0 ≤ ∑ p ∈ S, shearRefund N b p := by
    apply sum_nonneg
    intro p _
    unfold shearRefund
    dsimp only
    positivity
  have he := shear_price_identity h2 hb (show S ⊆ gapPrimes b (gridRoot N) from le_rfl) L
  refine (le_add_of_nonneg_right hr).trans ?_
  rw [jointExposure,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    add_assoc,he,upper_directed_sum,add_left_comm,←sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun _ _ => le_max_right ..)

theorem pooled_le_split (N b : ℕ) (L : ℤ) :
    let S := gapPrimes b (gridRoot N)
    upperPool N b L ≤
      3*(pairExposure (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) : ℤ)
      + (shearBase N b S L + ∑ q ∈ gapPrimes (gridRoot N) N, max 0 (shearLoss N b S L q)) := by
  intro S
  rw [upper_directed_sum,add_left_comm,←sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun q _ =>
    max_le (add_nonneg (directed_nonneg ..) (le_max_left ..))
      (add_le_add le_rfl (le_max_right ..)))

theorem directed_cover {m e d : ℕ} (q : ℕ) (a : ℤ) (he : e ≤ m) (hc : m ≤ e+d)
    (h0 : m = 0 → d = 0) :
    max 0 (directedCost q m + a) ≤
    directedCost q e + max 0 (3*q*((m:ℤ)+e-1)*d+a) := by
  apply max_le (add_nonneg (directed_nonneg ..) (le_max_left ..))
  rcases Nat.eq_zero_or_pos m with h|h
  · have h' := Nat.eq_zero_of_le_zero (he.trans h.le)
    simp [h,h',h0 h,directedCost]
  have hm : (1:ℤ) ≤ m := by exact_mod_cast h
  have hd : (m:ℤ)-e ≤ d := sub_le_iff_le_add'.mpr (by exact_mod_cast hc)
  have hv := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 3*(q:ℤ)*((m:ℤ)+e-1) from mul_nonneg (by positivity)
      (sub_nonneg.mpr (hm.trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))))
  refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
  unfold directedCost
  linarith only [hv]

theorem pool_le_exterior (hb : N < (b+1)^3) (h2 : 2 ≤ b) (L : ℤ) :
    upperPool N b L ≤ exteriorPool N b L :=
  add_le_add le_rfl (sum_le_sum fun q hq =>
    directed_cover q _ (card_le_card (filter_subset ..)) (upper_composite_count hb h2 hq)
      (fun he => card_eq_zero.mpr (eq_empty_of_forall_notMem (fun p hp => by
        have h : mixedAddress N p q ∈ strikeOn (headRows N b) q :=
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).2).2,
            dvd_mul_of_dvd_left (dvd_mul_left q p) _⟩
        rw [card_eq_zero.mp he] at h
        exact notMem_empty _ h))))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
