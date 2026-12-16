import MixedShearCells
import PairExposure
import LiftedSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b p : ℕ} {S : Finset ℕ}

def shearColumn (N b : ℕ) (S : Finset ℕ) (q : ℕ) :=
  S.filter fun p => q ∈ shearRow N b p

theorem weighted_shear_transpose (N b : ℕ) (S : Finset ℕ) (w : ℕ → ℤ) :
    ∑ p ∈ S, (shearRow N b p).card * w p =
    ∑ q ∈ gapPrimes (gridRoot N) N, ∑ p ∈ shearColumn N b S q, w p := by
  simp only [shearColumn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have h : shearRow N b p ⊆ gapPrimes (gridRoot N) N := filter_subset ..
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h,sum_const,nsmul_eq_mul]

/-- Work in signed units of one fifth of the lower exposure weight. -/
def shearOffset (N b : ℕ) (L : ℤ) (p : ℕ) :=
  L - 5*p*(2*((strikeOn (headRows N b) p).card:ℤ) - (shearRow N b p).card - 1)

def shearBase (N b : ℕ) (S : Finset ℕ) (L : ℤ) :=
  ∑ p ∈ S, let M : ℤ := (strikeOn (headRows N b) p).card
           5*p*M*(M-1) - (shearRow N b p).card * L

def shearLoss (N b : ℕ) (S : Finset ℕ) (L : ℤ) (q : ℕ) :=
  ∑ p ∈ shearColumn N b S q, shearOffset N b L p

def shearRefund (N b p : ℕ) : ℤ :=
  let c := strikeMass (upperSign N) (headRows N b) p
  5*p*max 0 (-c)*(max 0 (-c)+1)

theorem falling_signed (c : ℤ) :
    ((c.toNat * (c.toNat-1) : ℕ) : ℤ) + max 0 (-c)*(max 0 (-c)+1) = c*(c-1) := by
  rcases le_total c 0 with h | h
  · rw [Int.toNat_of_nonpos h,max_eq_right (by linarith : 0 ≤ -c)]
    push_cast
    ring
  rw [max_eq_left (by linarith : -c ≤ 0),Nat.mul_sub_one, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  rw [Int.toNat_of_nonneg h]
  ring

theorem shear_price_identity (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hs : S ⊆ gapPrimes b (gridRoot N)) (L : ℤ) :
    5*(pairExposure (headRows N b) S (upperSign N) : ℤ) + ∑ p ∈ S, shearRefund N b p =
    shearBase N b S L + ∑ q ∈ gapPrimes (gridRoot N) N, shearLoss N b S L q := by
  unfold shearLoss shearBase pairExposure
  rw [←weighted_shear_transpose,Nat.cast_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  unfold netSlots shearRefund shearOffset
  rw [Nat.cast_mul]
  dsimp only
  have h := congrArg ((5*(p:ℤ))*·)
    (falling_signed (strikeMass (upperSign N) (headRows N b) p))
  rw [shear_strike_charge h2 hb (hs hp)] at h ⊢
  linarith only [h]

/-- A pointwise comparison for each physical upper column, with arbitrary centering. -/
theorem shear_pool_le_row (N b : ℕ) (S : Finset ℕ) (L : ℤ) :
    ∑ q ∈ gapPrimes (gridRoot N) N, max 0 (shearLoss N b S L q) ≤
      ∑ p ∈ S, (shearRow N b p).card * max 0 (shearOffset N b L p) := by
  rw [weighted_shear_transpose]
  exact sum_le_sum fun q _ => max_le (sum_nonneg fun _ _ => le_max_left ..)
    (sum_le_sum fun _ _ => le_max_right ..)

theorem transpose_price (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hs : S ⊆ gapPrimes b (gridRoot N)) (L : ℤ) :
    5*(pairExposure (headRows N b) S (upperSign N) : ℤ) ≤
    shearBase N b S L + ∑ q ∈ gapPrimes (gridRoot N) N, max 0 (shearLoss N b S L q) := by
  have h : 0 ≤ ∑ p ∈ S, shearRefund N b p := by
    apply sum_nonneg
    intro p _
    unfold shearRefund
    dsimp only
    positivity
  refine (le_add_of_nonneg_right h).trans ?_
  rw [shear_price_identity h2 hb hs L]
  exact add_le_add_right (sum_le_sum fun _ _ => le_max_right ..) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
