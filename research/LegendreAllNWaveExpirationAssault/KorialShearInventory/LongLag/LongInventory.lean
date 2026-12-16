import QuotaColumns
import QuotaBalance
import PairExposure
import UpperLagInventory
import DistantLag
import KorialInventory
import LiftedSupply
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b q p M : ℕ}

def longUpper (N b M : ℕ) :=
  ∑ k ∈ Icc M b, ∑ q ∈ gapPrimes (gridRoot N) N, 2*q*(upperLagStarts N b q k).card

def shortInventory (N b M : ℕ) :=
  ∑ p ∈ gapPrimes b (gridRoot N), p *
    ((shearCofactors N b p).card -
      smallOmega (Nat.gcd (upperKorial N) (∏ u ∈ shearCofactors N b p, u)) - M)^2

theorem quota_inventory_eq (hb : N < (b+1)^3) (h2 : 2 ≤ b) (M : ℕ) :
    clippedSquare (headRows N b) (gapPrimes b (gridRoot N)) (upperSign N) M =
      shortInventory N b M := by
  apply sum_congr rfl
  intro p hp
  simp only [netSlots,upper_inventory_charge h2 hb hp,Int.toNat_sub]

theorem quota_upper_le (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hM : 1 ≤ M) :
    clippedSquare (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) M ≤
      longUpper N b M := by
  rw [clippedSquare,longUpper,sum_comm (s:=Icc M b)]
  apply sum_le_sum
  intro q hq
  let T := strikeOn (headRows N b) q
  have e : netSlots (headRows N b) (fun _ => 1) q = T.card := by
    simp [T,netSlots,strikeMass]
  have ht : ∀ x ∈ T, ∀ y ∈ T, x < y → ∃ k : ℕ, y = x+2*q*k := by
    intro x hx y hy h
    obtain ⟨k,_,he,_⟩ := upper_lag_bounds hb h2 hs hq hx hy h
    exact ⟨k,he⟩
  have hd := distant_square hM ht
  have hr := distant_upper_count hb h2 hs hq hM
  rw [e,←mul_sum,←hr]
  have hw : (T.card-M)^2 ≤ 2*farCount T q M :=
    (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_succ _) :
      (T.card-M)^2 ≤ (T.card-M)*((T.card-M)+1)).trans hd
  exact (Nat.mul_le_mul_left q hw).trans_eq (by dsimp [T]; ring)

theorem quota_cost_reduction (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hM : 1 ≤ M) :
    quotaCost N b M ≤ 3*longUpper N b M + 5*shortInventory N b M := by
  rw [quotaCost,quota_inventory_eq hb h2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (quota_upper_le hb h2 hs hM)) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
