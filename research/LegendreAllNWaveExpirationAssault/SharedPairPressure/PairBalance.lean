import PairBandRead
import PairRates
import PairExposure
import LagClipped
import OuterRungRate
import LiftedSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b t : ℕ}

def jointExposure (N b t : ℕ) :=
  3 * pairExposure (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) +
  5 * pairExposure (headRows N b) (gapPrimes b t) (upperSign N)

def columnStarts (N b t : ℕ) :=
  firstHits (headRows N b) (gapPrimes (gridRoot N) N) 1 +
  firstHits (headRows N b) (gapPrimes b t) 1

def afterBoth (N b t : ℕ) :=
  afterFirst (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) +
  afterFirst (headRows N b) (gapPrimes b t) (upperSign N)

theorem pair_balance (b : ℕ) (ht : t ≤ N) :
    ((headRows N b).card:ℤ) ≤ bandRead N b t + columnStarts N b t + afterBoth N b t := by
  have hu := charge_after_first (headRows N b) (gapPrimes (gridRoot N) N)
    (f:=fun _ => 1) (fun _ => le_rfl)
  have hv := charge_after_first (headRows N b) (gapPrimes b t)
    (f:=upperSign N) (fun _ => sub_le_self _ (Int.natCast_nonneg _))
  rw [←band_read_split b ht,columnStarts,afterBoth,Nat.cast_add,Nat.cast_add]
  linarith only [hu,hv]

theorem cross_price {x y a b u v : ℚ} (hx : x^2 ≤ u*a) (hy : y^2 ≤ v*b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (x+y)^2 ≤ (u/3 + v/5) * (3*a+5*b) := by
  have hm := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg hu ha)
  have hc : 30*x*y ≤ 25*u*b + 9*v*a := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hm, sq_nonneg (25*u*b-9*v*a)]
  linarith only [hc,hx,hy]

theorem after_both_square (N b t : ℕ) :
    (afterBoth N b t:ℚ)^2 ≤ pairRate N b t * jointExposure N b t := by
  have hpos (a c : ℕ) (p) (h : p ∈ gapPrimes a c) := (mem_filter.mp h).2.pos
  have hnon (a c : ℕ) : 0 ≤ gapRate a c := sum_nonneg fun _ _ => by positivity
  unfold afterBoth jointExposure pairRate
  push_cast
  exact cross_price
    (after_first_square _ _ (hpos (gridRoot N) N)) (after_first_square _ _ (hpos b t))
    (by positivity) (by positivity) (hnon _ _) (hnon _ _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
