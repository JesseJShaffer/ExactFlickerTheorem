import Goldbach.Research.LegendreShortGrid.ShortSquareColumns
import Goldbach.Research.LegendreShortGrid.ShortGridLoss
import Goldbach.Research.LegendreShortGrid.ShortBankBalance
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralOuter
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b c : ℕ}

/-- Both coordinates can use the same b-bank. Raising just the divisor cut
    to c removes exactly the short pairs touched by the extra pulses. -/
def nonSquareGrid (N b c : ℕ) :=
  ∑ d ∈ squareRemoved N c, ((Ioc (N*N/d) ((N*N+2*N)/d)).filter (isZRough b)).card

def secondarySupply (N b : ℕ) :=
  (headRows N (gridRoot N)).card + ∑ x ∈ headRows N b, residualInClip N N x

def unpaidShort (N b c : ℕ) :=
  ∑ x ∈ headRows N b, (shortEdges N c x).card

theorem secondary_supply_exact (hb : N < (b+1)^3) (hz : b ≤ gridRoot N) :
    secondarySupply N b = lowerSupply N b + omittedBank N b := by
  have h (x : ℕ) (hx : x ∈ headRows N b) :
      bankAllowance N N x = (bankProductsAt N N x).card +
        (if isZRough (gridRoot N) x then 1 else 0) + residualInClip N N x := by
    simp only [bankAllowance,unit_bank_rough (mem_filter.mp hx).1]
  have hs := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib] at hs
  have ht : (∑ x ∈ headRows N b, if isZRough (gridRoot N) x then 1 else (0:ℕ)) =
      (headRows N (gridRoot N)).card := total_clear_read N hz
  rw [ht] at hs
  have hd := short_bank_split hb hz
  change lowerSupply N b + (∑ x ∈ headRows N b, (bankProductsAt N N x).card) +
    omittedBank N b = ∑ x ∈ headRows N b, bankAllowance N N x at hd
  rw [secondarySupply]
  linarith only [hs,hd]

theorem non_square_transpose (hbc : b ≤ c) :
    nonSquareGrid N b c = ∑ x ∈ headRows N b, (squareRemovedAt N c x).card := by
  simp only [squareRemovedAt,card_filter]
  rw [sum_comm,nonSquareGrid]
  refine sum_congr rfl fun d hd => ?_
  have h0 := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hd).1).1
  have hr : isZRough b d := by
    intro p hp
    have hc : p ∈ pulseBank c := by
      obtain ⟨hi,pp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans hbc⟩,pp⟩
    exact (mem_filter.mp hd).2.1 p hc
  rw [←card_filter,headRows,bilateral_shear _ _ h0,ite_eq_left hr]

theorem non_square_exact (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hbc : b ≤ c)
    (hz : c ≤ gridRoot N) :
    nonSquareGrid N b c = outerMarginal N b + unpaidShort N b c := by
  rw [non_square_transpose hbc,outer_marginal_rows,unpaidShort,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => square_removed_card
    (hb.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hbc) _)) hz
    ((h1.trans hbc).trans hz)

/-- Exact unpriced part of the test on all shells and all intermediate cuts. -/
theorem non_square_defect (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hbc : b ≤ c)
    (hz : c ≤ gridRoot N) :
    secondarySupply N b + singletonTotal N b N + unpaidShort N b c =
      nonSquareGrid N b c + ((shellSet N).filter Nat.Prime).card := by
  rw [secondary_supply_exact hb (hbc.trans hz),short_missing_exact hb (hbc.trans hz),
    non_square_exact hb h1 hbc hz,add_right_comm]

theorem non_square_survival (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hz : b ≤ gridRoot N)
    (h : nonSquareGrid N b b < secondarySupply N b) : FirstWave.ShellPrime N := by
  have he := non_square_defect hb h1 le_rfl hz
  have hp : 0 < ((shellSet N).filter Nat.Prime).card := by
    linarith only [he,h,Nat.zero_le (singletonTotal N b N),Nat.zero_le (unpaidShort N b b)]
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hi,pp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨p,pp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
