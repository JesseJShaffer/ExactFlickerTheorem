import Goldbach.Research.LegendreShortGrid.ShortBankRead
import Goldbach.Research.LegendreShortGrid.ShortBankEdges
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortRotorCount
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x : ℕ}

/-- The natural subtraction clips just this address. Every label in this
    expression is scanned at most through the cube root of the upper endpoint. -/
def clippedCredit (N b x : ℕ) : ℕ :=
  1 + (bankKept N b x).card + 2*(if bankCross N x then 1 else 0) -
    (digitSet (gridRoot N) b x).card

def lowerSupply (N b : ℕ) : ℕ := ∑ x ∈ headRows N b, clippedCredit N b x

def outerMarginal (N b : ℕ) : ℕ :=
  ∑ p ∈ gapPrimes (gridRoot N) N, (strikeOn (headRows N b) p).card

theorem digits_split_at_cube (hc : b ≤ gridRoot N) :
    (digitSet N b x).card =
      (digitSet (gridRoot N) b x).card + (digitSet N (gridRoot N) x).card := by
  have h : (digitSet N b x).filter (· ≤ gridRoot N) = digitSet (gridRoot N) b x := by
    ext p
    simp only [digitSet,gapPrimes,mem_filter,mem_Ioc]
    exact ⟨fun k => ⟨⟨⟨k.1.1.1.1,k.2⟩,k.1.1.2⟩,k.1.2⟩,
      fun k => ⟨⟨⟨⟨k.1.1.1,k.1.1.2.trans (grid_root_le _)⟩,k.1.2⟩,k.2⟩,k.1.1.2⟩⟩
  have u : (digitSet N b x).filter (fun p => ¬p ≤ gridRoot N) = digitSet N (gridRoot N) x := by
    ext p
    simp only [digitSet,gapPrimes,mem_filter,mem_Ioc,not_le]
    exact ⟨fun k => ⟨⟨⟨k.2,k.1.1.1.2⟩,k.1.1.2⟩,k.1.2⟩,
      fun k => ⟨⟨⟨⟨hc.trans_lt k.1.1.1,k.1.1.2⟩,k.1.2⟩,k.2⟩,k.1.1.1⟩⟩
  rw [←h,←u,card_filter_add_card_filter_not]

theorem clipped_credit_upper (hb : N < (b+1)^3) (hc : b ≤ gridRoot N)
    (hx : x ∈ headRows N b) :
    clippedCredit N b x ≤ (if x.Prime then 1 else 0) + (digitSet N (gridRoot N) x).card := by
  have h := crossed_row hb hx
  rw [digits_split_at_cube hc] at h
  simp only [clippedCredit,bank_kept_exact hb hx,bank_cross_exact hx]
  exact Nat.sub_le_iff_le_add.mpr (by linarith only [h])

theorem outer_marginal_rows (N b : ℕ) :
    outerMarginal N b = ∑ x ∈ headRows N b, (digitSet N (gridRoot N) x).card := by
  apply Nat.cast_injective (R:=ℚ)
  simp only [Nat.cast_sum,outerMarginal,strikeOn,digitSet,←sum_boole]
  rw [sum_comm]

theorem clipped_bank_bound (hb : N < (b+1)^3) (hc : b ≤ gridRoot N) :
    lowerSupply N b ≤ ((headRows N b).filter Nat.Prime).card + outerMarginal N b := by
  have hs := sum_le_sum fun x hx => clipped_credit_upper hb hc hx
  rw [sum_add_distrib,sum_boole,←outer_marginal_rows] at hs
  exact hs

theorem short_bank_survival
    (h : outerMarginal N (icbrtNat N) < lowerSupply N (icbrtNat N)) : FirstWave.ShellPrime N := by
  have hc : icbrtNat N ≤ gridRoot N := le_icbrtNat_of_cube_le
    ((icbrtNat_spec N).1.trans (by nlinarith))
  have hs := clipped_bank_bound (icbrtNat_spec N).2 hc
  have hp : 0 < ((headRows N (icbrtNat N)).filter Nat.Prime).card := by linarith only [hs,h]
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨p,hp,hl,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
