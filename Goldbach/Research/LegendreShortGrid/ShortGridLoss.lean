import Goldbach.Research.LegendreShortGrid.ShortGridCompare
import Goldbach.Research.LegendreShortGrid.ShortBankBalance
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.LegendreBilateralRead.BilateralReturn
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {N b : ℕ}

def shortProductCount (N b : ℕ) :=
  ∑ x ∈ headRows N b, (bankProductsAt N N x).card

def omittedBank (N b : ℕ) :=
  bankTotal N b N - (lowerSupply N b + shortProductCount N b)

/-- All ordinary upper hits from a two-axis shear through b and the lower bank. -/
theorem short_grid_split (hb : N < (b+1)^3) :
    bilateralGrid N b N = shortProductCount N b + outerMarginal N b := by
  rw [←bilateral_transpose,shortProductCount,outer_marginal_rows,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  rw [upper_digit_partition hm hr hb le_rfl,outer_digit_set hm]

theorem short_bank_split (hb : N < (b+1)^3) (hc : b ≤ gridRoot N) :
    lowerSupply N b + shortProductCount N b + omittedBank N b = bankTotal N b N := by
  rw [omittedBank,Nat.add_sub_of_le]
  unfold lowerSupply shortProductCount
  rw [←sum_add_distrib]
  exact sum_le_sum fun _ hx => short_grid_dominance hb hc hx

/-- Exact disjoint costs left by the rotor. The first one is entirely below
    the cube cut. The second uses only the paired rows of the promoted scan. -/
theorem short_missing_exact (hb : N < (b+1)^3) (hc : b ≤ gridRoot N) :
    lowerSupply N b + omittedBank N b + singletonTotal N b N =
      outerMarginal N b + ((shellSet N).filter Nat.Prime).card := by
  have h := full_paired_exact hb (hc.trans (grid_root_le _))
  rw [pairedSupply,mirror_stop hb le_rfl,short_grid_split hb,←short_bank_split hb hc] at h
  linarith only [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
