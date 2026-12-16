import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreKorialRows.KorialStep
import Goldbach.Research.LegendreOppositeRails.KorialChart
import Goldbach.Research.LegendreOppositeRails.KorialTerminal
import Goldbach.Research.LegendreOppositeRails.OppositeReturn
import Goldbach.Research.LegendreOppositeRails.OppositePrice
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
variable {N b j x : ℕ}

def bundleMoment (N b j : ℕ) : ℕ :=
  ∑ x ∈ bundleRows N b, (rayHits (bundleBank N b x) j x).card

def bundleValue (N b : ℕ) : ℤ :=
  ∑ j ∈ range 6, (-1:ℤ)^j*(bundleMoment N b j:ℤ)

theorem ray_binomial (N b j x : ℕ) :
    (rayHits (bundleBank N b x) j x).card = (bundleStrikes N b x).card.choose j := by
  rw [ray_hits_exact (fun _ h => (bundle_prime h).2.2),card_powersetCard]
  rfl

/-- A five-hit row contains five different four-factor rays.
The alternating projection clears exactly the rows with no strikes. -/
theorem bundle_value_eq (hn : N < (b+1)^3) :
    bundleValue N b = (bundleClear N b).card := by
  rw [bundleValue,bundleClear,card_filter,Nat.cast_sum]
  simp only [bundleMoment,Nat.cast_sum,mul_sum,ray_binomial]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h := bonfPoly_eq_zero_ind_of_le (bundle_depth hn hx)
  simpa only [bonfPoly,card_eq_zero,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using h

theorem bundle_zero (N b : ℕ) : bundleMoment N b 0 = (bundleRows N b).card := by
  simp [bundleMoment,ray_binomial]

theorem bundle_degree_balance (hn : N < (b+1)^3) :
    (bundleClear N b).card + bundleMoment N b 1 + bundleMoment N b 3 + bundleMoment N b 5 =
      (bundleRows N b).card + bundleMoment N b 2 + bundleMoment N b 4 := by
  have h := bundle_value_eq hn
  norm_num [bundleValue,sum_range_succ,bundle_zero] at h
  linarith only [h]

theorem bundle_point (hb : 3 ≤ b) (hs : b ≤ N.sqrt) (hx : x ∈ bundleClear N b) :
    2 ≤ (fullCells N x).card + (if x.Prime then 1 else 0) +
      (if cubeFlag x then 1 else 0) := by
  obtain ⟨hc,hz⟩ := bundle_screen hb hs hx
  simpa only [hz,card_empty,mul_zero,add_zero] using opposite_point hc

theorem bundle_supply (hb : 3 ≤ b) (hs : b ≤ N.sqrt) :
    2*(bundleClear N b).card ≤ conicFirst N N.sqrt +
      ((shellSet N).filter Nat.Prime).card + 1 := by
  have h := sum_le_sum fun _ hx => bundle_point hb hs hx
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,←sum_filter,mul_one] at h
  rw [mul_comm _ 2] at h
  have sub : bundleClear N b ⊆ conicScreen N N.sqrt :=
    fun _ hx => (bundle_screen hb hs hx).1
  have sub' : bundleClear N b ⊆ shellSet N :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  exact h.trans (Nat.add_le_add (Nat.add_le_add
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _)
    (card_le_card (filter_subset_filter Nat.Prime sub')))
    ((card_le_card (filter_subset_filter cubeFlag sub')).trans (card_primeCubes_in_shell_le_one N)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
