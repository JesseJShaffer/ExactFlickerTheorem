import BalancedWidth
import LagBudget
import SupplyCoefficient
import OuterRungRate
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b t u : ℕ}

theorem gap_rate_split (h : b ≤ t) (k : t ≤ u) :
    gapRate b u = gapRate b t + gapRate t u := by
  have hu : gapPrimes b u = gapPrimes b t ∪ gapPrimes t u := by
    ext p
    simp only [gapPrimes,mem_filter,mem_union,mem_Ioc]
    constructor
    · rintro ⟨⟨a,d⟩,hp⟩
      rcases le_or_gt p t with e|e
      · exact Or.inl ⟨⟨a,e⟩,hp⟩
      exact Or.inr ⟨⟨e,d⟩,hp⟩
    rintro (⟨⟨a,d⟩,hp⟩|⟨⟨a,d⟩,hp⟩)
    · exact ⟨⟨a,d.trans k⟩,hp⟩
    exact ⟨⟨h.trans_lt a,d⟩,hp⟩
  have hd : Disjoint (gapPrimes b t) (gapPrimes t u) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_Ioc.mp (mem_filter.mp hq).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [gapRate,hu,sum_union hd]
  rfl

theorem gap_rate_key (N : ℕ) : gapRate N.sqrt (gridRoot N) ≤ keyMass N := by
  rw [gapRate,gapPrimes,sum_filter,←Ico_add_one_add_one_eq_Ioc,←sum_Ico_add',
    keyMass,sum_filter]
  apply sum_le_sum
  intro i _
  split
  · rename_i hp
    have hi : 0 < i := by linarith [hp.two_le]
    exact one_div_le_one_div_of_le (by positivity) (by norm_cast; exact Nat.le_succ _)
  exact le_rfl

def pairRate (N b t : ℕ) : ℚ :=
  gapRate (gridRoot N) N / 3 + gapRate b t / 5

theorem pair_rates (hn : (2^216)^3 ≤ N) (hb : N < (b+1)^3) (hs : b ≤ N.sqrt) :
    pairRate N b N.sqrt ≤ 7/30 ∧ pairRate N b (gridRoot N) ≤ 3/10 := by
  obtain ⟨hl,hr⟩ := supply_band_rates hn hb
  have hk := third_key_mass ((by norm_num : 2^192 ≤ (2^216)^3).trans hn)
  unfold pairRate
  rw [gap_rate_split hs (show N.sqrt ≤ gridRoot N from outer_cut_ge _)]
  constructor
  · linarith
  linarith [gap_rate_key N]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
