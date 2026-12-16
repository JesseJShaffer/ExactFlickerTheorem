import AnalyticLagHeight
import AnalyticLagReceiver
import AnalyticPressure
import HeightRungs
import HeightInterior
import LagByPeriod
import LagScale
import RailCompletion
import BundlePrice
import KorialChart
import ChartContacts
import ChartCharacters
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {N b : ℕ}

/-- Kept separate from the asymptotic price so no missing outside
columns are discarded before the onset. -/
theorem rail_signed_gate (hb : 3 ≤ b) (hs : b ≤ N.sqrt)
    (hr : pressureCut N ≤ 1)
    (hd : (∑ t ∈ chartLabels, chartExcess N t) <
      (1-pressureCut N)*(2*railFloor N b-1)) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hh := bundle_signed_price hb hs (projective_rate_cut N) hr
  have ht := mul_le_mul_of_nonneg_left (rail_completion_floor N b) (sub_nonneg.mpr hr)
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero] at hh
  linarith only [hh,hd,ht]

theorem lag_two_checks (hn : 1<N) (hs : heightStart N)
    (hg : ((bundleRows N (heightRoot N^7)).card:ℚ)/3 + 1/2 < railFloor N (heightRoot N^7))
    (hl : lagExposed N (heightCut N (heightSpan N)) (lagStop N) ≤
      4*((bundleRows N (heightRoot N^7)).card:ℚ)/5) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have he := (lag_height_floor hn hs).2
  by_contra! hc
  rw [Nat.eq_zero_of_le_zero hc,Nat.cast_zero] at he
  linarith only [he,hg,hl,Nat.cast_nonneg (α:=ℚ) (bundleRows N (heightRoot N^7)).card]

theorem lag_shell_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      (heightStart N ∧
        3*lagExposed N (heightCut N (heightSpan N)) (lagStop N) +
          17*((bundleRows N (heightRoot N^7)).card:ℚ)/1000 <
          4*(2*railFloor N (heightRoot N^7)-1)) ∨
      ∃ b : ℕ, 3 ≤ b ∧ b ≤ N.sqrt ∧ pressureCut N ≤ 1 ∧
        (∑ t ∈ chartLabels, chartExcess N t) <
          (1-pressureCut N)*(2*railFloor N b-1)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  by_cases hc : 30 ≤ N
  · have hi : 0 < ((shellSet N).filter Nat.Prime).card := by
      rcases h N hc with ⟨hs,hh⟩|⟨b,hb,hs,hr,hd⟩
      · have he := (lag_height_floor (show 1<N by linarith) hs).2
        by_contra! hu
        rw [Nat.eq_zero_of_le_zero hu,Nat.cast_zero] at he
        linarith only [he,hh]
      exact rail_signed_gate hb hs hr hd
    obtain ⟨p,hp⟩ := card_pos.mp hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨p,hb,(mem_Ioc.mp ha).1,by nlinarith [(mem_Ioc.mp ha).2]⟩
  exact FirstWave.first_thirty_shells hn (lt_of_not_ge hc)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
