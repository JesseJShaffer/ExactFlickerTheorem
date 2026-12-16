import AnalyticToll
import AnalyticPressure
import AnalyticSparseLoss
import AnalyticChartRate
import GramFloor
import SignedPressure
import ProjectiveToll
import ContactGram
import PairReceiver
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open CubicRSCTrapezoidGrammar
variable {N : ℕ}

theorem projective_rate_cut (N : ℕ) :
    ∀ t ∈ chartLabels, chartRate t N.sqrt N ≤ pressureCut N := by
  intro t ht
  rw [pressureCut]
  split
  · exact chart_rate_three_quarters ht ‹_›
  exact chart_rate_max N ht

theorem projective_large_bill (hn : 30 ≤ N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    8*(conicBill N N.sqrt:ℚ) ≤
      4*conicFirst N N.sqrt + 3*lagPrice N + 3/16*referenceCells N := by
  have hs : 3 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
  have hb := projective_bill_bound hs (projective_rate_cut N)
  have h1 : 1<N := by linarith
  rw [pressureCut,ite_eq_left (sparse_analytic_onset h1 hj)] at hb
  linarith only [hb,projective_reference_cost h1 hj]

/-- The only pair statistic remaining counts two distinct physical addresses. -/
theorem projective_prime_floor (hn : 30 ≤ N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N)) :
    4*(conicFirst N N.sqrt:ℚ) ≤ 8*((shellSet N).filter Nat.Prime).card +
      3*lagPrice N + 3/16*referenceCells N := by
  have h : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (conicBill N N.sqrt:ℚ) := by
    exact_mod_cast conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt
  linarith only [h,projective_large_bill hn hj]

theorem projective_lag_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      if 53 ≤ Nat.log 2 (Nat.log 2 N) then
        3*lagPrice N + 3/16*referenceCells N < 4*conicFirst N N.sqrt
      else signedPressure N < (1-pressureCut N)*referenceCells N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply conic_pair_reduction
  intro N hn
  specialize h N hn
  have hs : 3 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
  suffices (conicBill N N.sqrt:ℚ) < conicFirst N N.sqrt by exact_mod_cast this
  split at h
  · linarith only [h,projective_large_bill hn ‹_›]
  linarith only [h,signed_pressure_floor hs (projective_rate_cut N)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
