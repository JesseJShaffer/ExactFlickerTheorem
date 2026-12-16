import AnalyticBundleToll
import AnalyticSparseLoss
import AnalyticLagReceiver
import AnalyticPressure
import KorialBalance
import KorialChart
import KorialRefund
import BundlePrice
import BundleGram
import LagTranspose
import DirectedEnergy
import SparsePrice
import ChartCharacters
import ChartContacts
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open CubicRSCTrapezoidGrammar

/-- The two lowest moments alone suffice for the quarter-population test
when the indicated contact inequality holds. -/
theorem bundle_pair_test {N b : ℕ} (hn : N < (b+1)^3)
    (h : 20*bundleMoment N b 1 + 10 < 15*(bundleRows N b).card + 8*bundleMoment N b 2) :
    ((bundleRows N b).card:ℚ)/2 < 2*(bundleValue N b:ℚ)-1 := by
  rw [bundle_value_eq hn,Int.cast_natCast]
  have he : (bundleRows N b).card + 2 < 4*(bundleClear N b).card :=
    by linarith only [h,two_moment_floor hn]
  have hc : ((bundleRows N b).card:ℚ) + 2 < 4*(bundleClear N b).card := by exact_mod_cast he
  linarith only [hc]

/-- Every branch uses the same signed bundle value. Below the large
onset the full contact excess is retained without a free error allowance. -/
theorem korial_shell_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      let b := icbrtNat N
      let M := ((bundleRows N b).card:ℚ)
      let g := 2*(bundleValue N b:ℚ)-1
      if 53 ≤ Nat.log 2 (Nat.log 2 N) then
        (4*(∑ t ∈ chartLabels, denseExcess N t) + M/15 < g) ∨
        (3*commonPrice N + M/5 < 4*g) ∨
        (12*directedEnergy N + 2*M/15 < g) ∨
        (M/2 < g ∧ 2*directedEnergy N ≤ 5*denseToll N)
      else pressureCut N ≤ 1 ∧
        (∑ t ∈ chartLabels, chartExcess N t) < (1-pressureCut N)*g) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  by_cases hc : 30 ≤ N
  · specialize h N hc
    dsimp only at h
    rw [bundle_value_eq (icbrtNat_spec N).2,Int.cast_natCast] at h
    obtain ⟨hb,hs⟩ := bundle_heads hc
    have hr := projective_rate_cut N
    have hp : 0 < (((shellSet N).filter Nat.Prime).card:ℚ) := by
      split at h
      · rename_i hj
        rw [pressureCut,ite_eq_left (sparse_analytic_onset (by linarith) hj)] at hr
        have ht := bundle_pays_toll hc hj
        obtain ⟨hs',hl,he⟩ := bundle_three_prices hb hs hr ht
        rcases h with h|h|h|⟨hf,hu⟩
        · linarith only [hs',h]
        · linarith only [hl,h]
        · linarith only [he,h]
        linarith only [hf,bundle_fano_price hb hs hr ht hu]
      have ho := bundle_signed_price hb hs hr h.1
      by_contra! hz
      linarith only [ho,h.2,mul_nonpos_of_nonneg_of_nonpos
        (by linarith only [h.1] : 0 ≤ 2-pressureCut N) hz]
    obtain ⟨p,hp⟩ := card_pos.mp (by exact_mod_cast hp : 0 < ((shellSet N).filter Nat.Prime).card)
    obtain ⟨hi,he⟩ := mem_filter.mp hp
    exact ⟨p,he,(mem_Ioc.mp hi).1,by nlinarith [(mem_Ioc.mp hi).2]⟩
  exact FirstWave.first_thirty_shells hn (lt_of_not_ge hc)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
