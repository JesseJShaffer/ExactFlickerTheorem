import AnalyticWindowRate
import ExcessPressure
import AxisStage
import AxisReach
import DualInventory
import StrandFloor
import PairTrigger
import UnitProjectionRead
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FirstWave
variable {n t k W L U P V A : ℕ}
open LegendreTail98LargeLcmAndBlockPure Park01Legendre942
variable {c : ℕ}

theorem uniform_sweep_credit (hn : 32768 ≤ n) (ht : t ∈ freshGaps n 2) :
    171/1000 ≤ sweepCredit n t 256 := by
  have h := source_rate_upper (by linarith) ht
  have h6 : 6/(n:ℚ) ≤ 1/1000 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by linarith : 0 < n)) (by norm_num)]
    linarith only [show (32768:ℚ) ≤ n by exact_mod_cast hn]
  unfold sweepCredit
  norm_num
  linarith only [h,h6]

theorem late_excess_necessary (hn : 32768 ≤ n) (hs : axisRoom n 256)
    (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2),
        (171/1000) * uniformSupply n c + unusedProjection n t c + strandRebate n t c ≤
          quietProjection n t c + pairExcess n t c := by
  obtain ⟨t,ht,hm,h⟩ := sweep_price_necessary hn (by norm_num) hs hf
  refine ⟨t,ht,hm,fun c hc => le_trans ?_ (h c hc)⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (uniform_sweep_credit hn ht)
    (supply_main_pos n (mem_Icc.mp hc).1).le) le_rfl) le_rfl

theorem eventual_excess_necessary (hn : max 32768 (axisLaunch 256) ≤ n)
    (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2),
        (171/1000) * uniformSupply n c + unusedProjection n t c + strandRebate n t c ≤
          quietProjection n t c + pairExcess n t c :=
  late_excess_necessary (le_trans (le_max_left _ _) hn)
    (axis_fits (le_trans (le_max_right _ _) hn)) hf

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
