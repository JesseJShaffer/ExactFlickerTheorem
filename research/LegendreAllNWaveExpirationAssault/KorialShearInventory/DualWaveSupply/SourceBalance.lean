import DualFloor
import DualInventory
import SourceWindow
import UnitProjectionRead
import UnitProjectionBound
import SignedPrice
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t c : ℕ}

def sourceRate (n t : ℕ) : ℚ := ∑ p ∈ windowLabels n t, 1/(p:ℚ)

noncomputable def sourceDrift (n t c : ℕ) : ℚ :=
  (∑ p ∈ windowLabels n t, unitRemainder n t c p) - unitRemainder n t c 1

theorem window_projection (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    sourceProjection n t c = uniformSupply n c * sourceRate n t +
      ∑ p ∈ windowLabels n t, unitRemainder n t c p := by
  rw [window_column_sum ht,sourceRate,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [unit_column_value (mem_Icc.mp (mem_filter.mp ht).1).1 hc (window_clear hn hp c),mul_one_div]

theorem window_balance (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hc : 1 ≤ c) :
    unitProjection n t c - sourceProjection n t c =
      uniformSupply n c * (1-sourceRate n t) - sourceDrift n t c := by
  have hr : ClearLabel n c 1 := ⟨Nat.one_pos,Nat.coprime_one_left _,fun _ _ => Nat.coprime_one_left _⟩
  have he : unitProjection n t c = unitColumn n t c 1 := by simp [unitProjection,unitColumn]
  rw [he,unit_column_value (mem_Icc.mp (mem_filter.mp ht).1).1 hc hr,Nat.cast_one,div_one,
    window_projection hn ht hc, sourceDrift]
  ring

noncomputable def pressure (n t c : ℕ) : ℚ :=
  sourceDrift n t c + quietProjection n t c +
    priceAdjustment n t (cap2SetSelbergSupport n c) - unusedProjection n t c

theorem source_floor_iff (hn : 3 ≤ n) :
    Tail99BlockPureFloor n ↔
      ∀ t ∈ freshGaps n 2, dualTrough n t →
        ∃ c ∈ Icc 1 (scanY n 2), pressure n t c < uniformSupply n c * (1-sourceRate n t) := by
  rw [dual_floor_iff hn]
  refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun _ =>
    exists_congr fun c => and_congr_right fun hc => ?_
  have h := window_balance hn ht (mem_Icc.mp hc).1
  unfold pressure
  constructor <;> intro e <;> linarith only [h,e]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
