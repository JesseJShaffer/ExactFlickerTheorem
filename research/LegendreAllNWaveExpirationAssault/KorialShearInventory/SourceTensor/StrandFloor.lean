import SignedPolarity
import SignedPrice
import SwitchedPrice
import DualFloor
import DualInventory
import PairPrice
import StrandHeight
import PairTrigger
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open Park01Legendre942

noncomputable def strandRebate (n t c : ℕ) : ℚ :=
  let D := cap2SetSelbergSupport n c
  2*negativeModes n t D - priceAdjustment n t D

theorem strand_rebate_nonneg (n t c : ℕ) : 0 ≤ strandRebate n t c :=
  sub_nonneg.mpr (min_le_of_right_le (min_le_left _ _))

noncomputable def strandRoom (n t c : ℕ) : ℚ :=
  -(sourceSum n t:ℚ) / totalG (cap2SetSelbergSupport n c) idQ +
    unusedProjection n t c - quietProjection n t c + strandRebate n t c

theorem strand_floor_iff (hn : 3 ≤ n) :
    Tail99BlockPureFloor n ↔
      ∀ t ∈ freshGaps n 2, dualTrough n t →
        ∃ c ∈ Icc 1 (scanY n 2), priceStrands n t c < strandRoom n t c := by
  rw [dual_floor_iff hn]
  refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun _ =>
    exists_congr fun c => and_congr_right fun hc => ?_
  have he := price_combined hn ht (mem_Icc.mp hc).1
  dsimp only at he
  unfold strandRoom strandRebate
  dsimp only
  rw [neg_div]
  constructor <;> intro h <;> linarith only [he,h]

theorem forced_pair_excess (hn : 256 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2), strandRoom n t c ≤
        3 * rootFactor n * (genPrimorial n : ℚ) /
          (4*((n:ℚ)+2)^3) + pairExcess n t c := by
  rw [strand_floor_iff (show 3 ≤ n by linarith)] at hf
  push Not at hf
  obtain ⟨t,ht,hm,h⟩ := hf
  exact ⟨t,ht,hm,fun c hc => (h c hc).trans (pair_price_cap hn ht hc)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
