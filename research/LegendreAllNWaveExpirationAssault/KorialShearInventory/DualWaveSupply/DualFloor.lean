import DualInventory
import SupplyScale
import UnitProjectionBound
import UnitProjectionRead
import SignedPrice
import StruckCofactors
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

/-- No change to the set of starts, the trough ties or the choice of cut. -/
theorem dual_floor_iff (hn : 3 ≤ n) :
    Tail99BlockPureFloor n ↔
      ∀ t ∈ freshGaps n 2, dualTrough n t →
        ∃ c ∈ Icc 1 (scanY n 2), sourceProjection n t c + quietProjection n t c +
          priceAdjustment n t (cap2SetSelbergSupport n c) <
            unitProjection n t c + unusedProjection n t c := by
  unfold Tail99BlockPureFloor
  refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun _ =>
    exists_congr fun c => and_congr_right fun hc => ?_
  dsimp only
  have h0 := blockPure_add_composites_eq_two_totient (genPrimorial_two_le n)
    (mem_Icc.mp (mem_filter.mp ht).1).1
  have hn' : 2 ≤ n := by linarith
  have he := shared_cost_exact hn' ht (mem_Icc.mp hc).1
  have hp := projection_spill_struck hn' ht (mem_Icc.mp hc).1
  have hd := dual_inventory hn ht hc
  dsimp only at he hp hd
  rw [← h0,Nat.cast_add,add_lt_add_iff_right,he]
  constructor <;> intro h <;> linarith only [hp,hd,h]

theorem dual_supply_error (hn : 32768 ≤ n) (ht : 1 ≤ t) (hc : c ∈ Icc 1 (scanY n 2)) :
    |unitProjection n t c - uniformSupply n c| ≤
      (genPrimorial n:ℚ) / ((n:ℚ)+2)^3 := by
  refine (unit_supply_bound n ht (mem_Icc.mp hc).1).trans ?_
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast unit_scale_bound hn (mem_Icc.mp hc).2

/-- A single failing trough would have to defeat every allowed cut. -/
theorem dual_pressure_necessary (hn : 32768 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2), uniformSupply n c + unusedProjection n t c ≤
        sourceProjection n t c + quietProjection n t c +
          priceAdjustment n t (cap2SetSelbergSupport n c) + (genPrimorial n:ℚ) / ((n:ℚ)+2)^3 := by
  rw [dual_floor_iff (show 3 ≤ n by linarith)] at hf
  push Not at hf
  obtain ⟨t,ht,hm,h⟩ := hf
  refine ⟨t,ht,hm,fun c hc => ?_⟩
  have hs := (abs_le.mp (dual_supply_error hn (mem_Icc.mp (mem_filter.mp ht).1).1 hc)).1
  linarith only [hs, h c hc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
