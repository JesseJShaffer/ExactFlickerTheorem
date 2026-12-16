import AnalyticInnerRate
import ContactSplit
import ContactRounding
import DualInventory
import StrandFloor
import StrandHeight
import PairTrigger
import UnitProjectionRead
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
open Park01Legendre942

/-- Includes both unit waves with their physical clips. -/
theorem unconditional_contact_cut (hn : 32768 ≤ n) (ht : t ∈ freshGaps n 2) :
    (∑ p ∈ innerLabels n t, (contactCard n t p : ℚ)) ≤
      (347/500)*(2*((genPrimorial n).totient:ℚ)) :=
  inner_contacts_paid hn ht (inner_rate_ceiling hn)

/-- Any failure forces the same trough to pay the remaining contact and
    unequal-pair charge at every permitted cut, including the full head. -/
theorem outer_pressure_necessary (hn : 32768 ≤ n) (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2),
        (153/500) * uniformSupply n c + unusedProjection n t c + strandRebate n t c ≤
          (outerContacts n t:ℚ) / totalG (cap2SetSelbergSupport n c) idQ +
          quietProjection n t c + pairExcess n t c +
          3*(genPrimorial n:ℚ)/(2*((n:ℚ)+2)^3) := by
  obtain ⟨t,ht,hm,h⟩ := forced_pair_excess (show 256 ≤ n by linarith) hf
  refine ⟨t,ht,hm,fun c hc => ?_⟩
  have h0 := h c hc
  have hh : rootFactor n = 2 := by rw [rootFactor,ite_eq_left hn]
  rw [strandRoom,hh,Nat.cast_ofNat] at h0
  have hg := totalG_pos (cap2Set_quadSupport n c (mem_Icc.mp hc).1)
  have hs := div_le_div_of_nonneg_right (outer_contacts_only hn ht (inner_rate_ceiling hn)) hg.le
  rw [sub_div,mul_div_assoc] at hs
  rw [uniformSupply]
  have h1 : 3*2*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) =
      3*(genPrimorial n:ℚ)/(2*((n:ℚ)+2)^3) := by field_simp; ring
  linarith only [hs,h0,h1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
