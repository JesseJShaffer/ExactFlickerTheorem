import AxisStage
import AxisReach
import AxisTip
import SourceBalance
import ModerateScale
import DualInventory
import StrandFloor
import StrandHeight
import PairTrigger
import UnitProjectionRead
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t k W L U P V A : ℕ}
open LegendreTail98LargeLcmAndBlockPure Park01Legendre942
variable {c : ℕ}
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag

def sweepCredit (n t k : ℕ) : ℚ :=
  1 - sourceRate n t - 64/(15*k) - 1/100000 - 1/6000

theorem sweep_contact_reserve (hn : 32768 ≤ n) (hk : 1 ≤ k) (ht : t ∈ freshGaps n 2)
    (hw : axisRoom n k) (hc : c ∈ Icc 1 (scanY n 2)) :
    sweepCredit n t k * uniformSupply n c + 3*(genPrimorial n:ℚ)/(2*((n:ℚ)+2)^3)
      ≤ -(sourceSum n t:ℚ) / totalG (cap2SetSelbergSupport n c) idQ := by
  have hg := totalG_pos (cap2Set_quadSupport n c (mem_Icc.mp hc).1)
  have hs := div_le_div_of_nonneg_right (source_sweep hn hk hw ht) hg.le
  rw [mul_comm (2*((genPrimorial n).totient:ℚ)) _,mul_div_assoc] at hs
  have hq : 0 ≤ uniformSupply n c := div_nonneg (by positivity) hg.le
  have hm := mul_le_mul_of_nonneg_right (tip_small_loss hn) hq
  have ha := moderate_scale hn hc
  unfold sweepCredit
  unfold uniformSupply at hm ha ⊢
  linarith only [hs,hm,ha]

theorem sweep_price_necessary (hn : 32768 ≤ n) (hk : 1 ≤ k) (hw : axisRoom n k)
    (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, dualTrough n t ∧
      ∀ c ∈ Icc 1 (scanY n 2),
        sweepCredit n t k * uniformSupply n c + unusedProjection n t c + strandRebate n t c ≤
          quietProjection n t c + pairExcess n t c := by
  obtain ⟨t,ht,hm,h⟩ := forced_pair_excess (show 256 ≤ n by linarith) hf
  refine ⟨t,ht,hm,fun c hc => ?_⟩
  have h0 := h c hc
  have hh : rootFactor n = 2 := by rw [rootFactor,ite_eq_left hn]
  rw [strandRoom,hh,Nat.cast_ofNat] at h0
  have h1 : 3*2*(genPrimorial n:ℚ)/(4*((n:ℚ)+2)^3) =
      3*(genPrimorial n:ℚ)/(2*((n:ℚ)+2)^3) := by field_simp; ring
  linarith only [h0,h1,sweep_contact_reserve hn hk ht hw hc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
