import ClockPayment
import WaveScanScale
import SharedTrough
import SignedPrice
import StruckCofactors
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Trough
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.BlockPureConservationAndKuramaCapstone
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open GoldbachO1GreedyDualOffDiag LegendreTail98LargeLcmAndBlockPure LegendreQuadMajorantAndSqfreeDepth
variable {n t a K : ℕ}

/-- A single trough must defeat all price cuts. At the full cut it must also
    defeat every choice of the covered marks, including simultaneous choices
    at different strike counts. -/
theorem clock_shortfall (ha : 1 ≤ a) (hk : 1 ≤ K) (hn : (48*(a*K^2))^3 ≤ n)
    (hf : ¬ Tail99BlockPureFloor n) :
    ∃ t ∈ freshGaps n 2, marginTrough (freshGaps n 2) (sharedSupply n) (sharedBill n) t ∧
      ∀ S ⊆ struckRows n t, (∀ v ∈ S, ClockCovered n K v.2.2) →
        let y := scanY n 2
        let D := cap2SetSelbergSupport n y
        (sharedSupply n t:ℚ) - sharedBill n t - priceAdjustment n t D -
          ∑ v ∈ struckRows n t \ S, (scanWeight D (best D idQ) v.2.2)^2 ≤
            (genPrimorial n:ℚ)/(a*harmonicQ y) := by
  have hv : 1 ≤ a*K^2 := Nat.mul_pos ha (Nat.pow_pos hk)
  have h3 : 3 ≤ n := le_trans (by norm_num : 3 ≤ (48*1)^3)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) 3).trans hn)
  have hm := mt (signed_price_floor_iff (by linarith : 2 ≤ n)).mpr hf
  push Not at hm
  obtain ⟨t,ht,hm,hp⟩ := hm
  refine ⟨t,ht,hm,?_⟩
  intro S hS he y D
  have hc : y ∈ Icc 1 (scanY n 2) := mem_Icc.mpr
    ⟨(genPrimeAt_prime _).one_le.trans (wave_next_head h3),le_rfl⟩
  have hh := hp y hc
  have hd := clock_covered_decay ha hk hn ht (hS.trans (filter_subset _ _)) he
  have hu := sum_sdiff hS (f := fun v => (scanWeight D (best D idQ) v.2.2)^2)
  change (∑ v ∈ struckRows n t \ S, (scanWeight D (best D idQ) v.2.2)^2) +
    (∑ v ∈ S, (scanWeight D (best D idQ) v.2.2)^2) = struckMass n t y at hu
  linarith only [hh,hd,hu]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
