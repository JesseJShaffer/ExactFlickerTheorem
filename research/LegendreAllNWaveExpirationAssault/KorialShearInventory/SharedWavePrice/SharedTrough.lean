import WaveScanScale
import SignedPrice
import StruckCofactors
import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhM6Split
import Goldbach.Research.JhObstruction.JhM6Trough
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhOwners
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
variable {n t c m : ℕ}
open LegendreM7

def sharedSupply (n t : ℕ) :=
  headSupply (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2)

def sharedBill (n t : ℕ) :=
  splitBill (genPrimorial n) t 2 (genPrimeAt (n+1)) (scanCut n 2) (scanY n 2)

theorem shared_supply_split (ht : t ∈ freshGaps n 2) :
    sharedSupply n t + spill4 n 2 t = blockPure (genPrimorial n) t 2 + sharedBill n t := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  rw [spill4,shield_spill_exact]
  exact split_balance (generatedStage_invariant n).2.2.1.symm hl (scan_cube hu) (wave_head_le_cut n)

theorem shared_trough_iff (ht : t ∈ freshGaps n 2) :
    dualTrough n t ↔ marginTrough (freshGaps n 2) (sharedSupply n) (sharedBill n) t := by
  have h := shared_supply_split ht
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro i hi e
      linarith only [hl i hi e, h, shared_supply_split hi]
    · intro hi
      linarith only [hr hi,h,shared_supply_split hi]
  · rintro ⟨hl,hr⟩
    constructor
    · intro i hi e
      linarith only [hl i hi e, h,shared_supply_split hi]
    · intro hi
      linarith only [hr hi,h,shared_supply_split hi]

/-- The equivalence retains the exact cutoff choice and every endpoint tie. -/
theorem signed_price_floor_iff (hn : 2 ≤ n) :
    Tail99BlockPureFloor n ↔
      ∀ t ∈ freshGaps n 2, marginTrough (freshGaps n 2) (sharedSupply n) (sharedBill n) t →
        ∃ c ∈ Icc 1 (scanY n 2), (sharedBill n t:ℚ) + struckMass n t c +
          priceAdjustment n t (cap2SetSelbergSupport n c) < sharedSupply n t := by
  unfold Tail99BlockPureFloor
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [shared_trough_iff ht]
  refine forall_congr' fun _ => exists_congr fun c => and_congr_right fun hc => ?_
  dsimp only
  have h0 := blockPure_add_composites_eq_two_totient (genPrimorial_two_le n)
    (mem_Icc.mp (mem_filter.mp ht).1).1
  have h := shared_supply_split ht
  have h1 := shared_cost_exact hn ht (mem_Icc.mp hc).1
  dsimp only at h1
  rw [← h0,Nat.cast_add,h1,add_lt_add_iff_right]
  have hq := congrArg (Nat.cast (R := ℚ)) h
  push_cast at hq
  constructor <;> intro ha <;> linarith only [ha,hq]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
