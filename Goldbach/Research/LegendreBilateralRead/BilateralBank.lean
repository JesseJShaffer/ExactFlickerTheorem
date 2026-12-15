import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open Topologies.Domains.ExactExponentDomains_PrimeEx
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge

theorem lower_power_read (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) :
    shellBank N x = ∏ p ∈ placedDigits N x b (gridRoot N), p ^ vpNat p x := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hs : (primeDivisorSupport x).filter (· ≤ gridRoot N) =
      placedDigits N x b (gridRoot N) := by
    ext p
    rw [mem_filter,mem_primeDivisorSupport_iff h0]
    constructor
    · rintro ⟨⟨pp,hd⟩,hz⟩
      exact (placed_digit_iff hx).mpr ⟨above_bank_iff.mp hr _ pp hd,hz,hd⟩
    intro hp
    exact ⟨⟨placed_below_cube hx hr hb le_rfl h1 le_rfl hp,
      ((placed_digit_iff hx).mp hp).2.2⟩,((placed_digit_iff hx).mp hp).2.1⟩
  change bankPart (gridRoot N) x = _
  rw [bankPart,hs]
  refine prod_congr rfl fun p hp => ?_
  rw [shadow_depth_eq_primeEX (placed_below_cube hx hr hb le_rfl h1 le_rfl hp) h0]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
