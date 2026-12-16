import Goldbach.Research.LegendreKorialShear.LiftedSupply
import Goldbach.Research.LegendreKorialShear.PhaseSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b t x : ℕ}

/-- Keep the physical screen fixed while extending the signed columns. -/
def bandRead (N b t : ℕ) : ℤ :=
  ∑ x ∈ headRows N b, (1-((lowerBand t x).card:ℤ))*upperSign N x

theorem band_read_supply (N b : ℕ) : bandRead N b N.sqrt = liftedSupply N b := rfl

theorem band_read_terminal (hb : N < (b+1)^3) :
    bandRead N b (gridRoot N) +
      ∑ x ∈ headRows N b, (missedLowerRepeats (gridRoot N) x:ℤ) =
      (((headRows N b).filter Nat.Prime).card:ℤ) := by
  rw [bandRead,←sum_add_distrib,←sum_boole]
  apply sum_congr rfl
  intro x hx
  obtain ⟨ht,hr⟩ := mem_filter.mp hx
  have he := congrArg (fun i : ℕ => (i:ℤ))
    (reciprocal_band_account ht hr (paired_cube_cut hb) (icbrtNat_spec (N*N+2*N)).2)
  push_cast at he
  unfold upperSign outerBand gridRoot
  split <;> rename_i hp <;> simp only [hp, ite_true,ite_false] at he <;> linarith only [he]

theorem gap_hits (hx : x ∈ headRows N b) (ht : t ≤ N) :
    (gapPrimes b t).filter (· ∣ x) = lowerBand t x := by
  obtain ⟨ha,hr⟩ := mem_filter.mp hx
  ext p
  simp only [gapPrimes,mem_filter,mem_Ioc,lowerBand,proper_read_on_shell ha]
  exact ⟨fun h => ⟨⟨h.1.2,h.1.1.2.trans ht,h.2⟩,h.1.1.2⟩,
    fun h => ⟨⟨⟨above_bank_iff.mp hr p h.1.1 h.1.2.2,h.2⟩,h.1.1⟩,h.1.2.2⟩⟩

theorem swap_strike_sum (A S : Finset ℕ) (f : ℕ → ℤ) :
    ∑ p ∈ S, strikeMass f A p =
      ∑ x ∈ A, ((S.filter (· ∣ x)).card:ℤ) * f x := by
  simp only [strikeMass,strikeOn,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem band_read_split (b : ℕ) (ht : t ≤ N) :
    bandRead N b t +
      (∑ p ∈ gapPrimes (gridRoot N) N, strikeMass (fun _ => 1) (headRows N b) p) +
      (∑ p ∈ gapPrimes b t, strikeMass (upperSign N) (headRows N b) p) =
      ((headRows N b).card:ℤ) := by
  rw [swap_strike_sum,swap_strike_sum,bandRead,←sum_add_distrib,←sum_add_distrib]
  refine (sum_congr (g:=fun _ => (1:ℤ)) rfl (fun x hx => ?_)).trans (by simp)
  rw [gap_hits hx ht, read_upper_band hx,upperSign]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
