import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.PairSources
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalTurnover.TurnTiles
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar ExactSpecies.FourRailPrimeSpecies
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
variable {N x p u : ℕ}

def conicTile (N p : ℕ) := (reciprocalTile N 6 p).filter (isZRough N.sqrt)

theorem conic_tile_read (hp : p ∈ gapPrimes N.sqrt N) :
    u ∈ conicTile N p ↔ p*u ∈ conicScreen N N.sqrt := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  have hs : isZRough N.sqrt p := by
    intro q hq hd
    obtain ⟨h,ht⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq ht hpr).mp hd
    exact (mem_Ioc.mp hi).1.not_ge (he ▸ (mem_Icc.mp h).2)
  rw [conicTile,mem_filter,tile_read hpr.pos,conicScreen,mem_filter,bilateral_read,
    and_iff_right hs,railRows,mem_filter]
  exact and_congr_left fun _ => and_congr_right fun _ =>
    ⟨fun h => rough_purePk_mod12_rail_determined_by_factors (Nat.coprime_mul_iff_left.mpr h),
     fun h => Nat.coprime_mul_iff_left.mp (rail_six_unit h)⟩

theorem conic_sources (hx : x ∈ conicScreen N N.sqrt) :
    actualProperSources x = (gapPrimes N.sqrt N).filter (· ∣ x) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp hx
  ext p
  rw [proper_read_on_shell (mem_filter.mp hr).1,mem_filter,gapPrimes,mem_filter,mem_Ioc]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨⟨⟨lt_of_not_ge fun h =>
    hs p (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.two_le,h⟩,h1⟩) h3,h2⟩,h1⟩,h3⟩,
    fun ⟨⟨⟨_,h2⟩,h1⟩,h3⟩ => ⟨h1,h2,h3⟩⟩

theorem conic_transpose (N : ℕ) :
    conicBill N N.sqrt = ∑ p ∈ gapPrimes N.sqrt N,
      ∑ u ∈ conicTile N p, (fullCells N (p*u)).card := by
  rw [conic_source_total]
  have hs (x : ℕ) (hx : x ∈ conicScreen N N.sqrt) :
      (fullCells N x).card * (actualProperSources x).card =
      ∑ p ∈ gapPrimes N.sqrt N, if p ∣ x then (fullCells N x).card else 0 := by
    rw [conic_sources hx,←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  rw [sum_congr rfl hs,sum_comm]
  apply sum_congr rfl
  intro p hp
  have h0 := (mem_filter.mp hp).2.pos
  rw [←sum_filter]
  refine sum_bij' (fun x _ => x/p) (fun u _ => p*u) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    rwa [conic_tile_read hp,Nat.mul_div_cancel' hd]
  · exact fun u hu => mem_filter.mpr ⟨(conic_tile_read hp).mp hu,dvd_mul_right p _⟩
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ h0
  intro x hx
  rw [Nat.mul_div_cancel' (mem_filter.mp hx).2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
