import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreConicPairs.ConicProduct
import Goldbach.Research.LegendreConicPairs.PairTiles
import Goldbach.Research.LegendreConicPairs.ParentSigns
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.JhObstruction.JhMarkRelay
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PrimePulseGenerator.PrimePulseGeneratorSource
variable {N p u : ℕ}

def markedCofactors (N : ℕ) :=
  ∑ p ∈ gapPrimes N.sqrt N, ∑ u ∈ conicTile N p, signedCopies (p*u) u

def repeatedCofactors (N : ℕ) :=
  ∑ p ∈ gapPrimes N.sqrt N, ∑ u ∈ conicTile N p, bPulse p 0 u * signedCopies (p*u) u

theorem conic_repeat_pulse (hp : p ∈ gapPrimes N.sqrt N) (hu : u ∈ conicTile N p) :
    2*(fullCells N (p*u)).card + bPulse p 0 u * signedCopies (p*u) u =
      2*signedCopies (p*u) u := by
  have hpr := (mem_filter.mp hp).2
  have hx := (mem_filter.mp ((conic_tile_read hp).mp hu)).1
  have h0 : 1 ≤ 0+u := by
    have h := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
    rw [zero_add]; exact Nat.one_le_of_lt h
  rw [prime_conic_step hx hpr rfl]
  by_cases h : p ∣ u
  · rw [ite_eq_left h,(bPulse_eq_one_iff_dvd hpr.pos h0).mpr (by simpa using h)]
    ring
  rw [ite_eq_right h,(bPulse_eq_zero_iff_not_dvd hpr.pos h0).mpr (by simpa using h)]
  ring

/-- The denominator comparison and the clipped reciprocal sum are identical,
including every shared source in a prime cube or a repeated triprime. -/
theorem conic_bilinear_exact (N : ℕ) :
    2*conicBill N N.sqrt + repeatedCofactors N = 2*markedCofactors N := by
  rw [conic_transpose,repeatedCofactors,markedCofactors,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun _ hu => conic_repeat_pulse hp hu)

theorem bilateral_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      2*markedCofactors N < 2*conicFirst N N.sqrt + repeatedCofactors N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  apply conic_pair_reduction
  intro N hn
  linarith only [h N hn,conic_bilinear_exact N]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
