import SurfaceSources
import SurfaceMultiplicity
import SurfaceTransport
import WaveTensor
import WaveTensorPrice
import WaveTensorScale
import WaveAddressPairs
import WaveGridSplit
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}

def sourceDigit (n x : ℕ) : ℤ := ((afterBank n x).card:ℤ)-1

def switchedDigit (n t x : ℕ) (active : Bool) : ℤ :=
  sourceDigit n x - if active then 2*((surfaceAt n t x).card:ℤ) else 0

def sourceSum (n t : ℕ) : ℤ :=
  ∑ x ∈ board (genPrimorial n) t 2, sourceDigit n x

def strandSum (n t m : ℕ) (active : Bool) : ℤ :=
  ∑ x ∈ board (genPrimorial n) t 2, switchedDigit n t x active * waveInteraction m x

/-- Subtracting twice the marked part only moves a nonnegative digit
    within the interval between that digit and its opposite. -/
theorem switch_contraction (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (x : ℕ) (active : Bool) : |switchedDigit n t x active| ≤ |sourceDigit n x| := by
  cases active
  · simp [switchedDigit]
  have hm := surface_excess hn ht x
  by_cases he : (afterBank n x).card = 0
  · have hz : (surfaceAt n t x).card = 0 := Nat.eq_zero_of_le_zero (by simpa [he] using hm)
    simp [switchedDigit,hz]
  have hp : 1 ≤ (afterBank n x).card := Nat.pos_of_ne_zero he
  have hl : ((surfaceAt n t x).card:ℤ) ≤ sourceDigit n x := by
    rw [sourceDigit,← Int.natCast_one,← Int.natCast_sub hp]
    exact_mod_cast hm
  have h0 : 0 ≤ ((surfaceAt n t x).card:ℤ) := Int.natCast_nonneg _
  simp only [switchedDigit,ite_true]
  rw [abs_le,abs_of_nonneg (h0.trans hl)]
  constructor <;> linarith only [hl,h0]

theorem singleton_no_strand (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (he : (afterBank n x).card = 1) (active : Bool) : switchedDigit n t x active = 0 := by
  have h := switch_contraction hn ht x active
  simp [sourceDigit,he] at h
  exact h

theorem strand_one (n t : ℕ) (active : Bool) : strandSum n t 1 active = 0 := by
  simp [strandSum,waveInteraction]

/-- Every surface mark is carried to its physical address. -/
theorem strand_turn (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (m : ℕ) :
    strandSum n t m true + 2*waveTensorRead n t (waveExactRadius n) m =
      strandSum n t m false := by
  have ha : waveTensorRead n t (waveExactRadius n) m =
      ∑ x ∈ board (genPrimorial n) t 2,
        ((surfaceAt n t x).card:ℤ)*waveInteraction m x := by
    rw [waveTensorRead,(wave_grid_exact hn ht (wave_exact_radius_bound n)).2,
        ← sum_fiberwise_of_maps_to (surface_onto_board hn ht)]
    refine sum_congr rfl fun x _ => ?_
    trans ∑ _v ∈ surfaceAt n t x, waveInteraction m x
    · refine sum_congr rfl fun v hv => ?_
      exact congrArg (waveInteraction m) (mem_filter.mp hv).2
    rw [sum_const,nsmul_eq_mul]
  rw [ha,strandSum,strandSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [switchedDigit,ite_true,Bool.false_eq_true,ite_false]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
