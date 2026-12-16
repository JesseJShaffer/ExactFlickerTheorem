import Goldbach.Research.LegendreOppositeRails.OppositeReturn
import Goldbach.Research.LegendreConicPairs.ConicProduct
import Goldbach.Research.LegendreConicPairs.ParentSigns
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x : ℕ}

def oppositeMass (N : ℕ) := ∑ x ∈ conicScreen N N.sqrt, (oppositeMarks x).card

/-- A missing cell costs an opposite arm. Only primes and cubes can have
a single cell after the head. -/
theorem opposite_point (hx : x ∈ conicScreen N N.sqrt) :
    2 ≤ (fullCells N x).card + (if x.Prime then 1 else 0) +
      2*(oppositeMarks x).card + (if cubeFlag x then 1 else 0) := by
  by_cases hz : oppositeMarks x = ∅
  · have hr := (mem_filter.mp hx).1
    have ha := (short_acceptance hr).mpr hz
    have he := full_copies hr
    rw [signedCopies,ite_eq_left ha] at he
    have hp : 0 < 2^x.primeFactors.card := pow_pos Nat.two_pos _
    by_cases hu : 2 ≤ x.primeFactors.card
    · have hi := Nat.pow_le_pow_right (n:=2) Nat.two_pos hu
      linarith only [he,hi,Nat.zero_le (if x.Prime then 1 else 0),
        Nat.zero_le (2*(oppositeMarks x).card),Nat.zero_le (if cubeFlag x then 1 else 0)]
    have h1 : x.primeFactors.card = 1 := by
      have h2 := (shell_bounds (mem_filter.mp hr).1).1
      have hl : 0 < x.primeFactors.card := card_pos.mpr
        ⟨x.minFac,Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by linarith),Nat.minFac_dvd x,by linarith⟩⟩
      linarith
    by_cases h : x.Prime
    · rw [ite_eq_left h]
      linarith only [he,hp,Nat.zero_le (2*(oppositeMarks x).card),
        Nat.zero_le (if cubeFlag x then 1 else 0)]
    rw [ite_eq_left (lone_power hx h1 h),ite_eq_right h]
    linarith only [he,hp,Nat.zero_le (2*(oppositeMarks x).card)]
  have hh : 0 < (oppositeMarks x).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  exact (show 2 ≤ 2*(oppositeMarks x).card by linarith).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

/-- Sum once over the physical addresses. A single unit pays for the
only possible prime cube anywhere in the open square shell. -/
theorem opposite_balance (N : ℕ) :
    2*(conicScreen N N.sqrt).card ≤ conicFirst N N.sqrt +
      ((shellSet N).filter Nat.Prime).card + 2*oppositeMass N + 1 := by
  have h := sum_le_sum fun _ hx => opposite_point (N:=N) hx
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←sum_filter,mul_one] at h
  have sub : conicScreen N N.sqrt ⊆ shellSet N :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  rw [mul_comm _ 2] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_left (card_le_card (filter_subset_filter Nat.Prime sub)) _) _)
    ((card_le_card (filter_subset_filter cubeFlag sub)).trans (card_primeCubes_in_shell_le_one N)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
