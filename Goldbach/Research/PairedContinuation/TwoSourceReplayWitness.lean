import Goldbach.Research.PairedContinuation.TwoSourceReplay
import Mathlib.Tactic.Primality

/-! Independent Lucas witnesses for the five pairs on the tested 64-copy strand. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay

open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omegaQuarterTurnRotor bigOmega5UP)
open Operations.OMC.NativeOmegaV4_OSPBridge (rotor_p2_and_sqa_eq_neg_one_real_vs_depth4)

/-- Four successive copies can all be blocked. The next clears the two clocks
    and has a reflected prime square, which the V4 rotor absorbs. -/
theorem four_copy_boundary :
    clearCopies 842 289 6 4 {5,7} = Finset.empty /\
    Membership.mem (clearCopies 842 289 6 5 {5,7}) 4 /\
    (omegaQuarterTurnRotor (bigOmega5UP (842-address 289 6 4))).im = 0 := by
  constructor
  . apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have small := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
    interval_cases j <;> norm_num [clearCopies,strikes,phases,address] at hj
  . constructor
    . norm_num [clearCopies,strikes,phases,address]
    . have square := (rotor_p2_and_sqa_eq_neg_one_real_vs_depth4
        (p := 23) (q := 23) (by norm_num) (by norm_num)).2.2.1
      change (omegaQuarterTurnRotor (bigOmega5UP (23*23))).im = 0
      rw [square]

/-- The five indicated copies are distinct FTDM pairs, each wholly within the
    open square shell at one million. The proof works at every positive FTDM width. -/
theorem five_pairs_in_million_shell {A : Nat} (posA : 0 < A) :
    5 <= ((Finset.range 64).filter (fun j =>
      let a := address 1000000998091 30 j
      1000000^2 < a /\ 2000002000002-a < 1000001^2 /\
        Membership.mem (frameWinners A 2000002000002) a)).card := by
  let rows : Finset Nat := {16,44,45,56,60}
  have count : rows.card=5 := by norm_num [rows,Finset.card_insert_of_notMem]
  rw [<- count]
  apply Finset.card_le_card
  intro j member
  simp only [rows,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine Finset.mem_filter.mpr (And.intro (by norm_num) (And.intro (by norm_num [address])
      (And.intro (by norm_num [address]) ((mem_frameWinners posA).mpr
        (And.intro (by constructor <;> norm_num [address]) (And.intro ?_ ?_))))))
  all_goals
    dsimp only [address]
    primality (cert := .witnesses [
      .lucas {root := 2, primeFactors := [2,3,5,7,2633,1808549]},
      .lucas {root := 3, primeFactors := [2,7,47]},
      .lucas {root := 2, primeFactors := [2,7,64591]},
      .lucas {root := 3, primeFactors := [2,3,5,2153]},
      .lucas {root := 3, primeFactors := [2,269]},
      .lucas {root := 19, primeFactors := [2,5,23,1009,4309049]},
      .lucas {root := 3, primeFactors := [2,19,28349]},
      .lucas {root := 2, primeFactors := [2,19,373]},
      .lucas {root := 2, primeFactors := [2,3,5,7,4761909521]},
      .lucas {root := 3, primeFactors := [2,5,1091,54559]},
      .lucas {root := 2, primeFactors := [2,5,109]},
      .lucas {root := 3, primeFactors := [2,3,7,433]},
      .lucas {root := 13, primeFactors := [2,5,17,19,37,373,22433]},
      .lucas {root := 3, primeFactors := [2,701]},
      .lucas {root := 7, primeFactors := [2,3,5,1388890277]},
      .lucas {root := 2, primeFactors := [2,17,3527,5791]},
      .lucas {root := 5, primeFactors := [2,41,43]},
      .lucas {root := 6, primeFactors := [2,3,5,193]},
      .lucas {root := 3, primeFactors := [2,5,31957,391151]},
      .lucas {root := 2, primeFactors := [2,3,2663]},
      .lucas {root := 5, primeFactors := [2,11]},
      .lucas {root := 13, primeFactors := [2,5,7823]},
      .lucas {root := 5, primeFactors := [2,3911]},
      .lucas {root := 13, primeFactors := [2,5,17,23]},
      .lucas {root := 3, primeFactors := [2,3,5,33333366659]},
      .lucas {root := 2, primeFactors := [2,17,127,7719631]},
      .lucas {root := 3, primeFactors := [2,3,5,257321]},
      .lucas {root := 3, primeFactors := [2,5,7,919]},
      .lucas {root := 7, primeFactors := [2,5,71,251,1259,4457]},
      .lucas {root := 2, primeFactors := [2,17,37]},
      .lucas {root := 3, primeFactors := [2,557]},
      .lucas {root := 10, primeFactors := [2,3,5,41,271,333337]},
      .lucas {root := 5, primeFactors := [2,3,17,19,43]},
      .lucas {root := 11, primeFactors := [2,5,7,14285728573]},
      .lucas {root := 5, primeFactors := [2,3,479,2485339]},
      .lucas {root := 2, primeFactors := [2,3,41,10103]},
      .lucas {root := 5, primeFactors := [2,5051]},
      .lucas {root := 2, primeFactors := [2,5,101]}])

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwoSourceReplay
