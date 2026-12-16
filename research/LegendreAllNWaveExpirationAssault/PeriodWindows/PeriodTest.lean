import PeriodColumns
import PeriodRank
import PeriodLadder
import KernelCut
import ScaleReturn
import FoldRays
import FoldRail
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

def cubeResponses (N : ℕ) := (smallKernelRows N).powerset.image (projectSlots N)

def tipResponse (N : ℕ) := projectSlots N (litRows N N ∩ rootSlots N)

variable {N r x : ℕ}

/-- At full depth the only possible exceptions are known root slots.
They can be read exactly without predicting any prime on the shell. -/
theorem exact_excess_slots (N : ℕ) : excessRows N N = litRows N N ∩ rootSlots N := by
  ext y
  rw [excessRows,mem_filter,mem_inter]
  apply and_congr_right
  intro hl
  have hi := (mem_filter.mp hl).1
  exact ⟨fun hn => tip_root_slots hi (amplitude_tip hl hn (shell_amplitude_le hi)),
    root_slots_sound⟩

theorem exact_slot_subtraction (hn : 1 ≤ N) :
    litRows N N \ rootSlots N = (shellSet N).filter Nat.Prime := by
  ext y
  rw [mem_sdiff,mem_filter]
  constructor
  · rintro ⟨hl,hg⟩
    refine ⟨(mem_filter.mp hl).1,?_⟩
    by_contra h
    have he : y ∈ excessRows N N := mem_filter.mpr ⟨hl,h⟩
    rw [exact_excess_slots] at he
    exact hg (mem_inter.mp he).2
  rintro ⟨hi,hp⟩
  exact ⟨mem_filter.mpr ⟨hi,by rw [prime_fold_one hi hp hn]⟩,
    fun h => root_slots_sound h hp⟩

theorem cube_response_count (hn : 30 ≤ N) :
    (cubeResponses N).card < 2^(shiftStarts N).card := by
  simpa only [cubeResponses,project_full_rank,card_powerset] using projection_deficit hn

theorem period_necessity (h : ¬FirstWave.ShellPrime N) :
    readWord N (upperWord N (gridRoot N)) ∈ cubeResponses N ∧
    readWord N (upperWord N N) = tipResponse N := by
  have hc (x : ℕ) (hx : x ∈ shellSet N) : ¬ x.Prime := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact fun hp => h ⟨x,hp,hl,by nlinarith only [hu]⟩
  rw [upper_projects,upper_projects,tipResponse,←exact_excess_slots]
  constructor
  · refine mem_image.mpr ⟨_,mem_powerset.mpr ?_,rfl⟩
    intro y hy
    have hi := (mem_filter.mp hy).1
    exact mem_filter.mpr ⟨hi,(full_fold_exception hy (hc y hi)).2.1⟩
  exact congrArg (projectSlots N) (filter_true_of_mem
    (fun y hy => hc y (mem_filter.mp hy).1)).symm

/-- Each disjunct compares integer quotient words on the original physical shell.
The comparison is an open hypothesis. A dimension count alone does not imply it. -/
theorem period_window_reduction (h : ∀ N : ℕ, 30 ≤ N →
    readWord N (upperWord N (gridRoot N)) ∉ cubeResponses N ∨
    readWord N (upperWord N N) ≠ tipResponse N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  rcases lt_or_ge N 30 with hl|hl
  · exact FirstWave.first_thirty_shells hn hl
  by_contra h0
  exact (h N hl).elim (fun ha => ha (period_necessity h0).1)
    (fun ha => ha (period_necessity h0).2)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
