import PeriodResponse
import PeriodLadder
import NewtonFold
import FoldRays
import ScaledReflection
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

def periodColumn (c m x : ℕ) := if c < m ∧ m ∣ x then 1 else 0

/-- All columns of physical modulus at most 2 floor(√N) have been removed.
No test on the factors of x enters here. -/
def upperWord (N r x : ℕ) :=
  ∑ e ∈ foldScales r, ∑ d ∈ Ioc 0 (N/e), periodColumn (2*N.sqrt) (e^2*d) x

def readWord (N : ℕ) (f : ℕ → ℕ) :=
  (shiftStarts N).filter fun x => shiftRead (periodLags N) f x % 2 = 1

def projectSlots (N : ℕ) (A : Finset ℕ) :=
  readWord N fun x => if x ∈ A then 1 else 0

variable {N x m r : ℕ}

theorem period_column_erase (hm : 0 < m) :
    shiftRead (periodLags N) (periodColumn 0 m) x % 2 =
      shiftRead (periodLags N) (periodColumn (2*N.sqrt) m) x % 2 := by
  rcases lt_or_ge (2*N.sqrt) m with h|h
  · have he : periodColumn 0 m = periodColumn (2*N.sqrt) m := by
      funext t
      simp only [periodColumn,hm,h,true_and]
    rw [he]
  have hp (c i : ℕ) : periodColumn c m (i+m) = periodColumn c m i := by
    simp only [periodColumn,Nat.dvd_add_self_right]
  rw [shift_clear hm h (hp 0),shift_clear hm h (hp (2*N.sqrt))]

theorem fold_column_eq (hx : x ∈ shellSet N) (r : ℕ) :
    foldPulse N r x = ∑ e ∈ foldScales r, ∑ d ∈ Ioc 0 (N/e), periodColumn 0 (e^2*d) x := by
  refine sum_congr rfl fun e he => ?_
  have hp := (mem_Icc.mp (mem_filter.mp he).1).1
  simp only [periodColumn,sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext d
  rw [scaled_marks_iff hx hp,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,Nat.mul_pos (pow_pos hp _) h.1,h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem word_local {f g : ℕ → ℕ} (h : ∀ y ∈ shellSet N, f y % 2 = g y % 2) :
    readWord N f = readWord N g := by
  apply filter_congr
  intro x hx
  obtain ⟨hl,hu⟩ := shift_mem.mp hx
  have hh := shift_local (l:=periodLags N) (x:=x)
    (fun y ha hb => h y (mem_Ioc.mpr ⟨hl.trans_le ha,hb.trans hu⟩))
  exact iff_of_eq (congrArg (· = 1) hh)

theorem read_upper_eq (N r : ℕ) : readWord N (upperWord N r) = readWord N (foldPulse N r) := by
  symm
  trans readWord N (fun t => ∑ e ∈ foldScales r, ∑ d ∈ Ioc 0 (N/e), periodColumn 0 (e^2*d) t)
  · exact word_local fun _ h => congrArg (· % 2) (fold_column_eq h r)
  apply filter_congr
  intro x _
  apply iff_of_eq
  apply congrArg (· = 1)
  apply shift_columns _ _ (fun e t => ∑ d ∈ Ioc 0 (N/e), periodColumn 0 (e^2*d) t)
    (fun e t => ∑ d ∈ Ioc 0 (N/e), periodColumn (2*N.sqrt) (e^2*d) t)
  intro e he
  apply shift_columns _ _ (fun d => periodColumn 0 (e^2*d))
    (fun d => periodColumn (2*N.sqrt) (e^2*d))
  intro d hd
  exact period_column_erase (Nat.mul_pos (pow_pos (mem_Icc.mp (mem_filter.mp he).1).1 _)
    (mem_Ioc.mp hd).1)

theorem upper_projects (N r : ℕ) :
    readWord N (upperWord N r) = projectSlots N (litRows N r) := by
  rw [read_upper_eq]
  apply word_local
  intro y hy
  simp only [litRows,mem_filter,hy,true_and]
  rcases Nat.mod_two_eq_zero_or_one (foldPulse N r y) with h|h <;> simp [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
