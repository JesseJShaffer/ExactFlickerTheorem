import WindowRead
import VacantWindows
import ReturnScale
import ExactSpecies.FourRailPrimeSpecies
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar ExactSpecies.FourRailPrimeSpecies

def windowWidth (N : ℕ) := Nat.log 2 N - 1

/-- Keep also the residual class of odd multiples of three. -/
def railWindow (N k x : ℕ) := (windowOf N k x,mod12PrimeRailOf x)

def railReading (N : ℕ) :=
  clearReading N (outerCut N (windowWidth N)) (railWindow N (windowWidth N))

variable {N : ℕ}

theorem width_bounds (hn : 30 ≤ N) : 3 ≤ windowWidth N ∧ windowWidth N ≤ N := by
  have h4 : 4 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  exact ⟨Nat.le_sub_one_of_lt h4,(Nat.sub_le ..).trans (Nat.log_le_self ..)⟩

theorem width_vacancy (hn : 128 ≤ N) :
    N/windowWidth N ≤ 4*(vacantWindows N (windowWidth N)).card := by
  have hp : 6+1 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by norm_num) (by linarith)).mpr (by norm_num; exact hn)
  have h : 6 ≤ windowWidth N := Nat.le_sub_one_of_lt hp
  have h8 (k : ℕ) (hk : 6 ≤ k) : 8*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; linarith
  exact vacant_window_quarter h ((h8 _ h).trans
    ((Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.sub_le (Nat.log 2 N) 1)).trans
      (Nat.pow_log_le_self 2 (by linarith))))

theorem width_cut (hn : 30 ≤ N) :
    1 ≤ outerCut N (windowWidth N) ∧ outerCut N (windowWidth N) ≤ N := by
  have hm : 3*(N/windowWidth N) ≤ N := (Nat.mul_le_mul_right _ (width_bounds hn).1).trans
    (Nat.mul_div_le ..)
  exact ⟨Nat.le_sub_of_add_le (by linarith),Nat.sub_le ..⟩

theorem rail_reading_floor (hn : 30 ≤ N) :
    railReading N ≤ ((shellSet N).filter Nat.Prime).card :=
  clear_reading_floor (width_cut hn).1 (width_cut hn).2 _

theorem window_reduction (h : ∀ N : ℕ, 30 ≤ N → 0 < railReading N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro n hn
  rcases lt_or_ge n 30 with hl|hl
  · exact FirstWave.first_thirty_shells hn hl
  obtain ⟨x,hx⟩ := card_pos.mp ((h n hl).trans_le (rail_reading_floor hl))
  obtain ⟨hi,hp⟩ := mem_filter.mp hx
  obtain ⟨ha,hu⟩ := mem_Ioc.mp hi
  exact ⟨x,hp,ha,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
