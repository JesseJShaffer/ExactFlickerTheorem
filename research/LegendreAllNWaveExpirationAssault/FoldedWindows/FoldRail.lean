import FoldedColumns
import FoldPrice
import FoldRays
import NewtonFold
import ScaledReflection
import WindowRail
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.NestingDollRSC
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x r : ℕ}

/-- No contributor table on x is needed by this reading. -/
def railFold (N r : ℕ) :=
  foldReading N r (unitShell 6 N) (railWindow N (windowWidth N))

theorem prime_fold_one (hx : x ∈ shellSet N) (hp : x.Prime) (hr : 1 ≤ r) :
    foldPulse N r x = 1 := by
  have h1 : 1 ∈ foldScales r := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,squarefree_one⟩
  rw [foldPulse,sum_eq_single_of_mem 1 h1]
  · have hm := scaled_half_count hx (by norm_num : 0 < 1) (y:=x) (by simp)
    rw [prime_divisor_count hp] at hm
    linarith only [hm]
  intro e he hn
  have h0 : 0 < e := (mem_Icc.mp (mem_filter.mp he).1).1
  have hs : ¬e^2 ∣ x := by
    intro hd
    rw [sq] at hd
    exact hn (Nat.isUnit_iff.mp (hp.squarefree e hd))
  rw [scaled_marks_empty hx h0 hs,card_empty]

theorem width_cube (hn : 30 ≤ N) : (windowWidth N)^3 ≤ N*N := by
  have hb (k : ℕ) (hk : 3 ≤ k) : k^2 ≤ 2^(k+1) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ _ (k+1)]
      nlinarith only [hk,ih]
  have hg : 1 ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le (by norm_num) (by linarith)).mpr (by norm_num; linarith)
  have ha := hb _ (width_bounds hn).1
  rw [show windowWidth N + 1 = Nat.log 2 N from Nat.sub_add_cancel hg] at ha
  rw [pow_succ]
  exact Nat.mul_le_mul (ha.trans (Nat.pow_log_le_self 2 (by linarith))) (width_bounds hn).2

theorem full_rail_floor (N : ℕ) :
    railFold N (gridRoot N) ≤ ((shellSet N).filter Nat.Prime).card + (smallRays N).card :=
  cube_fold_price (filter_subset ..) _

theorem short_rail_floor (hn : 30 ≤ N) :
    railFold N (windowWidth N) ≤ ((shellSet N).filter Nat.Prime).card +
      squarePrice N (windowWidth N) (unitShell 6 N) :=
  short_fold_price (filter_subset ..) (width_cube hn) _

theorem folded_window_reduction (h : ∀ N : ℕ, 30 ≤ N →
    (smallRays N).card < railFold N (gridRoot N) ∨
    squarePrice N (windowWidth N) (unitShell 6 N) < railFold N (windowWidth N)) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro n hn
  rcases lt_or_ge n 30 with hl|hl
  · exact FirstWave.first_thirty_shells hn hl
  have hc : 0 < ((shellSet n).filter Nat.Prime).card := by
    rcases h n hl with ha|ha
    · linarith only [ha,full_rail_floor n]
    · linarith only [ha,short_rail_floor hl]
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨hi,hp⟩ := mem_filter.mp hx
  obtain ⟨ha,hu⟩ := mem_Ioc.mp hi
  exact ⟨x,hp,ha,by nlinarith only [hu]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
