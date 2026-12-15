import CrossingBalance
import MovingDigitRead
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N t a b x j : ℕ}

/-- The digit band stays fixed at the cube root. Only the least owner moves. -/
def unspentRows (N t j : ℕ) := (crossingRows N (gridRoot N) j).filter fun x => t < x.minFac

def unspent (N t : ℕ) : ℤ :=
  (unspentRows N t 0).card - ((unspentRows N t 2).card : ℤ)

theorem unspent_base (N j : ℕ) :
    unspentRows N N.sqrt j = crossingRows N (gridRoot N) j :=
  filter_true_of_mem fun _ h => (row_exit_iff.mp (mem_filter.mp h).1).2.1

theorem unspent_terminal (N : ℕ) : unspent N (gridRoot N) = 0 := by
  have he (j : ℕ) : unspentRows N (gridRoot N) j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact hb.not_ge (row_exit_iff.mp (mem_filter.mp ha).1).2.2
  simp [unspent,he]

theorem unspent_grid_step (ht : N.sqrt ≤ t) (hz : t ≤ gridRoot N) :
    ((headRows N t).card : ℤ) - bilateralGrid N t N =
      (((shellSet N).filter Nat.Prime).card : ℤ) + unspent N t := by
  have hs : N.sqrt ≤ gridRoot N := outer_cut_ge N
  let f := fun x => (1 : ℤ) - gridLoad N N x
  have hv (a : ℕ) : ∑ x ∈ headRows N a, f x =
      ((headRows N a).card : ℤ) - bilateralGrid N a N := by
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,grid_load_read]
  have hc (j : ℕ) : ((headRows N t \ headRows N (gridRoot N)).filter
      fun x => gridLoad N N x = j) = unspentRows N t j := by
    ext x
    simp only [unspentRows,crossingRows,mem_filter,row_exit_iff,gridLoad,Int.natCast_inj]
    exact ⟨fun h => ⟨⟨⟨h.1.1,ht.trans_lt h.1.2.1,h.1.2.2⟩,h.2⟩,h.1.2.1⟩,
      fun h => ⟨⟨h.1.1.1,h.2,h.1.1.2.2⟩,h.1.2⟩⟩
  have he : ∑ x ∈ headRows N t \ headRows N (gridRoot N), f x = unspent N t := by
    rw [unspent,←hc,←hc,←sum_boole,←sum_boole,←sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    have hu := upper_two_digits (mem_sdiff.mpr
      ⟨row_subset ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩) hs
    unfold f gridLoad
    generalize (placedDigits N x (gridRoot N) N).card = m at hu ⊢
    interval_cases m <;> norm_num
  have h := sum_sdiff (row_subset (N:=N) hz) (f:=f)
  rw [he,hv,hv,terminal_grid] at h
  push_cast at h
  linarith

theorem fixed_grid_antitone (hab : a ≤ b) :
    bilateralGrid N b N ≤ bilateralGrid N a N := by
  have hh := sum_le_sum_of_subset_of_nonneg (f:=gridLoad N N) (row_subset (N:=N) hab)
    (fun x _ _ => show (0:ℤ) ≤ gridLoad N N x from Int.natCast_nonneg _)
  rw [grid_load_read,grid_load_read] at hh
  exact_mod_cast hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
