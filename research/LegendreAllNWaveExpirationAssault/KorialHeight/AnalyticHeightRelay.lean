import AnalyticHeightPrice
import HeightRungs
import HeightInterior
import KorialChart
import KorialContacts
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {N : ℕ}

/-- On a shell with no primes the signed interior must overwhelm both
the weighted pair refund and a fixed fraction of the whole population. -/
theorem height_paid_floor (hn : 1 < N) (hs : heightStart N) :
    let b := heightRoot N^7
    let P := heightCut N (heightSpan N)
    ((bundleRows N b).card:ℚ)/2000 ≤
      (((shellSet N).filter Nat.Prime).card:ℚ) + heightDebt N b P := by
  intro b P
  have hm := height_rate_limit hn hs P
  have hu : (1/1000:ℚ) ≤ 1-heightRate (heightInterior N b P) := by
    unfold b
    linarith only [hm]
  have ht : heightTail N b P ≤ ((bundleRows N b).card:ℚ)/2000 := height_tail_share hn hs
  linarith only [height_shell N b P,ht,mul_le_mul_of_nonneg_right hu
    (Nat.cast_nonneg (α:=ℚ) (bundleRows N b).card)]

theorem height_gap_positive (hn : 1 < N) (hs : heightStart N) :
    (0:ℚ) < ((bundleRows N (heightRoot N^7)).card:ℚ)/2000 := by
  have he := height_share hn hs
  have hh : (bundleRows N (heightRoot N^7)).card ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,mul_zero] at he
    exact he.not_gt (Nat.cast_pos.mpr (by linarith))
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)) (by norm_num)

/-- The earlier branch may use any measured head. No asymptotic rate
or estimate on the untested last columns is assumed there. -/
theorem height_shell_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      (heightStart N ∧ heightDebt N (heightRoot N^7) (heightCut N (heightSpan N)) <
        ((bundleRows N (heightRoot N^7)).card:ℚ)/2000) ∨
      ∃ b : ℕ, 3 ≤ b ∧ b ≤ N.sqrt ∧ N < (b+1)^3 ∧
        heightDebt N b N < (1-heightRate (heightInterior N b N))*(bundleRows N b).card) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  by_cases hc : 30 ≤ N
  · have hh : 0 < ((shellSet N).filter Nat.Prime).card := by
      rcases h N hc with ⟨hs,hp⟩|⟨b,_,_,_,hp⟩
      · have he := height_paid_floor (by linarith) hs
        dsimp only at he
        have hu : (0:ℚ) < ((shellSet N).filter Nat.Prime).card := by linarith only [he,hp]
        exact_mod_cast hu
      apply height_gap_suffices N b N
      have hz : heightTail N b N = 0 := by
        refine sum_eq_zero fun p h => False.elim ?_
        exact (mem_filter.mp h).2 (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      rwa [hz,add_zero]
    obtain ⟨p,hp⟩ := card_pos.mp hh
    obtain ⟨hi,he⟩ := mem_filter.mp hp
    exact ⟨p,he,(mem_Ioc.mp hi).1,by nlinarith [(mem_Ioc.mp hi).2]⟩
  exact FirstWave.first_thirty_shells hn (lt_of_not_ge hc)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
