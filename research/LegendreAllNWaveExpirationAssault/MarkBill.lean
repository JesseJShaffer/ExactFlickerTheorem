import TracePeriod
import AddressTent
import CofactorPrefix
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem turn_cost : ∑ i ∈ range 30, |markStep i| = 16 := by
  norm_num [sum_range_succ,markStep,crest30,abs_of_nonneg]

theorem mark_turns (t : ℕ) :
    ∑ i ∈ range (30*t), |markStep i| *((i:ℤ)+1) ≤ 240*t*(t+1:ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp (i : ℕ) : |markStep (i+30)| = |markStep i| := by
      rw [markStep,markStep,show i+30+1=i+1+30 by ring,crest_period,crest_period]
    have hu : ∑ i ∈ range 30, |markStep (30*t+i)| = 16 :=
      (period_sum (fun i => |markStep i|) hp (30*t)).trans turn_cost
    have hb : ∑ i ∈ range 30, |markStep (30*t+i)| *((↑(30*t+i):ℤ)+1) ≤
        ∑ i ∈ range 30, |markStep (30*t+i)| *(30*((t:ℤ)+1)) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hi' : (i:ℤ) < 30 := by exact_mod_cast mem_range.mp hi
      push_cast
      linarith
    rw [←sum_mul,hu] at hb
    rw [Nat.mul_succ,sum_range_add,Nat.cast_succ]
    linarith only [ih,hb]

theorem mark_bill {N : ℕ} (hn : 2^25 ≤ N) :
    100*(∑ i ∈ range N, |levelMark i| *((i:ℤ)+1)) ≤ 27*(N:ℤ)*N := by
  let t := N/30+1
  have hnb : N ≤ 30*t := by dsimp [t];linarith [Nat.mod_lt N (by norm_num : 0 < 30),Nat.mod_add_div N 30]
  have ht : 30*(t:ℤ) ≤ N+30 := by
    exact_mod_cast (show 30*t ≤ N+30 by dsimp [t];linarith [Nat.mul_div_le N 30])
  have hb : (∑ i ∈ range N, |levelMark i| *((i:ℤ)+1)) ≤ 240*t*(t+1:ℤ) := by
    apply le_trans _ (mark_turns t)
    refine le_trans (b := ∑ i ∈ range N, |markStep i| *((i:ℤ)+1)) ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      unfold levelMark
      split
      · exact le_rfl
      simp only [abs_zero,zero_mul]
      positivity
    exact sum_le_sum_of_subset_of_nonneg (range_mono hnb) (fun i _ _ => by positivity)
  have hN' : (2:ℤ)^25 ≤ N := by exact_mod_cast hn
  have hprod := mul_le_mul ht (show 30*((t:ℤ)+1) ≤ N+60 by linarith)
    (by positivity) (by positivity)
  nlinarith only [hprod,hb,hN']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
