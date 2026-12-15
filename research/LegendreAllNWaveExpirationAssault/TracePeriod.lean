import FrozenAddress
import FrozenTrace
import CofactorPrefix
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem period_sum (f : ℕ → ℤ) (hf : ∀ i, f (i+30) = f i) (z : ℕ) :
    ∑ i ∈ range 30, f (z+i) = ∑ i ∈ range 30, f i := by
  induction z with
  | zero => simp
  | succ z ih =>
    have h := sum_range_succ (fun i => f (z+i)) 30
    rw [sum_range_succ',hf,Nat.add_zero] at h
    simp only [Nat.succ_add, Nat.add_succ]
    simp only [Nat.add_succ] at h
    exact (add_right_cancel h.symm).symm.trans ih

theorem rising_period : (∑ i ∈ range 30, max 0 (markStep i)) = 8 := by
  norm_num [sum_range_succ,markStep,crest30,max_def]

/-- On any physical 30-step translation the entire bank has at most eight
units of variation in either direction, independent of its cardinality. -/
theorem trace_period {N K : ℕ} (hn : 30 ≤ N) (hk : K ≤ N) (z : ℕ) :
    |frozenTrace N K (z+30) - frozenTrace N K z| ≤ 8 := by
  let d := fun i => frozenTrace N K (z+i+1) - frozenTrace N K (z+i)
  have hp (i : ℕ) : markStep (i+30) = markStep i := by
    rw [markStep,markStep,show i+30+1=i+1+30 by ring,crest_period,crest_period]
  have hs : (∑ i ∈ range 30, d i) = frozenTrace N K (z+30) - frozenTrace N K z := by
    simpa only [Nat.add_succ,Nat.add_zero] using sum_range_sub (fun i => frozenTrace N K (z+i)) 30
  have hu : (∑ i ∈ range 30, max 0 (markStep (z+i))) = 8 :=
    (period_sum (fun i => max 0 (markStep i)) (fun i => by rw [hp]) z).trans rising_period
  have hx : (∑ i ∈ range 30, markStep (z+i)) = 0 := by
    rw [period_sum markStep hp]
    unfold markStep
    rw [sum_range_sub]
    norm_num [crest30]
  rw [← hs,abs_le]
  constructor
  · have hl : ∑ i ∈ range 30, (markStep (z+i)-max 0 (markStep (z+i))) ≤
        ∑ i ∈ range 30, d i := by
      refine sum_le_sum fun i _ => ?_
      rcases trace_step hn hk (z+i) with h|h <;> unfold d <;> rw [h] <;>
        linarith [le_max_left (0:ℤ) (markStep (z+i)),le_max_right (0:ℤ) (markStep (z+i))]
    rwa [sum_sub_distrib,hx,hu,zero_sub] at hl
  · rw [← hu]
    refine sum_le_sum fun i _ => ?_
    rcases trace_step hn hk (z+i) with h|h
    · exact h.trans_le (le_max_left _ _)
    · exact h.trans_le (le_max_right _ _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
