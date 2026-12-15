import ExactCarryArea
import ChargedColumns
import QuotientFactorialTower
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem rim_count_step {N H L d : ℕ} (hd : 0 < d) (hh : H + L ≤ 2*N) :
    N*phaseArea (N*N) H L d ≤ L*H*(N/d) + 3*L*N := by
  have h : N*(H/d) ≤ H*(N/d)+H := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith only [Nat.mul_le_mul_left N (Nat.mul_div_le H d),
      Nat.mul_le_mul_left H (Nat.lt_mul_div_succ N hd).le]
  rw [phaseArea]
  linarith only [Nat.mul_le_mul_left L h,Nat.mul_le_mul_left N (extraCell_cap H d (N*N) L),
    Nat.mul_le_mul_left L ((Nat.le_add_right _ _).trans hh)]

theorem rim_count_empty {N H L d : ℕ} (hu : N*N+2*N < d) (hh : H + L ≤ 2*N) :
    phaseArea (N*N) H L d = 0 := by
  rw [← marked_area (lt_of_le_of_lt (Nat.zero_le _) hu)]
  apply sum_eq_zero
  intro s hs
  rw [markedColumn,Nat.card_Ioc,Nat.div_eq_of_lt
    (show N*N+s+H < d by linarith only [mem_range.mp hs,hh,hu]),Nat.zero_sub]

/-- Each prime has fewer than twice its next prefix height in the shell. -/
theorem rim_height_bound {p N i : ℕ} (hp : p.Prime) (hu : p ≤ N)
    (hh : p^i ≤ N*N+2*N) : i ≤ 3*Nat.log p N := by
  have ht : N*N+2*N < p^((Nat.log p N+1)*2) := by
    rw [pow_mul]
    nlinarith only [Nat.pow_le_pow_left (show N+1 ≤ p^(Nat.log p N+1)
      from Nat.lt_pow_succ_log_self hp.one_lt N) 2]
  have hl : i < (Nat.log p N+1)*2 := lt_of_not_ge fun h =>
    (hh.trans_lt ht).not_ge (Nat.pow_le_pow_right hp.pos h)
  linarith only [hl,Nat.log_pos hp.one_lt hu]

theorem rim_valuation_count {p N H L : ℕ} (hp : p.Prime) (hu : p ≤ N)
    (hh : H+L ≤ 2*N) (k : ℕ) :
    N*(∑ i ∈ Ico 1 (k+1), phaseArea (N*N) H L (1*p^i)) ≤
      L*H*liftedHeight N 1 k p + 9*L*N*Nat.log p N := by
  have h1 (i : ℕ) : N*phaseArea (N*N) H L (1*p^i) ≤
      L*H*(N/(1*p^i)) + (if i ≤ 3*Nat.log p N then 3*L*N else 0) := by
    rw [one_mul]
    split_ifs with hi
    · exact rim_count_step (pow_pos hp.pos _) hh
    rw [rim_count_empty (lt_of_not_ge (fun h => hi (rim_height_bound hp hu h))) hh,
      mul_zero]
    exact Nat.zero_le _
  have h2 := sum_le_sum (s:=Ico 1 (k+1)) fun i _ => h1 i
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at h2
  have h3 : ((Ico 1 (k+1)).filter fun i => i ≤ 3*Nat.log p N).card ≤ 3*Nat.log p N := by
    have hs : (Ico 1 (k+1)).filter (fun i => i ≤ 3*Nat.log p N) ⊆ Ioc 0 (3*Nat.log p N) :=
      fun i hi => mem_Ioc.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hs
  apply h2.trans
  refine Nat.add_le_add_left ?_ _
  linarith only [Nat.mul_le_mul_right (3*L*N) h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
