module

public import DualOuter

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


theorem dual_clip {N J a i : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hj : 3 ≤ J) (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hi : i ∈ Finset.range N) :
    10000*(∑ j ∈ Finset.range N,dualPrice N J a (N*N+i+j+1)) ≤
      86*((↑N.factorial:ℚ)*N*N) := by
  unfold dualPrice
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  have hc : 1000*(∑ j ∈ Finset.range N,(repFlex N (N*N+i+j+1)+packedExtra (N*N+i+j+1))) ≤ 3*N := by
    rw [slot_rank_translate (N*N+i) N (fun x => repFlex N x+packedExtra x)]
    have hsub : Finset.Ioc (N*N+i) (N*N+i+N) ⊆ repShell N := by
      intro x hx
      have h := Finset.mem_Ioc.mp hx
      exact Finset.mem_Ioc.mpr ⟨(Nat.le_add_right _ _).trans_lt h.1,
        h.2.trans (by linarith [Finset.mem_range.mp hi])⟩
    exact (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => add_nonneg (rep_flex_nonneg N x) (packed_extra_nonneg x)))
      (by norm_num : (0:ℚ) ≤ 1000)).trans (packed_square_total hn)
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  linarith only [mul_le_mul_of_nonneg_left hc hz,dual_outer_clip (i:=i) hj ha hs,
    mul_le_mul_of_nonneg_left (rep_base_clip hs (N*N+i)) hz]


theorem dual_balance_row {N J a b x : ℕ} (l : Bool)
    (hn : 2 ≤ N) (ha : 2*J+17 ≤ a) (hb : 2^b ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    taperedDebit N N.factorial x ≤ dualRest N J a b l x + dualPrice N J a x +
      (↑N.factorial:ℚ)*N*terminalPrice N (2^b) x + (↑N.factorial:ℚ)*N*conductorLate N l x := by
  have hp : 0 < N := by linarith
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  unfold dualRest
  dsimp only
  rw [← min_add_add_right,← min_add_add_right,← min_add_add_right]
  refine le_min ?_ ?_
  · linarith only [packed_residual_row (J:=J) (a:=a) l hp hb hl hu,
      dual_dominates hn ha hl hu]
  linarith only [le_max_right (min (taperedDebit N N.factorial x) 0)
    (taperedDebit N N.factorial x-dualPrice N J a x),
    mul_nonneg hz (conductor_late_pos N l x),mul_nonneg hz (terminal_nonneg N (2^b) x)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
