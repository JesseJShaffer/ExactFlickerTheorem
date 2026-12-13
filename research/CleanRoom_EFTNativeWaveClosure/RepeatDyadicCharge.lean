module

public import RepeatHeightStep

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem rep_height_iter {N a : ℕ} (b : ℕ) (hs : (2^a)^3 ≤ N) (hc : N < (2^(a+b))^3) :
    (∑ x ∈ repShell N,repHeight N a x)*(2:ℚ)^a ≤ 12*(a+3:ℚ)*N := by
  induction b generalizing a with
  | zero => exact (not_lt_of_ge hs hc).elim
  | succ b ih =>
    have hn := lt_of_lt_of_le (by positivity) hs
    rcases lt_or_ge N ((2^(a+1))^3) with h|h
    · exact rep_height_base hn hs h
    have su := ih (a:=a+1) h (by rw [show a+1+b=a+(b+1) by ring]; exact hc)
    rw [pow_succ (2:ℚ),Nat.cast_add,Nat.cast_one] at su
    have hl := rep_height_step hn hs
    linarith only [hl,su,Nat.cast_nonneg N (α:=ℚ),
      mul_nonneg (Nat.cast_nonneg a (α:=ℚ)) (Nat.cast_nonneg N)]

/-- The sum is over physical addresses. More than one repeated source
at the same address does not multiply its least-source charge. -/
theorem rep_height_shell {N a : ℕ} (hs : (2^a)^3 ≤ N) :
    (∑ x ∈ repShell N,repHeight N a x)*(2:ℚ)^a ≤ 12*(a+3:ℚ)*N := by
  refine rep_height_iter N hs ?_
  rw [← pow_mul]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by linarith))

theorem rep_height_clip {N a i : ℕ} (hs : (2^a)^3 ≤ N) (hi : i ∈ Finset.range N) :
    (∑ j ∈ Finset.range N,repHeight N a (N*N+i+j+1))*(2:ℚ)^a ≤ 12*(a+3:ℚ)*N := by
  rw [slot_rank_translate]
  have hsub : Finset.Ioc (N*N+i) (N*N+i+N) ⊆ repShell N := by
    intro x hx
    have h := Finset.mem_Ioc.mp hx
    exact Finset.mem_Ioc.mpr ⟨(Nat.le_add_right _ _).trans_lt h.1,
      h.2.trans (by linarith [Finset.mem_range.mp hi])⟩
  exact (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => rep_height_pos N a _))
    (by positivity)).trans (rep_height_shell hs)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
