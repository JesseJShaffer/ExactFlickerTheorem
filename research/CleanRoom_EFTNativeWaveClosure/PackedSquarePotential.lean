module

public import PackedSquareUnion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedHeight (j : ℕ) := 2*j+17

def packedExtra (x : ℕ) : ℚ :=
  let j := x.primeFactors.card
  if packedSquare (2^(packedHeight j)) x then (2:ℚ)^j*packedHeight j else 0

theorem packed_extra_nonneg (x : ℕ) : 0 ≤ packedExtra x := by
  unfold packedExtra
  dsimp only
  split <;> positivity

theorem packed_extra_level {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) (j : ℕ) :
    (∑ x ∈ (repShell N).filter (fun x => x.primeFactors.card=j),packedExtra x) ≤
      (repPotential j-repPotential (j+1))*N/3 := by
  let S := (repShell N).filter (fun x => x.primeFactors.card=j)
  let a := packedHeight j
  rw [rep_potential_step]
  rcases S.eq_empty_or_nonempty with h|⟨x,h⟩
  · rw [show (repShell N).filter (fun x => x.primeFactors.card=j)=∅ from h,Finset.sum_empty]
    positivity
  obtain ⟨hx,hj⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
  have he := rep_rank_cut hn (Nat.zero_lt_of_lt hl) (show x < (N+1)*(N+1) by linarith)
  rw [hj] at he
  have hh := packed_square_count (by positivity) he
  have ht : (∑ x ∈ S,packedExtra x) ≤
      ((repShell N).filter (packedSquare (2^a))).card * ((2:ℚ)^j*a) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter (packedSquare (2^a))]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun x => x.primeFactors.card=j) (repShell N)) (fun _ _ _ => by
        split <;> positivity))
    exact (Finset.sum_congr rfl (fun y hy => by
      simp only [packedExtra,(Finset.mem_filter.mp hy).2,a])).le
  refine ht.trans ?_
  unfold a packedHeight
  rw [div_mul_eq_mul_div,div_right_comm,le_div_iff₀ (by positivity),
    mul_assoc _ ((2:ℚ)^j * _), mul_right_comm ((2:ℚ)^j),← pow_add,show j+(j+17)=2*j+17 by ring]
  push_cast at hh ⊢
  linarith only [mul_le_mul_of_nonneg_right hh (show (0:ℚ) ≤ 2*j+17 by positivity),
    Nat.cast_nonneg (α:=ℚ) N]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
