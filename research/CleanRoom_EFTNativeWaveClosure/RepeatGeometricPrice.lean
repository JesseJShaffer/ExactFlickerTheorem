module

public import RepeatBirthHorizon

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def repFlex (N x : ℕ) : ℚ :=
  (2:ℚ)^x.primeFactors.card * repHeight N (2*x.primeFactors.card+17) x

def repPotential (j : ℕ) : ℚ := 12*(4*(j:ℚ)+44)/2^(j+17)

theorem rep_potential_step (j : ℕ) :
    repPotential j-repPotential (j+1) = 12*(2*(j:ℚ)+20)/2^(j+17) := by
  rw [repPotential,repPotential,show j+1+17=j+17+1 by ring,pow_succ]
  push_cast
  field_simp
  ring

theorem rep_flex_nonneg (N x : ℕ) : 0 ≤ repFlex N x :=
  mul_nonneg (by positivity) (rep_height_pos _ _ _)

theorem rep_flex_level {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) (j : ℕ) :
    (∑ x ∈ (repShell N).filter (fun x => x.primeFactors.card=j),repFlex N x)
        ≤ (repPotential j-repPotential (j+1))*N := by
  rw [rep_potential_step]
  let S := (repShell N).filter (fun x => x.primeFactors.card=j)
  rcases S.eq_empty_or_nonempty with h|⟨x,h⟩
  · rw [show (repShell N).filter (fun x => x.primeFactors.card=j)=∅ from h,Finset.sum_empty]
    positivity
  obtain ⟨hx,hj⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
  have he := rep_rank_cut hn (Nat.zero_lt_of_lt hl) (show x < (N+1)*(N+1) by linarith)
  rw [hj] at he
  have hbase := rep_height_shell he
  have hsub : (∑ x ∈ S,repFlex N x) ≤
      (2:ℚ)^j * ∑ x ∈ repShell N,repHeight N (2*j+17) x := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_congr (s₁:=S) (s₂:=S) rfl (g:=fun x =>
      (2:ℚ)^j*repHeight N (2*j+17) x) ?_).le ?_
    · intro u hu
      rw [repFlex,(Finset.mem_filter.mp hu).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (by positivity) (rep_height_pos _ _ _))
  refine hsub.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add,
    show j+(j+17)=2*j+17 by ring,mul_comm ((2:ℚ)^(2*j+17))]
  push_cast at hbase
  linarith only [hbase]

theorem rep_flex_total {N : ℕ} (hn : 5757600 ≤ Nat.log 2 N) :
    200*(∑ x ∈ repShell N,repFlex N x) ≤ N := by
  let g (x : ℕ) := x.primeFactors.card
  obtain ⟨m,hm⟩ := ((repShell N).image g).exists_nat_subset_range
  have hg : ∀ x ∈ repShell N, g x ∈ Finset.range m := fun x h => hm (Finset.mem_image_of_mem g h)
  have h := Finset.sum_le_sum (s:=Finset.range m) (fun j _ => rep_flex_level hn j)
  rw [Finset.sum_fiberwise_of_maps_to hg,← Finset.sum_mul,Finset.sum_range_sub'] at h
  have hu : repPotential 0 ≤ 1/200 := by norm_num [repPotential]
  have hh : 0 ≤ repPotential m := by unfold repPotential; positivity
  linarith only [h,mul_le_mul_of_nonneg_right ((sub_le_self _ hh).trans hu) (Nat.cast_nonneg N)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
