module

public import LiftedAllocation

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_positive_payment {N J a x : ℕ} (h : 0 < liftedSurplus N J a x) :
    liftedDue N J a x < liftedRest N (liftedCut N) x :=
  sub_pos.mp ((lt_max_iff.mp h).resolve_left (not_lt.mpr (min_le_right _ _)))

theorem lifted_exterior_remaining {N J a x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hj : 5 ≤ J) (ha : 2*J+17 ≤ a)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (he : packedExterior N x)
    (h : 0 < liftedSurplus N J a x) :
    slotTerminal N N x ∧ liftedCut N < x.minFac := by
  have hn' : 2 ≤ N := by
    obtain ⟨ht,ho,_⟩ := cube_scale_range hn
    exact (Nat.pow_le_pow_right (by norm_num : 0<2)
      (show 1 ≤ 2399*cubeScale N by linarith)).trans ho
  have hm := (sub_pos.mpr (lifted_positive_payment h)).trans_le
    (lifted_exterior_price hn hn' hl hu he)
  have hc : ¬x.Prime := by
    intro hp
    have hz : sharpFrontierSources N x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hh
      obtain ⟨hi,hp',hd,_⟩ := Finset.mem_filter.mp hh
      have hev := (hp.eq_one_or_self_of_dvd p hd).resolve_left hp'.ne_one
      nlinarith [(Finset.mem_Icc.mp hi).2]
    simp only [taperedDebit,hz,ite_true] at hm
    linarith only [hm,dual_nonneg N J a x]
  have hr : ¬packedScope N J a x := by
    intro hf
    have hd := dual_dominates hn' ha hl hu
    rw [packedPaid,ite_eq_left hf] at hd
    exact (sub_pos.mp hm).not_ge ((le_max_left _ _).trans hd)
  have ht := packed_terminal (by linarith) (by linarith) hl hu hc hr he
  refine ⟨ht,lt_of_not_ge ?_⟩
  intro hg
  have hv := Finset.mem_filter.mp ht.1
  have hterm : slotTerminal N (liftedCut N) x :=
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv.2.pos,hg⟩,hv.2⟩,ht.2⟩
  exact (h.trans_le (lifted_receipt N J a x).2).ne
    (lifted_terminal_zero (by linarith) (lifted_cut_range hn).1 hl hu hterm).symm

theorem lifted_positive_shape {N J a x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hj : 5 ≤ J) (ha : 2*J+17 ≤ a)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (h : 0 < liftedSurplus N J a x) :
    (slotTerminal N N x ∧ liftedCut N < x.minFac) ∨
    ((∀ p ∈ x.primeFactors,p ≤ N) ∧ 5 ≤ x.primeFactorsList.length) := by
  by_cases he : packedExterior N x
  · exact Or.inl (lifted_exterior_remaining hn hj ha hl hu he h)
  refine Or.inr ⟨fun p hp => le_of_not_gt (fun h => he ⟨p,hp,h⟩),?_⟩
  by_contra! hk
  have hn' : 2 ≤ N := by
    obtain ⟨ht,ho,_⟩ := cube_scale_range hn
    exact (Nat.pow_le_pow_right (by norm_num : 0<2)
      (show 1 ≤ 2399*cubeScale N by linarith)).trans ho
  have hd := (lifted_due_nonneg N J a x).trans_lt ((lifted_positive_payment h).trans_le
    (lifted_depth_four (lifted_cut_range hn).1 hl (Nat.le_of_lt_succ hk)))
  have hr : ¬packedScope N J a x := by
    intro hf
    have hv := dual_dominates hn' ha hl hu
    rw [packedPaid,ite_eq_left hf] at hv
    exact hd.not_ge ((le_max_left _ _).trans hv)
  have hh := List.toFinset_card_le x.primeFactorsList
  rw [Nat.toFinset_factors] at hh
  linarith only [hh,(packed_inside_rank hj hn hl hr he).1,hk]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
