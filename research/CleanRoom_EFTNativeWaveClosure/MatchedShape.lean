module

public import MatchedDue

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_shape {N a x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (ha : a = 1350000) (hl : N*N < x) (hh : x < (N+1)*(N+1))
    (h : 0 < matchedSurplus N (2^a) x) :
    (slotTerminal N N x ∧ liftedCut N < x.minFac) ∨
    ((∀ p ∈ x.primeFactors,p ≤ N) ∧ 5 ≤ x.primeFactorsList.length) := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  have hd : 2^64*2^a ≤ N := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (show 64+a ≤ 2399*cubeScale N
      by linarith only [ha,ht])).trans ho
  have hc : 2^a ≤ liftedCut N :=
    Nat.pow_le_pow_right (by norm_num) (show a ≤ 1200*cubeScale N by linarith only [ha,ht])
  by_cases he : packedExterior N x
  · have hN : 200 ≤ N := (show 200 ≤ 2^8 by norm_num).trans
      ((Nat.pow_le_pow_right (by norm_num) (show 8 ≤ 2399*cubeScale N by linarith)).trans ho)
    exact Or.inl (matched_outside hn (hc.trans (by linarith only [(lifted_cut_range hn).1]))
      hN hl hh he h)
  have hi : ∀ p ∈ x.primeFactors,p ≤ N := fun p hp => le_of_not_gt (fun hv => he ⟨p,hp,hv⟩)
  refine Or.inr ⟨hi,?_⟩
  by_contra! hk
  have hp : matchedDue N (2^a) x < liftedRest N (liftedCut N) x :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_left (not_lt.mpr (min_le_right _ _)))
  exact hp.not_ge ((matched_inside hn hd hc hl hh hi (Nat.le_of_lt_succ hk)).trans
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (matched_outer_pos _ _))))

theorem matched_due_clip {N a i : ℕ} (ha : 1350000 ≤ a) (hs : 2^(4*a+128) ≤ N)
    (hi : i ∈ Finset.range N) :
    1000000*(∑ j ∈ Finset.range N,matchedDue N (2^a) (N*N+i+j+1)) ≤
      1845*((↑N.factorial:ℚ)*N*N) := by
  have hv := matched_outer_clip ha hs (N*N+i)
  rw [← slot_rank_translate] at hv
  simp only [matchedDue,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) N.factorial),
    mul_le_mul_of_nonneg_left (matched_low_clip ha hs hi)
      (show 0 ≤ (↑N.factorial:ℚ)*N by positivity)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
