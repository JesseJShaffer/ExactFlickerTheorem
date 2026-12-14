module

public import PackedClip

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- An unpaid composite with an exterior prime is necessarily a
semiprime. First ownership at one prime includes every repeated pulse. -/
theorem packed_terminal {N x J a : ℕ} (hn : 0 < N) (hj : 2 ≤ J)
    (hl : N*N < x) (hh : x < (N+1)*(N+1)) (hc : ¬x.Prime)
    (hr : ¬packedScope N J a x) (he : packedExterior N x) :
    slotTerminal N N x := by
  have hx := Nat.zero_lt_of_lt hl
  have hq := port_composite_source hn hl hh hc
  have hs : (sharpFrontierSources N x).card ≤ 1 :=
    Nat.le_of_not_gt fun h => hr (Or.inr (Or.inr ⟨he,h⟩))
  obtain ⟨p,hp,hg⟩ := he
  obtain ⟨hp',⟨u,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p*u by rwa [← he])
  have hN : u ≤ N := by
    by_contra! h
    exact hh.not_ge ((Nat.mul_le_mul hg h).trans_eq he.symm)
  have hf : u.primeFactors = {x.minFac} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨packed_outer_source hp' hg he.symm hu hq,?_⟩
    intro v hv
    obtain ⟨hv',hd,_⟩ := Nat.mem_primeFactors.mp hv
    have hb := (Nat.le_of_dvd hu hd).trans hN
    have hvx : v ∣ x := he.symm ▸ dvd_mul_of_dvd_right hd p
    exact Finset.card_le_one.mp hs v (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hv'.two_le,hb⟩,hv',hvx,(Nat.mul_le_mul hb hb).trans hl.le⟩) _ hq
  have hk : x.primeFactors.card ≤ J := by
    rw [he,Nat.primeFactors_mul hp'.ne_zero hu.ne',hp'.primeFactors,hf]
    exact (Finset.card_union_le _ _).trans (by simpa using hj)
  have hsf : Squarefree x := by
    by_contra h
    exact hr (Or.inl (Or.inl ⟨hk,Or.inr (Or.inr h)⟩))
  have hsfu := Squarefree.squarefree_of_dvd (show u ∣ x by rw [he]; exact dvd_mul_left _ _) hsf
  have huq := Nat.prod_primeFactors_of_squarefree hsfu
  rw [hf,Finset.prod_singleton] at huq
  obtain ⟨hi,hp1,_⟩ := Finset.mem_filter.mp hq
  have hdiv : x/x.minFac=p :=
    Nat.div_eq_of_eq_mul_right hp1.pos (by rw [huq]; exact he.trans (mul_comm _ _))
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.pos,(Finset.mem_Icc.mp hi).2⟩,hp1⟩,
    by rw [hdiv]; exact hg,by rw [hdiv]; exact hp'⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
