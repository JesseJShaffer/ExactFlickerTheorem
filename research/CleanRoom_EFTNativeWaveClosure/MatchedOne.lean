module

public import MatchedInside

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem matched_one {N D x : ℕ} (hn : 0 < N) (hd : D ≤ N)
    (hl : N*N < x) (hh : x < (N+1)*(N+1)) (he : packedExterior N x)
    (hs : (sharpFrontierSources N x).card ≤ 1) :
    taperedDebit N N.factorial x ≤ (↑N.factorial:ℚ)*N*matchedLow N D x ∨ slotTerminal N N x := by
  have hx := Nat.zero_lt_of_lt hl
  by_cases hc : x.Prime
  · have hz : sharpFrontierSources N x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hi,hp',hdiv,_⟩ := Finset.mem_filter.mp hp
      have hev := (hc.eq_one_or_self_of_dvd p hdiv).resolve_left hp'.ne_one
      nlinarith [(Finset.mem_Icc.mp hi).2]
    left
    rw [taperedDebit,ite_eq_left hz]
    exact mul_nonneg (by positivity) (matched_low_pos _ _ _)
  have hq := port_composite_source hn hl hh hc
  obtain ⟨p,hp,hg⟩ := he
  obtain ⟨hp',⟨u,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p*u by rwa [← he])
  have hN : u ≤ N := by
    by_contra! h
    exact hh.not_ge ((Nat.mul_le_mul hg h).trans_eq he.symm)
  have ht (v : ℕ) (hv : v.Prime) (hb : v ≤ N) (hvx : v ∣ x) : v = x.minFac :=
    Finset.card_le_one.mp hs v (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hv.two_le,hb⟩,hv,hvx,(Nat.mul_le_mul hb hb).trans hl.le⟩) _ hq
  have hf : u.primeFactors = {x.minFac} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨packed_outer_source hp' hg he.symm hu hq,?_⟩
    intro v hv
    obtain ⟨hv',hvx,_⟩ := Nat.mem_primeFactors.mp hv
    exact ht v hv' ((Nat.le_of_dvd hu hvx).trans hN) (by rw [he]; exact dvd_mul_of_dvd_right hvx p)
  by_cases hsf : Squarefree x
  · right
    have hsfu := Squarefree.squarefree_of_dvd (show u ∣ x by rw [he]; exact dvd_mul_left _ _) hsf
    have huq := Nat.prod_primeFactors_of_squarefree hsfu
    rw [hf,Finset.prod_singleton] at huq
    obtain ⟨hi,hp1,_⟩ := Finset.mem_filter.mp hq
    have hdiv : x/x.minFac=p :=
      Nat.div_eq_of_eq_mul_right hp1.pos (by rw [huq]; exact he.trans (mul_comm _ _))
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.pos,(Finset.mem_Icc.mp hi).2⟩,hp1⟩,
      by rw [hdiv]; exact hg,by rw [hdiv]; exact hp'⟩
  left
  have hk : x.primeFactors.card ≤ 3 := by
    rw [he,Nat.primeFactors_mul hp'.ne_zero hu.ne',hp'.primeFactors,hf]
    exact (Finset.card_union_le _ _).trans (by norm_num)
  refine matched_repeat_price hn hl hh hk hsf ?_
  intro q hpr hsq _
  have hle : q ≤ N := le_of_not_gt fun h =>
    hh.not_ge ((Nat.mul_le_mul h h).trans (Nat.le_of_dvd hx hsq))
  refine ⟨hsq,?_⟩
  intro r hr hdiv
  obtain ⟨hr',hne⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hr'
  exact hne (Finset.mem_singleton.mpr ((ht r hb ((Finset.mem_Icc.mp ha).2.trans hd) hdiv).trans
    (ht q hpr hle ((dvd_mul_right q q).trans hsq)).symm))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
