module

public import DualSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Each sufficiently short pair forces two complementary, nonempty,
even groups of the remaining prime labels on a bounded-rank interior row. -/
theorem dual_even_products {N J a b x : ℕ} {l : Bool}
    (hn : 5757600 ≤ Nat.log 2 N) (hj : 5 ≤ J) (ha : 1 ≤ a)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hb : x.primeFactors.card ≤ J) (hi : ¬packedExterior N x)
    (h : 0 < dualRest N J a b l x)
    {q r : ℕ} (hq : q ∈ x.primeFactors) (hr : r ∈ x.primeFactors.erase q)
    (hqr : q*r ≤ N) :
    let k := dualWidth J a x.primeFactors.card
    let T := (x.primeFactors.erase q).erase r
    ∃ t ∈ T.powerset, Even t.card ∧ Even (T \ t).card ∧
      1 < rayProduct t ∧ 1 < rayProduct (T \ t) ∧
      q*(r*rayProduct t)*rayProduct (T \ t) = x ∧
      2^k*rayProduct t < N ∧ 2^(k-1)*rayProduct (T \ t) < N+2 := by
  intro k T
  have hg : ¬packedScope N J a x := by
    intro he
    have hm := (dual_positive_price h).1
    rw [packedRest,ite_eq_left he] at hm
    exact hm.not_ge (min_le_right _ _)
  obtain ⟨hs,hf⟩ := packed_inside_rank hj hn hl hg hi
  obtain ⟨hsf,he,_⟩ := hf hb
  have hp : 0 < N := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.log_zero_right] at hn
    norm_num at hn
  obtain ⟨t,ht,het,_,_,_,_,_,hd,hw⟩ := dual_all_pairs hp hl hu (by linarith)
    (fun p hh => le_of_not_gt fun h => hi ⟨p,hh,h⟩) h q hq r hr
  have hv : t ⊆ T := Finset.mem_powerset.mp ht
  have hx : q*(r*rayProduct t)*rayProduct (T \ t) = x := by
    unfold rayProduct
    rw [mul_assoc,mul_assoc,mul_comm (∏ p ∈ t,p),Finset.prod_sdiff hv]
    unfold T
    rw [Finset.mul_prod_erase _ (fun p => p) hr,Finset.mul_prod_erase _ (fun p => p) hq,
      Nat.prod_primeFactors_of_squarefree hsf]
  have hcard : T.card=x.primeFactors.card-2 := by
    unfold T
    rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hq,Nat.sub_sub]
  have h1 := Finset.card_le_card hv
  rw [hcard] at h1
  have ho : Even (T \ t).card := by
    rw [Finset.card_sdiff_of_subset hv,hcard]
    exact dual_even_halves he (by linarith) het h1
  have hw' := hw (dual_width_pos hb ha)
  obtain ⟨h2,h3,h4⟩ := dual_complement (hl.trans_eq hx.symm) (hx.trans_lt hu) hqr hd hw'
  exact ⟨t,ht,het,ho,h2,h3,hx,hd,h4⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
