module

public import DualIndex

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- One positive interior row forces a crossing at every ordered pair of its
distinct primes. The remaining subset is allowed to depend on the pair. -/
theorem dual_all_pairs {N J a b x : ℕ} {l : Bool}
    (hn : 0 < N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hj : 3 ≤ x.primeFactors.card) (hp : ∀ p ∈ x.primeFactors,p ≤ N)
    (h : 0 < dualRest N J a b l x) (q : ℕ) (hq : q ∈ x.primeFactors)
    (r : ℕ) (hr : r ∈ x.primeFactors.erase q) :
    let k := dualWidth J a x.primeFactors.card
    ∃ t ∈ ((x.primeFactors.erase q).erase r).powerset,
      let d := rayProduct t
      Even t.card ∧ q*(r*d) ∣ x ∧ N/4096 < q*(r*d) ∧
      (k:ℚ) < dualBond N q r d ∧ 2^k < q ∧ 2^k < r ∧
      2^k*d < N ∧ (0 < k → 2^(k-1)*N < q*(r*d)) := by
  intro k
  have hg := (dual_positive_price h).2
  rw [← dual_width_price J a hj] at hg
  obtain ⟨t,ht,he,hw,hm⟩ := dual_witness hn (Nat.div_le_self _ _) hl hu hj hq hr hg
  have hv := Finset.mem_powerset.mp ht
  have hs : insert r t ⊆ x.primeFactors.erase q :=
    Finset.insert_subset hr (hv.trans (Finset.erase_subset _ _))
  have hs' : insert q (insert r t) ⊆ x.primeFactors :=
    Finset.insert_subset hq (hs.trans (Finset.erase_subset _ _))
  have hd := ray_product_label (Nat.zero_lt_of_lt hl) (Finset.mem_powerset.mpr hs')
  have hf : rayProduct (insert q (insert r t)) = q*(r*rayProduct t) := by
    unfold rayProduct
    rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp (hs h)).1 rfl),
      Finset.prod_insert (fun h => (Finset.mem_erase.mp (hv h)).1 rfl)]
  rw [hf] at hd
  have hh := Finset.mem_of_mem_erase hr
  exact ⟨t,ht,he,hd.1,hw,hm,dual_crossing hn (Nat.prime_of_mem_primeFactors hq).pos
    (Nat.prime_of_mem_primeFactors hh).pos
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hd.2.1)) (hp q hq) (hp r hh) hm⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
