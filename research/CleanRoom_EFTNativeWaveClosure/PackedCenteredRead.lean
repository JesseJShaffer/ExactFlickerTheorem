module

public import PackedLabelCut

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- All labels fit. The constant part of the first pivot disappears
as soon as there is a second proper source on the same row. -/
theorem packed_centered_read {S : Finset ℕ} {u N q : ℕ}
    (hu : 0 < u) (hN : u ≤ N) (hs : S ⊆ u.primeFactors) (hq : q ∈ S)
    (hc : 2 ≤ S.card) :
    |shadowDivisorWeight S (slotG N)| * N ≤ packedSum N u := by
  have hn := hu.trans_le hN
  have hqp := (Nat.prime_of_mem_primeFactors (hs hq)).pos
  have he : (S.erase q).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hq]
    exact Nat.sub_pos_of_lt hc)
  let f d := slotBond N q d - slotCenter N q
  have hzero := shadow_constant_zero he (slotCenter N q)
  have hf : shadowDivisorWeight S (slotG N) = shadowDivisorWeight (S.erase q) f := by
    rw [shadow_divisor_weight_pivot hq]
    change shadowDivisorWeight (S.erase q) (slotBond N q) = _
    unfold shadowDivisorWeight at hzero ⊢
    simp only [f,mul_sub,Finset.sum_sub_distrib,hzero,sub_zero]
  rw [hf,shadowDivisorWeight]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg N))
    (le_trans ?_ (packed_image_sum hu hN hs hq))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t h => ?_
  have ht := Finset.mem_powerset.mp h
  have ht' : t ⊆ u.primeFactors := ht.trans ((Finset.erase_subset _ _).trans hs)
  have hp := (ray_product_label hu (Finset.mem_powerset.mpr ht')).2.1
  have hg : insert q t ⊆ u.primeFactors := Finset.insert_subset (hs hq) ht'
  have hd := Nat.le_of_dvd hu (ray_product_label hu (Finset.mem_powerset.mpr hg)).1
  unfold rayProduct at hd
  rw [Finset.prod_insert (fun hq => (Finset.mem_erase.mp (ht hq)).1 rfl)] at hd
  have ha := slot_center_range hn hqp hp (hd.trans hN)
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,f,rayProduct,Nat.cast_mul]
  unfold rayProduct at ha
  rw [abs_sub_comm,abs_of_nonneg ha.1]
  have hb := (le_div_iff₀ (by positivity : (0:ℚ)<N)).mp ha.2.2
  linarith only [hb,Nat.cast_nonneg (α:=ℚ) (∏ p ∈ t,p)]

theorem packed_physical {N x u : ℕ} (hu : 0 < u) (hN : u ≤ N)
    (hl : N*N < x) (hs : sharpFrontierSources N x ⊆ u.primeFactors)
    (hc : 2 ≤ (sharpFrontierSources N x).card) :
    |taperedDebit N N.factorial x| ≤ N.factorial * packedSum N u := by
  have hn := hu.trans_le hN
  have hne := Finset.card_pos.mp (show 0 < (sharpFrontierSources N x).card by linarith)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
  have hm := Nat.minFac_le_of_dvd hp2.1.two_le hp2.2.1
  have hx : 1 < x := lt_of_le_of_lt (Nat.mul_pos hn hn) hl
  have hq := Nat.minFac_prime hx.ne'
  have hb := hm.trans (Finset.mem_Icc.mp hp1).2
  have hg : x.minFac ∈ sharpFrontierSources N x := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hq.two_le,hb⟩,hq,Nat.minFac_dvd x,(Nat.mul_le_mul hb hb).trans hl.le⟩
  have hi : taperedDebit N N.factorial x = (↑N.factorial:ℚ)*N *
      shadowDivisorWeight (sharpFrontierSources N x) (slotG N) := by
    rw [taperedDebit,ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨p,hp⟩),shadow_divisor_weight_pivot hg]
    unfold shadowDivisorWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : 0 < ∏ p ∈ t,p := Finset.prod_pos fun _ h =>
      (Nat.prime_of_mem_primeFactors (hs (Finset.mem_of_mem_erase (Finset.mem_powerset.mp ht h)))).pos
    dsimp only
    rw [slotG_calibrated hn ht',slotG_calibrated hn (Nat.mul_pos hq.pos ht')]
    ring
  rw [hi,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ ↑N.factorial*N),mul_assoc,mul_comm (N:ℚ)]
  exact mul_le_mul_of_nonneg_left (packed_centered_read hu hN hs hg hc) (Nat.cast_nonneg _)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
