module

public import LiftedHalf

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- Injection of the full divisor support, including repeated prime powers. -/
theorem lifted_labels {N v y q : ℕ} (hq : 0 < q) (hv : q*y=v) :
    (q:ℚ)*packedSum (N/q) y ≤ packedSum N v := by
  let f := fun d => q*d
  have hi : Set.InjOn f (packedLabels (N/q) y : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have hs : (packedLabels (N/q) y).image f ⊆ packedLabels N v := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hl,
      (Nat.mul_le_mul_left _ hu).trans (Nat.mul_div_le N q)⟩,by
        rw [← hv]; exact Nat.mul_dvd_mul_left _ hc⟩
  have he := Finset.sum_le_sum_of_subset_of_nonneg hs (f:=fun i : ℕ => (i:ℚ))
    (fun _ _ _ => by positivity)
  rw [Finset.sum_image hi] at he
  simpa only [f,packedSum,Nat.cast_mul,← Finset.mul_sum] using he

theorem lifted_outer_score {h y P : ℕ} (hh : 0 < h) (hy : 0 < y) (hm : y ≤ h)
    (hp : P.Prime) (he : h < P) :
    -(shadowDivisorWeight (P*y).primeFactors (slotG h))*h ≤ packedSum h y := by
  have hn : P ∉ y.primeFactors := fun h =>
    he.not_ge ((Nat.le_of_dvd hy (Nat.mem_primeFactors.mp h).2.1).trans hm)
  rw [Nat.primeFactors_mul hp.ne_zero hy.ne',hp.primeFactors,Finset.singleton_union,
    shadow_divisor_weight_pivot (Finset.mem_insert_self P y.primeFactors),Finset.erase_insert hn]
  have ha : shadowDivisorWeight y.primeFactors (fun d => slotG h d-slotG h (P*d)) =
      shadowDivisorWeight y.primeFactors (slotG h) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hd : 0 < ∏ p ∈ t,p := (ray_product_label hy ht).2.1
    simp only [slotG_off (he.trans_le (Nat.le_mul_of_pos_right _ hd)),sub_zero]
  rw [ha]
  by_cases hk : 2 ≤ y.primeFactors.card
  · obtain ⟨p,hq⟩ := Finset.card_pos.mp (show 0<y.primeFactors.card by linarith)
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (Nat.cast_nonneg _)).trans
      (packed_centered_read hy hm (Finset.Subset.refl _) hq hk)
  have hx := lifted_short_sign hh y.primeFactors (fun _ t => (Nat.prime_of_mem_primeFactors t).pos)
    (le_of_not_ge hk)
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (Nat.cast_nonneg _)).trans
    (packed_sum_pos _ _)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
