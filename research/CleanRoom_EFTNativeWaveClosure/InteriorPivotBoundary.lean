module

public import InteriorCentralShadow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Across all pivots, each omitted label of a face pays once. -/
theorem interior_omit_count (S : Finset ℕ) (f : Finset ℕ → ℚ) :
    (∑ p ∈ S, ∑ t ∈ (S.erase p).powerset, f t) =
    ∑ t ∈ S.powerset, ((S.card:ℚ) - t.card) * f t := by
  calc
    _ = ∑ p ∈ S, ∑ t ∈ S.powerset, if p ∉ t then f t else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hf : S.powerset.filter (fun t => p ∉ t) = (S.erase p).powerset := by
        ext t
        simp only [Finset.mem_filter,Finset.mem_powerset]
        constructor
        · intro h q hq
          exact Finset.mem_erase.mpr ⟨fun he => h.2 (he ▸ hq),h.1 hq⟩
        · intro h
          exact ⟨h.trans (Finset.erase_subset _ _),fun hp => Finset.notMem_erase _ _ (h hp)⟩
      rw [← Finset.sum_filter,hf]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hs := Finset.mem_powerset.mp ht
      have he : S.filter (fun p => p ∉ t) = S \ t := by ext p; simp
      rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hs,
        Nat.cast_sub (Finset.card_le_card hs)]

/-- The unsigned sum of decreasing edge differences depends only on
how many vertices of each rank lie on the short side. -/
theorem interior_pivot_flux (S : Finset ℕ) (f : Finset ℕ → ℚ) :
    (∑ p ∈ S, ∑ t ∈ (S.erase p).powerset, (f t - f (insert p t))) =
    ∑ t ∈ S.powerset, ((S.card:ℚ) - 2*t.card) * f t := by
  calc
    _ = 2 * (∑ p ∈ S, ∑ t ∈ (S.erase p).powerset, f t) -
        ∑ _p ∈ S, ∑ t ∈ S.powerset, f t := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have he : (∑ t ∈ S.powerset, f t) =
          (∑ t ∈ (S.erase p).powerset, f t) + ∑ t ∈ (S.erase p).powerset, f (insert p t) := by
        conv_lhs => rw [← Finset.insert_erase hp,Finset.sum_powerset_insert (Finset.notMem_erase _ _)]
      rw [he,Finset.sum_sub_distrib]
      ring
    _ = _ := by
      rw [interior_omit_count,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,
        Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring

theorem interior_omit_layer {S : Finset ℕ} {j : ℕ} (f : Finset ℕ → ℚ)
    (hc : S.card = 2*j+1) :
    (∑ p ∈ S, ∑ t ∈ (S.erase p).powersetCard j, f t) =
    ((j:ℚ)+1) * ∑ t ∈ S.powersetCard j, f t := by
  have h := interior_omit_count S (fun t => if t.card = j then f t else 0)
  simp only [mul_ite,mul_zero,← Finset.sum_filter,← Finset.powersetCard_eq_filter] at h
  rw [h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_powersetCard.mp ht).2,hc]
  push_cast
  ring

theorem interior_odd_middle {S : Finset ℕ} {j N : ℕ} (hc : S.card = 2*j+1)
    (hpos : ∀ p ∈ S, 0 < p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    ((S.powersetCard j).card:ℚ) ≤ 2 * (interiorMiddle N j S).card := by
  have hs : (∑ p ∈ S, ∑ _t ∈ (S.erase p).powersetCard j, (1:ℚ)) ≤
      2 * (∑ p ∈ S, ∑ t ∈ (S.erase p).powersetCard j,
        if (∏ r ∈ t, r) ≤ N then (1:ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have he : (S.erase p).card = 2*j := by
      rw [Finset.card_erase_of_mem hp,hc,Nat.add_sub_cancel]
    have hm : (∏ r ∈ S.erase p, r) < (N+1)*(N+1) := by
      apply lt_of_le_of_lt _ hu
      exact (Nat.le_mul_of_pos_left _ (hpos p hp)).trans_eq (Finset.mul_prod_erase S id hp)
    rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
        mul_one,mul_one,Finset.card_powersetCard,he]
    exact_mod_cast interior_half_middle he hm
  rw [interior_omit_layer _ hc, interior_omit_layer _ hc,← Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
    mul_left_comm (2:ℚ)] at hs
  exact le_of_mul_le_mul_left hs (by positivity : 0 < (j:ℚ)+1)

theorem interior_rank_flux {S : Finset ℕ} {j : ℕ} (hc : S.card = 2*j+1) :
    (∑ t ∈ S.powerset, ((S.card:ℚ)-2*t.card) * (if t.card ≤ j then 1 else 0)) =
    ((j:ℚ)+1)*(S.powersetCard j).card := by
  have h := interior_omit_layer (fun _ => (1:ℚ)) hc
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [← h,← interior_pivot_flux S (fun t => if t.card ≤ j then 1 else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.powersetCard_eq_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have he : p ∉ t := fun h1 => Finset.notMem_erase p S (Finset.mem_powerset.mp ht h1)
  rw [Finset.card_insert_of_notMem he]
  split_ifs <;> first | ring1 | (exfalso; grind only)

theorem interior_shadow_flux {S : Finset ℕ} (N : ℕ) (hs : ∀ p ∈ S, 0 < p) :
    (S.card : ℚ) * |fullShadowLow S N| ≤
    ∑ t ∈ S.powerset, ((S.card:ℚ)-2*t.card) * (if (∏ r ∈ t, r) ≤ N then 1 else 0) := by
  rw [← interior_pivot_flux S (fun t => if (∏ r ∈ t, r) ≤ N then 1 else 0),
    ← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  apply (shadow_divisor_weight_abs_le_pivot hp _).trans
  refine Finset.sum_le_sum fun t ht => ?_
  have he : p ∉ t := fun h1 => Finset.notMem_erase p S (Finset.mem_powerset.mp ht h1)
  rw [Finset.prod_insert he,abs_of_nonneg]
  have h := Nat.le_mul_of_pos_left (∏ r ∈ t, r) (hs p hp)
  split_ifs <;> norm_num
  exact (show ¬(∏ s ∈ t, s) ≤ N from by assumption) (h.trans (by assumption))

/-- All pivots together pay at most one unit per physical short
middle label. The product may be a strict divisor of the address. -/
theorem interior_unit_middle {S : Finset ℕ} {j N : ℕ}
    (hc : S.card = 2*j+1) (hpos : ∀ p ∈ S, 0 < p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    |fullShadowLow S N| ≤ (interiorMiddle N j S).card := by
  let f := fun t : Finset ℕ => if (∏ p ∈ t, p) ≤ N then (1:ℚ) else 0
  have he : ((S.card:ℚ)*|fullShadowLow S N|) + ((S.powersetCard j).card:ℚ) ≤
      ((j:ℚ)+1)*(S.powersetCard j).card + (interiorMiddle N j S).card := by
    apply (add_le_add_left (interior_shadow_flux N hpos) _).trans
    rw [← interior_rank_flux hc]
    have ht : ((S.powersetCard j).card:ℚ) =
        ∑ t ∈ S.powerset, if t.card = j then (1:ℚ) else 0 := by
      rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hm : ((interiorMiddle N j S).card:ℚ) =
        ∑ t ∈ S.powerset, if t.card = j then f t else 0 := by
      rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter]
      unfold interiorMiddle f
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [ht,hm,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold f
    rw [hc]
    push_cast
    by_cases ht : (∏ r ∈ t, r) ≤ N
    · simp only [ht,ite_true,add_le_add_iff_right]
      split
      · exact le_rfl
      · have h : j+1 ≤ t.card := Nat.lt_of_not_ge (by assumption)
        have h1 : (j:ℚ)+1 ≤ t.card := by exact_mod_cast h
        linarith
    · simp only [ite_eq_right ht,mul_zero,ite_self,zero_add,add_zero]
      by_cases h : t.card = j
      · rw [h,ite_eq_left rfl,ite_eq_left le_rfl]
        linarith
      · rw [ite_eq_right h]
        by_cases hm : t.card ≤ j
        · rw [ite_eq_left hm]
          have hm' : (t.card:ℚ) ≤ j := by exact_mod_cast hm
          linarith
        · rw [ite_eq_right hm,mul_zero]
  have hi := interior_odd_middle hc hpos hu
  have ht := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℚ) j)
  rw [hc] at he
  push_cast at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2*j + 1)
  linarith only [he,ht]

theorem interior_odd_physical {N j x : ℕ} (hu : x < (N+1)*(N+1))
    (hl : N*N < x) (hc : (sharpFrontierSources N x).card = 2*j+1) :
    |fullShadowLow (sharpFrontierSources N x) N| ≤
      (interiorMiddle N j (sharpFrontierSources N x)).card := by
  have hx := Nat.zero_lt_of_lt hl
  have hp := fun p (h : p ∈ sharpFrontierSources N x) => (Finset.mem_filter.mp h).2.1.pos
  apply interior_unit_middle hc hp
  have hs : sharpFrontierSources N x ⊆ x.primeFactors := by
    unfold sharpFrontierSources
    rw [← full_fold_proper_support hx hl.le]
    exact Finset.filter_subset _ _
  exact (Nat.le_of_dvd hx ((Finset.prod_dvd_prod_of_subset _ _ id hs).trans
    (Nat.prod_primeFactors_dvd x))).trans_lt hu

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
