module

public import DualCrossing

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def dualFee (A h : ℕ) : ℚ := if h ≤ A then h else 0

theorem dual_fee_pos (A h : ℕ) : 0 ≤ dualFee A h := by
  unfold dualFee
  split <;> positivity

theorem dual_labels {x q r : ℕ} (hx : 0 < x) (A : ℕ)
    (hq : q ∈ x.primeFactors) (hr : r ∈ x.primeFactors.erase q) :
    (∑ t ∈ ((x.primeFactors.erase q).erase r).powerset,
        dualFee A (q*(r*rayProduct t))) ≤ packedSum A x := by
  let T := (x.primeFactors.erase q).erase r
  let f (t : Finset ℕ) := q*(r*rayProduct t)
  have hq' := (Nat.prime_of_mem_primeFactors hq).pos
  have hr' := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos
  have ht {t : Finset ℕ} (h : t ∈ T.powerset) : t ⊆ x.primeFactors :=
    (Finset.mem_powerset.mp h).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hf : Set.InjOn f (T.powerset : Set (Finset ℕ)) := by
    intro s h t h' he
    have hh := Nat.eq_of_mul_eq_mul_left hr' (Nat.eq_of_mul_eq_mul_left hq'
      (show q*(r*rayProduct s)=q*(r*rayProduct t) from he))
    exact ray_quotient_inj hx (Finset.mem_powerset.mpr (ht h))
      (Finset.mem_powerset.mpr (ht h')) (congrArg (fun d => x/d) hh)
  have him : (T.powerset.image f).filter (fun h => h ≤ A) ⊆ packedLabels A x := by
    intro h hh
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hh
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hi
    have he : insert r t ⊆ x.primeFactors.erase q :=
      Finset.insert_subset hr ((Finset.mem_powerset.mp h).trans (Finset.erase_subset _ _))
    have hg : insert q (insert r t) ⊆ x.primeFactors :=
      Finset.insert_subset hq (he.trans (Finset.erase_subset _ _))
    have hw := ray_product_label hx (Finset.mem_powerset.mpr hg)
    have hb : rayProduct (insert q (insert r t)) = f t := by
      unfold rayProduct f
      rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp (he h)).1 rfl),
        Finset.prod_insert (fun h' => (Finset.mem_erase.mp (Finset.mem_powerset.mp h h')).1 rfl)]
      rfl
    rw [hb] at hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw.2.1,hd⟩,hw.1⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg him (f:=fun h : ℕ => (h:ℚ))
    (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.sum_filter,Finset.sum_image hf] at hs
  exact hs

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
