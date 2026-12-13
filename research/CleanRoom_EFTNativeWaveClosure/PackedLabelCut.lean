module

public import PackedSquareTotal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def packedLabels (N u : ℕ) := (Finset.Icc 1 N).filter (fun d => d ∣ u)

def packedSum (N u : ℕ) : ℚ := ∑ d ∈ packedLabels N u,(d:ℚ)

theorem packed_image_sum {S : Finset ℕ} {u N q : ℕ}
    (hu : 0 < u) (hN : u ≤ N) (hs : S ⊆ u.primeFactors) (hq : q ∈ S) :
    (∑ t ∈ (S.erase q).powerset, (↑(q*rayProduct t):ℚ)) ≤ packedSum N u := by
  have hq' := (Nat.prime_of_mem_primeFactors (hs hq)).pos
  let f (t : Finset ℕ) := q*rayProduct t
  have ht {t : Finset ℕ} (h : t ∈ (S.erase q).powerset) : t ⊆ u.primeFactors :=
    (Finset.mem_powerset.mp h).trans ((Finset.erase_subset _ _).trans hs)
  have hf : Set.InjOn f ((S.erase q).powerset : Set (Finset ℕ)) := by
    intro s h t h' he
    have hh := Nat.eq_of_mul_eq_mul_left hq' (show q*rayProduct s=q*rayProduct t from he)
    exact ray_quotient_inj hu (Finset.mem_powerset.mpr (ht h))
      (Finset.mem_powerset.mpr (ht h')) (congrArg (fun d => u/d) hh)
  have he : (S.erase q).powerset.image f ⊆ packedLabels N u := by
    intro d hd'
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hd'
    have ha : insert q t ⊆ u.primeFactors := Finset.insert_subset (hs hq) (ht h)
    have hd := ray_product_label hu (Finset.mem_powerset.mpr ha)
    have hb : rayProduct (insert q t) = f t := by
      unfold rayProduct f
      rw [Finset.prod_insert (fun hq => (Finset.mem_erase.mp (Finset.mem_powerset.mp h hq)).1 rfl)]
      rfl
    rw [hb] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd.2.1,(Nat.le_of_dvd hu hd.1).trans hN⟩,hd.1⟩
  unfold packedSum
  have h := Finset.sum_le_sum_of_subset_of_nonneg he (f:=fun d : ℕ => (d:ℚ))
    (fun i _ _ => by positivity)
  rw [Finset.sum_image hf] at h
  exact h


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
