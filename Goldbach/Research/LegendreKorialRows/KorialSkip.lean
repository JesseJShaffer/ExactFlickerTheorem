import Goldbach.Research.LegendreKorialRows.KorialCompletion
import Goldbach.Research.LegendreKorialRows.KorialStep

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {D S B : Finset ℕ} {b x j N U : ℕ}
variable {A : Finset ℕ} {m : ℕ}

/-- Exchange only the factors outside the common core. -/
theorem replacement_product_le (hm : 1 ≤ m) (hc : A.card ≤ B.card)
    (ha : ∀ p ∈ A, p ∉ B → p ≤ m) (hb : ∀ p ∈ B, p ∉ A → m ≤ p) :
    rayProduct A ≤ rayProduct B := by
  have ia : A ∩ B ⊆ A := inter_subset_left
  have ib : A ∩ B ⊆ B := inter_subset_right
  have he : (A \ (A ∩ B)).card ≤ (B \ (A ∩ B)).card := by
    rw [card_sdiff_of_subset ia,card_sdiff_of_subset ib]
    exact Nat.sub_le_sub_right hc _
  have h : rayProduct (A \ (A ∩ B)) ≤ rayProduct (B \ (A ∩ B)) := by
    calc
      _ ≤ ∏ _p ∈ A \ (A ∩ B), m := by
        refine prod_le_prod fun p h => ?_
        obtain ⟨hp,ht⟩ := mem_sdiff.mp h
        exact ha p hp fun h => ht (mem_inter.mpr ⟨hp,h⟩)
      _ ≤ ∏ _p ∈ B \ (A ∩ B), m := by
        rw [prod_const,prod_const]
        exact Nat.pow_le_pow_right hm he
      _ ≤ _ := by
        refine prod_le_prod fun p h => ?_
        obtain ⟨hp,ht⟩ := mem_sdiff.mp h
        exact hb p hp fun h => ht (mem_inter.mpr ⟨h,hp⟩)
  have ht := Nat.mul_le_mul_right (rayProduct (A ∩ B)) h
  unfold rayProduct at *
  rwa [prod_sdiff ia,prod_sdiff ib] at ht

/-- Start with the mandatory bundle S. Append the cheapest unused
contributors up through m, stopping when even the next one cannot fit. -/
theorem skip_completion_exact (hm : 1 ≤ m) (hs : S ⊆ A) (ha : A ⊆ D)
    (hfit : rayProduct A ≤ U) (hlo : ∀ p ∈ A, p ∉ S → p ≤ m)
    (hhi : ∀ p ∈ D, p ∉ A → m ≤ p ∧ U < rayProduct A * p) :
    completionRank D U S = A.card := by
  refine le_antisymm (Finset.sup_le ?_) (completion_step ha hs hfit)
  intro B h
  obtain ⟨hd,hb,hu⟩ := mem_filter.mp h
  by_contra! hc
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card hc
  have he : A.card ≤ (B.erase p).card := by
    rw [card_erase_of_mem hp]
    exact Nat.le_sub_one_of_lt hc
  have hi := mem_powerset.mp hd
  have hv : rayProduct A ≤ rayProduct (B.erase p) := by
    refine replacement_product_le hm he (fun q hq h => hlo q hq ?_)
      (fun q hq h => (hhi q (hi (mem_erase.mp hq).2) h).1)
    intro hq'
    exact h (mem_erase.mpr ⟨fun he => hp' (he ▸ hq),hb hq'⟩)
  apply (hhi p (hi hp) hp').2.not_ge
  refine (Nat.mul_le_mul_right p hv).trans ?_
  unfold rayProduct
  rwa [prod_erase_mul _ _ hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
