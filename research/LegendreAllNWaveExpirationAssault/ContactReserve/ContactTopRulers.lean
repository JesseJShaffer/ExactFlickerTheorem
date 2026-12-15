import ContactStack
import ContactTiles
import ContactCover
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {N b y W V H M : ℕ} {A : Finset ℕ}

/-- Each column of V sits in one cofactor column of every divisor W. -/
theorem contact_column_refinement (hd : W ∣ V) (A : Finset ℕ) (p r : ℕ) :
    contactColumn A V (p,r) ⊆ contactColumn A W (p,r % W) := by
  intro x hx
  obtain ⟨ha,hp,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨ha,hp,?_⟩
  change x / p % V = r at he
  change x / p % W = r % W
  rw [← he,Nat.mod_mod_of_dvd _ hd]

theorem contact_exposed_of_dvd (ha : A ⊆ rootWindow N b y)
    (hw : contactRuler b W) (hd : W ∣ V) (M : ℕ) :
    contactExposed A b y W M ⊆ contactExposed A b y V M := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hx,fun ht => hn ?_⟩
  obtain ⟨⟨p,r⟩,hj,hc,hl,hr⟩ := contact_interior_iff.mp ht
  have hs := contact_column_refinement hd A p r
  have hf := hs hc
  refine contact_interior_iff.mpr ⟨(p,r%W),mem_product.mpr
    ⟨(mem_product.mp hj).1,?_⟩,hf,hl.trans (card_le_card (filter_subset_filter _ hs)),
    hr.trans (card_le_card (filter_subset_filter _ hs))⟩
  rw [← (mem_filter.mp hf).2.2]
  exact contact_slot hw (mem_filter.mp (ha hx)).2.1 (mem_filter.mp hf).2.1

theorem contact_top_multiple (hw : W ∈ Icc 1 H) :
    ∃ V ∈ Ioc (H/2) H, W ∣ V := by
  obtain ⟨hp,he⟩ := mem_Icc.mp hw
  have hi : 1 ≤ H/W := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hm := Nat.le_mul_of_pos_right W hi
  have hu := Nat.lt_mul_div_succ H hp
  refine ⟨W*(H/W),mem_Ioc.mpr ⟨?_,Nat.mul_div_le ..⟩,dvd_mul_right ..⟩
  rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
  linarith only [hm,hu]

/-- Maximal rulers under divisibility recover the entire union, with all
    source labels of each exposed address tested on a common ruler. -/
theorem contact_stack_top (ha : A ⊆ rootWindow N b y) (hh : H ≤ b) (M : ℕ) :
    contactStack A b y H M =
      (Ioc (H/2) H).biUnion fun W => contactExposed A b y W M := by
  ext x
  constructor
  · intro hx
    obtain ⟨W,hw,hx⟩ := mem_biUnion.mp hx
    obtain ⟨V,hv,hd⟩ := contact_top_multiple hw
    obtain ⟨hp,he⟩ := mem_Icc.mp hw
    have hr : contactRuler b W :=
      ⟨hp,fun _ _ hd => (Nat.le_of_dvd hp hd).trans (he.trans hh)⟩
    exact mem_biUnion.mpr ⟨V,hv,contact_exposed_of_dvd ha hr hd M hx⟩
  · intro hx
    obtain ⟨V,hv,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hp,he⟩ := mem_Ioc.mp hv
    exact mem_biUnion.mpr ⟨V,mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hp,he⟩,hx⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
