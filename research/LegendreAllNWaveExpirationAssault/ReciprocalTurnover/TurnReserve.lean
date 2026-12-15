import TurnSlides
import TurnPrefix
import TurnCompensation
import TurnResidual
import TurnReturn

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {S : Finset ℕ} {b M N j : ℕ}

/-- The pronic prefix has a free column at the head itself. This works
    whether b is prime or composite. No multiplicity has been rounded. -/
theorem pronic_slide_columns (hs : S ⊆ gapPrimes b N.sqrt) (h1 : 1 ≤ b)
    (hm : 2*M = b*(b+1)) (hj : j < M) :
    ((insert b S : Finset ℕ) : Set ℕ).PairwiseDisjoint (strikeOn (Ioc j (M+j))) := by
  rw [coe_insert,Set.pairwiseDisjoint_insert]
  have hu : M+j < b*(b+1) := by linarith
  constructor
  · exact (prefix_disjoint (z := M+j) (by nlinarith) hs).mono
      (fun _ => filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le j) le_rfl))
  intro p hp _
  obtain ⟨hi,pp⟩ := mem_filter.mp (hs hp)
  have hl := (mem_Ioc.mp hi).1
  have hcop := (pp.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge (Nat.le_of_dvd h1 hd))).symm
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨ha,hc⟩ := mem_Ioc.mp hx
  have hle := Nat.le_of_dvd (Nat.zero_lt_of_lt ha)
    (hcop.mul_dvd_of_dvd_of_dvd hd (mem_filter.mp hy).2)
  exact hu.not_ge (((Nat.mul_le_mul_left b hl).trans hle).trans hc)

theorem pronic_slide_pack (hs : S ⊆ gapPrimes b N.sqrt) (h1 : 1 ≤ b)
    (hm : 2*M = b*(b+1)) :
    ∑ p ∈ insert b S, prefixSlides M p ≤ (M:ℤ)^2 := by
  unfold prefixSlides
  rw [sum_comm,show (M:ℤ)^2 = ∑ _ ∈ range M, (M:ℤ) by rw [sum_const,nsmul_eq_mul,card_range,sq]]
  apply sum_le_sum
  intro i hi
  have he := pronic_slide_columns hs h1 hm (mem_range.mp hi)
  have ht : (insert b S).biUnion (strikeOn (Ioc i (M+i))) ⊆ Ioc i (M+i) := by
    intro x hx
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have hl := card_le_card ht
  rw [card_biUnion he,Nat.card_Ioc,Nat.add_sub_cancel] at hl
  exact_mod_cast hl

theorem pronic_slide_slack (hs : S ⊆ gapPrimes b N.sqrt) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    ∑ p ∈ insert b S, p < b*(b+1)^2 := by
  have he : insert b S ⊆ range (N.sqrt+1) := by
    intro p hp
    rw [mem_range,Nat.lt_succ_iff]
    rcases mem_insert.mp hp with h|h
    · exact h.symm ▸ hc
    exact (mem_Ioc.mp (mem_filter.mp (hs h)).1).2
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun i => i) he (fun _ _ _ => Nat.zero_le _)
  refine lt_of_le_of_lt hl ?_
  have hu := sum_range_id_mul_two (N.sqrt+1)
  rw [Nat.add_sub_cancel] at hu
  have hw := (Nat.sqrt_le N).trans_lt hb
  rcases Nat.eq_or_lt_of_le h1 with h|h
  · subst b
    have hf : N.sqrt ≤ 2 := le_of_not_gt fun h' => by nlinarith
    nlinarith
  have hh := (outer_cut_ge N).trans_lt (cube_separation hb)
  have hs' := Nat.mul_le_mul_right ((b+1)^2) (show b+2 ≤ 2*b by linarith)
  nlinarith only [hu,hw,hh,hs']

theorem pronic_room (hs : S ⊆ gapPrimes b N.sqrt) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (hm : 2*M = b*(b+1)) :
    ∑ q ∈ S, (4*prefixSlides M q + q) < 4*(M:ℤ)^2 := by
  have hm' : 2*(M:ℤ) = (b:ℤ)*(b+1) := by exact_mod_cast hm
  have hpos : 0 < (b:ℤ) := by exact_mod_cast h1
  have hv : (b:ℤ)*(b+1)^2 ≤ 4*prefixSlides M b + b := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (2*(M:ℤ))^2 := by rw [hm'];ring
      _ = 4*(M:ℤ)^2 := by ring
      _ ≤ _ := slide_pincer h1 M
  have hi : b ∉ S := fun h => (mem_Ioc.mp (mem_filter.mp (hs h)).1).1.false
  have hl : ∑ p ∈ insert b S, (p:ℤ) < (b:ℤ)*(b+1)^2 :=
    by rw [← Nat.cast_sum]; exact_mod_cast pronic_slide_slack hs hb h1 hc
  have ht := pronic_slide_pack hs h1 hm
  rw [sum_insert hi] at hl ht
  rw [sum_add_distrib,← mul_sum]
  linarith only [hl,ht,hv]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
