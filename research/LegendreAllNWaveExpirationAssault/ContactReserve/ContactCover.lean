import ContactEnds

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

/-- A label j can specify both a divisor and any slice of its cofactor column. -/
def contactRim {ι : Type} (J : Finset ι) (X : ι → Finset ℕ) (M : ℕ) :=
  J.biUnion fun j => contactEnds (X j) M

/-- Each marked row survives this test if even one of its columns has M
    other addresses on each side of it, in that very same column. -/
def contactInterior {ι : Type} (J : Finset ι) (X : ι → Finset ℕ) (M : ℕ) :=
  J.biUnion fun j => X j \ contactEnds (X j) M

variable {ι : Type} {J : Finset ι} {X : ι → Finset ℕ} {M x : ℕ}

theorem contact_interior_iff :
    x ∈ contactInterior J X M ↔
      ∃ j ∈ J, x ∈ X j ∧ M ≤ ((X j).filter (· < x)).card ∧
        M ≤ ((X j).filter (x < ·)).card := by
  simp only [contactInterior,mem_biUnion,mem_sdiff,contactEnds,mem_filter]
  simp only [not_and,not_or,not_lt]
  exact exists_congr fun j => and_congr_right fun _ => and_congr_right
    fun h => ⟨fun f => f h,fun hh _ => hh⟩

theorem contact_rim_clip (J : Finset ι) (X : ι → Finset ℕ) (M : ℕ) :
    (contactRim J X M).card ≤ ∑ j ∈ J, min (2*M) (X j).card := by
  unfold contactRim
  refine card_biUnion_le.trans_eq ?_
  exact sum_congr rfl fun _ _ => contact_ends_exact ..

theorem contact_rim_price (J : Finset ι) (X : ι → Finset ℕ) (M : ℕ) :
    (contactRim J X M).card ≤ 2*M*J.card := by
  refine (contact_rim_clip J X M).trans ?_
  exact (sum_le_sum (s := J) (g := fun _ => 2*M) (fun _ _ => min_le_left ..)).trans_eq
    (by rw [sum_const,smul_eq_mul,mul_comm])

/-- Subtracting only the rim keeps overlaps of different labels at the
    same physical address. No uniqueness assumption on the owner is needed. -/
theorem contact_cover_exact {A : Finset ℕ}
    (hh : ∀ x ∈ A, ¬ x.Prime ↔ ∃ j ∈ J, x ∈ X j) (M : ℕ) :
    A \ contactInterior J X M =
      (A.filter Nat.Prime) ∪ ((A ∩ contactRim J X M) \ contactInterior J X M) := by
  ext x
  simp only [mem_sdiff,mem_union,mem_filter,mem_inter,contactRim,mem_biUnion]
  constructor
  · rintro ⟨hx,hn⟩
    by_cases hp : x.Prime
    · exact Or.inl ⟨hx,hp⟩
    obtain ⟨j,hj,he⟩ := (hh x hx).mp hp
    exact Or.inr ⟨⟨hx,j,hj,by
      by_contra h
      exact hn (mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨he,h⟩⟩)⟩,hn⟩
  · rintro (⟨hx,hp⟩|⟨⟨hx,_⟩,hn⟩)
    · refine ⟨hx,fun hn => ?_⟩
      obtain ⟨j,hj,he,_⟩ := contact_interior_iff.mp hn
      exact (hh x hx).mpr ⟨j,hj,he⟩ hp
    · exact ⟨hx,hn⟩

theorem contact_cover_bounds {A : Finset ℕ}
    (hh : ∀ x ∈ A, ¬ x.Prime ↔ ∃ j ∈ J, x ∈ X j) (M : ℕ) :
    (A.filter Nat.Prime).card ≤ (A \ contactInterior J X M).card ∧
    (A \ contactInterior J X M).card ≤
      (A.filter Nat.Prime).card + 2*M*J.card := by
  rw [contact_cover_exact hh M]
  exact ⟨card_le_card subset_union_left, (card_union_le ..).trans
    (Nat.add_le_add_left ((card_le_card (sdiff_subset.trans inter_subset_right)).trans
      (contact_rim_price ..)) _)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
