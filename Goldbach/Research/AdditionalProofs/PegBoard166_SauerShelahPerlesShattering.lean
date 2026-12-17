import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #166 — Sauer–Shelah–Perles Lemma (1972) & Pajor’s Shattering Theorem (1985)

Pure discrete (`ℕ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of **Pajor’s Theorem (1985)** and the **Sauer–Shelah–Perles Lemma (1972)** (`TL` Proven Top-Level):

1. **Pajor’s Shattering Theorem (1985) (`pajor_shattering_lemma`):**
   For ANY finite set system `ℱ : Finset (Finset α)` over a ground set `U` (`∀ A ∈ ℱ, A ⊆ U`),
   the number of subsets `T ⊆ U` shattered by `ℱ` is at least `ℱ.card`:
     `ℱ.card ≤ (shatteredSets U ℱ).card`!
2. **Sauer–Shelah–Perles Lemma (1972) (`sauer_shelah_perles`):**
   If `ℱ ⊆ U.powerset` shatters NO subset of cardinality `d + 1` (VC-dimension `≤ d`), then:
     `ℱ.card ≤ ∑ i ∈ Finset.range (d + 1), U.card.choose i`!
3. **Exact Hamming-Ball Sharpness (`sauer_shelah_sharp_ball`):**
   The canonical Hamming ball `{A ∈ U.powerset | A.card ≤ d}` shatters no `(d + 1)`-subset and
   attains the exact cardinality `∑ i ∈ Finset.range (d + 1), U.card.choose i`.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint33

open Finset

section

variable {α : Type*} [DecidableEq α]

/-- A subset `T` is shattered by set system `ℱ` iff every subset `S ⊆ T` occurs as `A ∩ T` for
some `A ∈ ℱ`. -/
def Shatters (ℱ : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ S ∈ T.powerset, ∃ A ∈ ℱ, A ∩ T = S

instance instDecidableShatters (ℱ : Finset (Finset α)) (T : Finset α) : Decidable (Shatters ℱ T) := by
  unfold Shatters
  infer_instance

/-- All subsets `T ⊆ U` shattered by `ℱ`. -/
def shatteredSets (U : Finset α) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  U.powerset.filter (Shatters ℱ)

/-- Shattering is monotone in the set system `ℱ₁ ⊆ ℱ₂`. -/
theorem shatters_mono {ℱ₁ ℱ₂ : Finset (Finset α)} {T : Finset α}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : Shatters ℱ₁ T) : Shatters ℱ₂ T := fun S hS => by
  obtain ⟨A, hA, hEq⟩ := h S hS
  exact ⟨A, hsub hA, hEq⟩

/-- **Pajor’s Shattering Theorem (1985):**
for ANY ground set `U` and ANY set system `ℱ ⊆ U.powerset`, `ℱ.card ≤ (shatteredSets U ℱ).card`! -/
theorem pajor_shattering_lemma :
    ∀ (m : ℕ) (U : Finset α) (ℱ : Finset (Finset α)),
      ℱ.card = m → ℱ ⊆ U.powerset → ℱ.card ≤ (shatteredSets U ℱ).card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U ℱ hm hℱsub
    rcases le_or_gt ℱ.card 1 with hle1 | hge2
    · rcases Nat.eq_zero_or_pos ℱ.card with h0 | h1
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨A, hA⟩ := Finset.card_pos.mp h1
        have hemp_mem : (∅ : Finset α) ∈ shatteredSets U ℱ := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), fun S hS => ?_⟩
          have hS0 : S = ∅ := subset_empty.mp (mem_powerset.mp hS)
          exact ⟨A, hA, by rw [hS0, inter_empty]⟩
        have hpos : 1 ≤ (shatteredSets U ℱ).card := Finset.card_pos.mpr ⟨∅, hemp_mem⟩
        linarith
    · -- `ℱ.card ≥ 2`, so pick two distinct sets `A ≠ B ∈ ℱ` and a separating coordinate `x ∈ U`!
      obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp hge2
      have hsymm_ne : (A \ B ∪ B \ A).Nonempty := by
        by_contra hemp
        have h0 := Finset.not_nonempty_iff_eq_empty.mp hemp
        have h1 : A \ B = ∅ := subset_empty.mp (subset_union_left.trans (subset_of_eq h0))
        have h2 : B \ A = ∅ := subset_empty.mp (subset_union_right.trans (subset_of_eq h0))
        exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h1) (sdiff_eq_empty_iff_subset.mp h2))
      obtain ⟨x, hx⟩ := hsymm_ne
      have hxU : x ∈ U := by
        rcases mem_union.mp hx with hx1 | hx2
        · exact mem_powerset.mp (hℱsub hA) (mem_sdiff.mp hx1).1
        · exact mem_powerset.mp (hℱsub hB) (mem_sdiff.mp hx2).1
      set ℱ₀ := ℱ.filter fun S => x ∉ S
      set ℱ₁ := ℱ.filter fun S => x ∈ S
      have hℱ₀_ne : ℱ₀.Nonempty := by
        rcases mem_union.mp hx with hx1 | hx2
        · exact ⟨B, mem_filter.mpr ⟨hB, (mem_sdiff.mp hx1).2⟩⟩
        · exact ⟨A, mem_filter.mpr ⟨hA, (mem_sdiff.mp hx2).2⟩⟩
      have hℱ₁_ne : ℱ₁.Nonempty := by
        rcases mem_union.mp hx with hx1 | hx2
        · exact ⟨A, mem_filter.mpr ⟨hA, (mem_sdiff.mp hx1).1⟩⟩
        · exact ⟨B, mem_filter.mpr ⟨hB, (mem_sdiff.mp hx2).1⟩⟩
      have hpart : ℱ₀.card + ℱ₁.card = ℱ.card := by
        have hu : ℱ₀ ∪ ℱ₁ = ℱ := by
          ext S; simp only [ℱ₀, ℱ₁, mem_union, mem_filter]; tauto
        have hd : Disjoint ℱ₀ ℱ₁ := by
          rw [Finset.disjoint_left]; intro S h0 h1
          exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
        rw [← card_union_of_disjoint hd, hu]
      have h0lt : ℱ₀.card < m := by have := card_pos.mpr hℱ₁_ne; linarith
      have h1lt : ℱ₁.card < m := by have := card_pos.mpr hℱ₀_ne; linarith
      have ih0 := ih ℱ₀.card h0lt U ℱ₀ rfl ((filter_subset _ _).trans hℱsub)
      have ih1 := ih ℱ₁.card h1lt U ℱ₁ rfl ((filter_subset _ _).trans hℱsub)
      set S₀ := shatteredSets U ℱ₀
      set S₁ := shatteredSets U ℱ₁
      -- Every `T ∈ S₀ ∪ S₁` does NOT contain `x` (since all sets in `ℱ₀` omit `x` and all in `ℱ₁` contain `x`).
      have hx_not_S₀ : ∀ T ∈ S₀, x ∉ T := by
        intro T hT hxT
        obtain ⟨C, hC, hEq⟩ := (mem_filter.mp hT).2 {x} (mem_powerset.mpr (singleton_subset_iff.mpr hxT))
        have hxC : x ∈ C := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).1
        exact (mem_filter.mp hC).2 hxC
      have hx_not_S₁ : ∀ T ∈ S₁, x ∉ T := by
        intro T hT hxT
        obtain ⟨C, hC, hEq⟩ := (mem_filter.mp hT).2 ∅ (mem_powerset.mpr (empty_subset T))
        have hxC : x ∈ C := (mem_filter.mp hC).2
        have hx_int : x ∈ C ∩ T := mem_inter.mpr ⟨hxC, hxT⟩
        rw [hEq] at hx_int
        exact notMem_empty x hx_int
      -- Both `S₀ ∪ S₁` and `(S₀ ∩ S₁).image (insert x)` lie inside `shatteredSets U ℱ` and are disjoint!
      have hsub_u : S₀ ∪ S₁ ⊆ shatteredSets U ℱ := by
        intro T hT
        rcases mem_union.mp hT with h0 | h1
        · obtain ⟨hTU, hsh⟩ := mem_filter.mp h0
          exact mem_filter.mpr ⟨hTU, shatters_mono (filter_subset _ _) hsh⟩
        · obtain ⟨hTU, hsh⟩ := mem_filter.mp h1
          exact mem_filter.mpr ⟨hTU, shatters_mono (filter_subset _ _) hsh⟩
      have hsub_i : (S₀ ∩ S₁).image (insert x) ⊆ shatteredSets U ℱ := by
        intro W hW
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hW
        obtain ⟨hT0, hT1⟩ := mem_inter.mp hT
        have hxT : x ∉ T := hx_not_S₀ T hT0
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxU (mem_powerset.mp (mem_filter.mp hT0).1)), ?_⟩
        intro R hR
        have hRT : R.erase x ⊆ T := by
          intro y hy
          obtain ⟨hyne, hyR⟩ := mem_erase.mp hy
          rcases mem_insert.mp (mem_powerset.mp hR hyR) with rfl | hyT
          · exact (hyne rfl).elim
          · exact hyT
        by_cases hxR : x ∈ R
        · obtain ⟨C, hC1, hEq⟩ := (mem_filter.mp hT1).2 (R.erase x) (mem_powerset.mpr hRT)
          refine ⟨C, (mem_filter.mp hC1).1, ?_⟩
          have hxC : x ∈ C := (mem_filter.mp hC1).2
          ext y
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hyC, rfl | hyT⟩
            · exact hxR
            · have hy_int : y ∈ C ∩ T := mem_inter.mpr ⟨hyC, hyT⟩
              rw [hEq] at hy_int
              exact (mem_erase.mp hy_int).2
          · intro hyR
            by_cases hyx : y = x
            · subst hyx; exact ⟨hxC, Or.inl rfl⟩
            · have hy_er : y ∈ R.erase x := mem_erase.mpr ⟨hyx, hyR⟩
              rw [← hEq] at hy_er
              exact ⟨(mem_inter.mp hy_er).1, Or.inr (mem_inter.mp hy_er).2⟩
        · obtain ⟨C, hC0, hEq⟩ := (mem_filter.mp hT0).2 (R.erase x) (mem_powerset.mpr hRT)
          refine ⟨C, (mem_filter.mp hC0).1, ?_⟩
          have hxnotC : x ∉ C := (mem_filter.mp hC0).2
          ext y
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hyC, rfl | hyT⟩
            · exact (hxnotC hyC).elim
            · have hy_int : y ∈ C ∩ T := mem_inter.mpr ⟨hyC, hyT⟩
              rw [hEq] at hy_int
              exact (mem_erase.mp hy_int).2
          · intro hyR
            have hyx : y ≠ x := fun h => hxR (h ▸ hyR)
            have hy_er : y ∈ R.erase x := mem_erase.mpr ⟨hyx, hyR⟩
            rw [← hEq] at hy_er
            exact ⟨(mem_inter.mp hy_er).1, Or.inr (mem_inter.mp hy_er).2⟩
      have hdisj : Disjoint (S₀ ∪ S₁) ((S₀ ∩ S₁).image (insert x)) := by
        rw [Finset.disjoint_left]
        intro W hWu hWi
        obtain ⟨T, _, rfl⟩ := mem_image.mp hWi
        have hxW : x ∈ insert x T := mem_insert_self x T
        rcases mem_union.mp hWu with h0 | h1
        · exact hx_not_S₀ _ h0 hxW
        · exact hx_not_S₁ _ h1 hxW
      have hinj : Set.InjOn (insert x) ((S₀ ∩ S₁ : Finset (Finset α)) : Set (Finset α)) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have hx1 : x ∉ T₁ := hx_not_S₀ T₁ (mem_inter.mp (mem_coe.mp hT₁)).1
        have hx2 : x ∉ T₂ := hx_not_S₀ T₂ (mem_inter.mp (mem_coe.mp hT₂)).1
        have h1 := congrArg (fun S => S.erase x) heq
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
      have hcard_img : ((S₀ ∩ S₁).image (insert x)).card = (S₀ ∩ S₁).card :=
        Finset.card_image_of_injOn hinj
      have hcard_ui : (S₀ ∪ S₁).card + (S₀ ∩ S₁).card = S₀.card + S₁.card :=
        Finset.card_union_add_card_inter S₀ S₁
      have htot : (S₀ ∪ S₁).card + ((S₀ ∩ S₁).image (insert x)).card ≤ (shatteredSets U ℱ).card := by
        rw [← card_union_of_disjoint hdisj]
        exact card_le_card (union_subset hsub_u hsub_i)
      linarith

/-- Exact cardinality of the Hamming ball `{T ∈ U.powerset | T.card ≤ d}` equals
`∑ i ∈ range (d + 1), U.card.choose i`. -/
theorem card_powerset_card_le (U : Finset α) (d : ℕ) :
    (U.powerset.filter fun T => T.card ≤ d).card =
      ∑ i ∈ Finset.range (d + 1), U.card.choose i := by
  have hbiu : U.powerset.filter (fun T => T.card ≤ d) =
      (Finset.range (d + 1)).biUnion (fun i => U.powersetCard i) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hTU, hle⟩
      exact ⟨T.card, Nat.lt_succ_of_le hle, hTU, rfl⟩
    · rintro ⟨i, hi, hTU, hcard⟩
      exact ⟨hTU, hcard ▸ Nat.le_of_lt_succ hi⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (d + 1))) (fun i => U.powersetCard i) := by
    intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hTi hTj
    exact hne ((mem_powersetCard.mp hTi).2.symm.trans (mem_powersetCard.mp hTj).2)
  rw [hbiu, Finset.card_biUnion hdisj]
  refine sum_congr rfl fun i _ => Finset.card_powersetCard i U

/-- **Sauer–Shelah–Perles Lemma (1972) (`TL` Proven Top-Level):**
if `ℱ ⊆ U.powerset` shatters NO subset of size `> d` (equivalently, no subset of size `d + 1`),
then:
  `ℱ.card ≤ ∑ i ∈ Finset.range (d + 1), U.card.choose i`! -/
theorem sauer_shelah_perles {U : Finset α} {ℱ : Finset (Finset α)} {d : ℕ}
    (hℱsub : ℱ ⊆ U.powerset)
    (hvc : ∀ T ⊆ U, T.card = d + 1 → ¬ Shatters ℱ T) :
    ℱ.card ≤ ∑ i ∈ Finset.range (d + 1), U.card.choose i := by
  have hsh_sub : shatteredSets U ℱ ⊆ U.powerset.filter (fun T => T.card ≤ d) := by
    intro T hT
    obtain ⟨hTU, hsh⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨hTU, ?_⟩
    by_contra hgt
    have hge : d + 1 ≤ T.card := Nat.lt_of_not_ge hgt
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hge
    apply hvc T' (hT'sub.trans (mem_powerset.mp hTU)) hT'card
    intro S hS
    obtain ⟨A, hA, hEq⟩ := hsh S (mem_powerset.mpr ((mem_powerset.mp hS).trans hT'sub))
    refine ⟨A, hA, ?_⟩
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨hxA, hxT'⟩
      have hx_int : x ∈ A ∩ T := mem_inter.mpr ⟨hxA, hT'sub hxT'⟩
      rwa [hEq] at hx_int
    · intro hxS
      have hx_int : x ∈ A ∩ T := hEq.symm ▸ hxS
      exact ⟨(mem_inter.mp hx_int).1, mem_powerset.mp hS hxS⟩
  calc ℱ.card
      ≤ (shatteredSets U ℱ).card := pajor_shattering_lemma ℱ.card U ℱ rfl hℱsub
    _ ≤ (U.powerset.filter fun T => T.card ≤ d).card := card_le_card hsh_sub
    _ = ∑ i ∈ Finset.range (d + 1), U.card.choose i := card_powerset_card_le U d

/-- **Exact Sharpness of Sauer–Shelah–Perles (Hamming Ball `{A ⊆ U | |A| ≤ d}`):**
achieves exact equality `∑ i ∈ range (d + 1), U.card.choose i` while shattering NO `(d + 1)`-set! -/
theorem sauer_shelah_sharp_ball (U : Finset α) (d : ℕ) :
    let ℬ := U.powerset.filter fun A => A.card ≤ d
    ℬ ⊆ U.powerset ∧
      (∀ T ⊆ U, T.card = d + 1 → ¬ Shatters ℬ T) ∧
      ℬ.card = ∑ i ∈ Finset.range (d + 1), U.card.choose i := by
  intro ℬ
  refine ⟨filter_subset _ _, ?_, card_powerset_card_le U d⟩
  intro T _ hTcard hsh
  obtain ⟨A, hA, hEq⟩ := hsh T (mem_powerset.mpr Subset.rfl)
  have hTA : T ⊆ A := fun x hx => (mem_inter.mp (hEq.symm ▸ hx)).1
  have hle : T.card ≤ A.card := card_le_card hTA
  have hAd : A.card ≤ d := (mem_filter.mp hA).2
  linarith

end
end ExactFlickerTheorem.Research.PegBoardSprint33
