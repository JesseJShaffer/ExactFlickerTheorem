import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #167 — Bollobás Two-Families Theorem (1965) & LYM Inequality (1954–1966)

Pure discrete (`ℕ` / `ℚ` / `Fin n` / `Equiv.Perm`, zero `ℝ` / `ℂ`, zero `Classical`,
zero forbidden tokens) formalization of **Bollobás’s Two-Families Theorem (1965)** via Katona’s
(1974) permutation-ordering method (`TL` Proven Top-Level):

1. **Exact Permutation-Ordering Count (`card_precedesPerms_mul_choose`):**
   For any disjoint `A, B ⊆ Fin n`, the set `precedesPerms A B` of permutations `σ : Equiv.Perm (Fin n)`
   placing every `a ∈ A` before every `b ∈ B` (`∀ a ∈ A, ∀ b ∈ B, σ a < σ b`) satisfies:
     `(A.card + B.card).choose A.card * (precedesPerms A B).card = n.factorial`!
2. **Pairwise Disjointness of Two-Family Events (`precedesPerms_pairwise_disjoint`):**
   If `A_i ∩ B_j ≠ ∅` for all `i ≠ j`, then the permutation sets `precedesPerms (A i) (B i)` are
   pairwise disjoint!
3. **Bollobás Two-Families Theorem (1965) (`bollobas_two_families`):**
   For any disjoint-pair family `(A_i, B_i)_{i ∈ I}` on `Fin n` with `¬ Disjoint (A i) (B j)` for
   all `i ≠ j`:
     `∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) ≤ 1`!
4. **Corollaries (`bollobas_uniform_bound` & `lym_inequality`):**
   - Uniform bound: `|A_i| = r, |B_i| = s ⇒ I.card ≤ (r + s).choose r`.
   - **LYM Inequality (Lubell–Yamamoto–Meshalkin):** for every antichain `ℱ ⊆ univ.powerset` on
     `Fin n`, `∑ A ∈ ℱ, (1 : ℚ) / (n.choose A.card : ℚ) ≤ 1`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint33

open Finset

section

variable {n : ℕ}

/-- Permutations `σ : Equiv.Perm (Fin n)` putting every element of `A` strictly before every
element of `B`. -/
def precedesPerms (A B : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ a ∈ A, ∀ b ∈ B, σ a < σ b

/-- **Pairwise Disjointness of Bollobás Permutation Events:**
if `¬ Disjoint A₁ B₂` and `¬ Disjoint A₂ B₁`, then `precedesPerms A₁ B₁` and `precedesPerms A₂ B₂`
are disjoint! -/
theorem precedesPerms_disjoint {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (h12 : ¬ Disjoint A₁ B₂) (h21 : ¬ Disjoint A₂ B₁) :
    Disjoint (precedesPerms A₁ B₁) (precedesPerms A₂ B₂) := by
  rw [Finset.disjoint_left]
  intro σ hσ1 hσ2
  have h1 := (mem_filter.mp hσ1).2
  have h2 := (mem_filter.mp hσ2).2
  have hne12 : (A₁ ∩ B₂).Nonempty := by
    by_contra hemp
    exact h12 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp))
  have hne21 : (A₂ ∩ B₁).Nonempty := by
    by_contra hemp
    exact h21 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp))
  obtain ⟨u, hu⟩ := hne12
  obtain ⟨v, hv⟩ := hne21
  obtain ⟨huA1, huB2⟩ := mem_inter.mp hu
  obtain ⟨hvA2, hvB1⟩ := mem_inter.mp hv
  have hlt1 : σ u < σ v := h1 u huA1 v hvB1
  have hlt2 : σ v < σ u := h2 v hvA2 u huB2
  exact lt_asymm hlt1 hlt2

/-- Helper: given any `S ⊆ Fin n` and `a ≤ S.card`, the `a` elements of `S` with smallest `σ`-image
form a unique `a`-element subset `smallestPrefix σ S a ∈ S.powersetCard a`. -/
private def smallestPrefix (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (a : ℕ) : Finset (Fin n) :=
  S.filter fun x => (S.filter fun y => σ y < σ x).card < a

private lemma smallestPrefix_mem_powersetCard (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    {a : ℕ} (ha : a ≤ S.card) :
    smallestPrefix σ S a ∈ S.powersetCard a := by
  -- Use `S.image σ` order-isomorphism to `Fin S.card` via `orderIsoOfFin`!
  -- Even simpler: the map `x ↦ (S.filter (fun y => σ y < σ x)).card` is a bijection `S → range S.card`!
  let rank : Fin n → ℕ := fun x => (S.filter fun y => σ y < σ x).card
  have hrank_lt : ∀ x ∈ S, rank x < S.card := fun x hx => by
    have hsub : S.filter (fun y => σ y < σ x) ⊆ S.erase x := fun y hy => by
      obtain ⟨hyS, hlt⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hlt), hyS⟩
    have hle := card_le_card hsub
    have hadd := Finset.card_erase_add_one hx
    linarith
  have hrank_inj : Set.InjOn rank (↑S) := by
    intro x hx y hy heq
    have hxS : x ∈ S := mem_coe.mp hx
    have hyS : y ∈ S := mem_coe.mp hy
    rcases lt_trichotomy (σ x) (σ y) with hlt | hEq | hgt
    · exfalso
      have hsub : insert x (S.filter fun z => σ z < σ x) ⊆ S.filter fun z => σ z < σ y := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨hxS, hlt⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hz').1, lt_trans (mem_filter.mp hz').2 hlt⟩
      have hnot : x ∉ S.filter fun z => σ z < σ x := fun h => lt_irrefl _ (mem_filter.mp h).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hle
      change rank x + 1 ≤ rank y at hle
      linarith
    · exact σ.injective hEq
    · exfalso
      have hsub : insert y (S.filter fun z => σ z < σ y) ⊆ S.filter fun z => σ z < σ x := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_filter.mpr ⟨hyS, hgt⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hz').1, lt_trans (mem_filter.mp hz').2 hgt⟩
      have hnot : y ∉ S.filter fun z => σ z < σ y := fun h => lt_irrefl _ (mem_filter.mp h).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot] at hle
      change rank y + 1 ≤ rank x at hle
      linarith
  have himg_eq : S.image rank = Finset.range S.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (hrank_lt x hxS)
    · rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj]
  refine mem_powersetCard.mpr ⟨filter_subset _ _, ?_⟩
  have hbij : (smallestPrefix σ S a).image rank = Finset.range a := by
    ext k
    simp only [smallestPrefix, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨x, ⟨_, hlt⟩, rfl⟩; exact hlt
    · intro hka
      have hkS : k ∈ S.image rank := by rw [himg_eq]; exact mem_range.mpr (lt_of_lt_of_le hka ha)
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp hkS
      exact ⟨x, ⟨hxS, hka⟩, rfl⟩
  have hinj_sub : Set.InjOn rank (↑(smallestPrefix σ S a)) :=
    hrank_inj.mono (by exact_mod_cast filter_subset _ _)
  calc (smallestPrefix σ S a).card
      = ((smallestPrefix σ S a).image rank).card := (Finset.card_image_of_injOn hinj_sub).symm
    _ = (Finset.range a).card := by rw [hbij]
    _ = a := Finset.card_range a

/-- For disjoint `A, B ⊆ Fin n`, `σ ∈ precedesPerms A B` iff `smallestPrefix σ (A ∪ B) A.card = A`! -/
private lemma mem_precedesPerms_iff_smallestPrefix {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ precedesPerms A B ↔ smallestPrefix σ (A ∪ B) A.card = A := by
  have hcard_le : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
  have hsp_card : (smallestPrefix σ (A ∪ B) A.card).card = A.card :=
    (mem_powersetCard.mp (smallestPrefix_mem_powersetCard σ (A ∪ B) hcard_le)).2
  constructor
  · intro hσ
    have hlt := (mem_filter.mp hσ).2
    refine (Finset.eq_of_subset_of_card_le ?_ (le_of_eq hsp_card)).symm
    intro a ha
    refine mem_filter.mpr ⟨mem_union_left B ha, ?_⟩
    have hsub : (A ∪ B).filter (fun y => σ y < σ a) ⊆ A.erase a := by
      intro y hy
      obtain ⟨hyAB, hya⟩ := mem_filter.mp hy
      rcases mem_union.mp hyAB with hyA | hyB
      · exact mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hya), hyA⟩
      · exact (lt_asymm hya (hlt a ha y hyB)).elim
    have hle := card_le_card hsub
    have hadd := Finset.card_erase_add_one ha
    linarith
  · intro heq
    refine mem_filter.mpr ⟨mem_univ σ, fun a ha b hb => ?_⟩
    have ha_in : a ∈ smallestPrefix σ (A ∪ B) A.card := heq.symm ▸ ha
    have hb_not : b ∉ smallestPrefix σ (A ∪ B) A.card := by
      rw [heq]; exact Finset.disjoint_right.mp hdisj hb
    have ha_lt : ((A ∪ B).filter fun y => σ y < σ a).card < A.card := (mem_filter.mp ha_in).2
    have hb_ge : A.card ≤ ((A ∪ B).filter fun y => σ y < σ b).card := by
      by_contra hlt
      exact hb_not (mem_filter.mpr ⟨mem_union_right A hb, Nat.lt_of_not_ge hlt⟩)
    by_contra hnot_lt
    have hba : σ b ≤ σ a := not_lt.mp hnot_lt
    have hsub : (A ∪ B).filter (fun y => σ y < σ b) ⊆ (A ∪ B).filter (fun y => σ y < σ a) :=
      fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, lt_of_lt_of_le (mem_filter.mp hy).2 hba⟩
    have hle := card_le_card hsub
    linarith

/-- For any two equal-cardinality subsets `T₁, T₂ ⊆ S`, there exists a permutation `τ : Equiv.Perm (Fin n)`
stabilizing `S` and mapping `T₁` onto `T₂`. -/
private lemma exists_perm_map_subset {S T₁ T₂ : Finset (Fin n)}
    (h1 : T₁ ⊆ S) (h2 : T₂ ⊆ S) (hcard : T₁.card = T₂.card) :
    ∃ τ : Equiv.Perm (Fin n), S.image τ = S ∧ T₁.image τ = T₂ := by
  have hcomp_card : (S \ T₁).card = (S \ T₂).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h1, Finset.card_sdiff, Finset.inter_eq_left.mpr h2, hcard]
  have he1 : Nonempty (↑T₁ ≃ ↑T₂) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  have he2 : Nonempty (↑(S \ T₁) ≃ ↑(S \ T₂)) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcomp_card)
  obtain ⟨e₁⟩ := he1
  obtain ⟨e₂⟩ := he2
  -- Assemble `τ : Equiv.Perm (Fin n)` piecewise on `T₁`, `S \ T₁`, and `Sᶜ`!
  let toFun : Fin n → Fin n := fun x =>
    if hx1 : x ∈ T₁ then (e₁ ⟨x, hx1⟩).1
    else if hx2 : x ∈ S \ T₁ then (e₂ ⟨x, hx2⟩).1
    else x
  let invFun : Fin n → Fin n := fun y =>
    if hy1 : y ∈ T₂ then (e₁.symm ⟨y, hy1⟩).1
    else if hy2 : y ∈ S \ T₂ then (e₂.symm ⟨y, hy2⟩).1
    else y
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun, invFun]
    by_cases hx1 : x ∈ T₁
    · simp only [hx1, ↓reduceDIte]
      have hmem : (e₁ ⟨x, hx1⟩).1 ∈ T₂ := (e₁ ⟨x, hx1⟩).2
      simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [hx1, ↓reduceDIte]
      by_cases hx2 : x ∈ S \ T₁
      · simp only [hx2, ↓reduceDIte]
        have hmem2 : (e₂ ⟨x, hx2⟩).1 ∈ S \ T₂ := (e₂ ⟨x, hx2⟩).2
        have hnot2 : (e₂ ⟨x, hx2⟩).1 ∉ T₂ := (mem_sdiff.mp hmem2).2
        simp only [hnot2, hmem2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [hx2, ↓reduceDIte]
        have hxnotS : x ∉ S := fun hxS => hx2 (mem_sdiff.mpr ⟨hxS, hx1⟩)
        have hnot2 : x ∉ T₂ := fun h => hxnotS (h2 h)
        have hnotS2 : x ∉ S \ T₂ := fun h => hxnotS (mem_sdiff.mp h).1
        simp only [hnot2, hnotS2, ↓reduceDIte]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    dsimp only [toFun, invFun]
    by_cases hy1 : y ∈ T₂
    · simp only [hy1, ↓reduceDIte]
      have hmem : (e₁.symm ⟨y, hy1⟩).1 ∈ T₁ := (e₁.symm ⟨y, hy1⟩).2
      simp only [hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hy1, ↓reduceDIte]
      by_cases hy2 : y ∈ S \ T₂
      · simp only [hy2, ↓reduceDIte]
        have hmem2 : (e₂.symm ⟨y, hy2⟩).1 ∈ S \ T₁ := (e₂.symm ⟨y, hy2⟩).2
        have hnot1 : (e₂.symm ⟨y, hy2⟩).1 ∉ T₁ := (mem_sdiff.mp hmem2).2
        simp only [hnot1, hmem2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [hy2, ↓reduceDIte]
        have hynotS : y ∉ S := fun hyS => hy2 (mem_sdiff.mpr ⟨hyS, hy1⟩)
        have hnot1 : y ∉ T₁ := fun h => hynotS (h1 h)
        have hnotS1 : y ∉ S \ T₁ := fun h => hynotS (mem_sdiff.mp h).1
        simp only [hnot1, hnotS1, ↓reduceDIte]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_, ?_⟩
  · ext y; simp only [mem_image]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      dsimp only [Equiv.coe_fn_mk, toFun]
      by_cases hx1 : x ∈ T₁
      · simp only [hx1, ↓reduceDIte]; exact h2 (e₁ ⟨x, hx1⟩).2
      · have hx2 : x ∈ S \ T₁ := mem_sdiff.mpr ⟨hxS, hx1⟩
        simp only [hx1, hx2, ↓reduceDIte]; exact (mem_sdiff.mp (e₂ ⟨x, hx2⟩).2).1
    · intro hyS
      refine ⟨invFun y, ?_, hright y⟩
      dsimp only [invFun]
      by_cases hy1 : y ∈ T₂
      · simp only [hy1, ↓reduceDIte]; exact h1 (e₁.symm ⟨y, hy1⟩).2
      · have hy2 : y ∈ S \ T₂ := mem_sdiff.mpr ⟨hyS, hy1⟩
        simp only [hy1, hy2, ↓reduceDIte]; exact (mem_sdiff.mp (e₂.symm ⟨y, hy2⟩).2).1
  · ext y; simp only [mem_image]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [hx1, ↓reduceDIte]; exact (e₁ ⟨x, hx1⟩).2
    · intro hy2
      refine ⟨(e₁.symm ⟨y, hy2⟩).1, (e₁.symm ⟨y, hy2⟩).2, ?_⟩
      dsimp only [Equiv.coe_fn_mk, toFun]
      simp only [(e₁.symm ⟨y, hy2⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- **Exact Permutation-Ordering Count (`(a + b).choose a * |precedesPerms A B| = n!`):**
partitions `Equiv.Perm (Fin n)` into `(A.card + B.card).choose A.card` equal-size fibers indexed by
`smallestPrefix σ (A ∪ B) A.card ∈ (A ∪ B).powersetCard A.card`! -/
theorem card_precedesPerms_mul_choose {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    (A.card + B.card).choose A.card * (precedesPerms A B).card = n.factorial := by
  set S := A ∪ B
  have hScard : S.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hle : A.card ≤ S.card := by rw [hScard]; exact Nat.le_add_right _ _
  -- Partition `univ : Finset (Equiv.Perm (Fin n))` by `smallestPrefix σ S A.card`!
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ T ∈ S.powersetCard A.card,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => smallestPrefix σ S A.card = T).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      exact ⟨smallestPrefix σ S A.card, smallestPrefix_mem_powersetCard σ S hle, rfl⟩
    · intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  -- Every fiber has exact cardinality `(precedesPerms A B).card` via precomposition by `τ`!
  have hfiber : ∀ T ∈ S.powersetCard A.card,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => smallestPrefix σ S A.card = T).card =
        (precedesPerms A B).card := by
    intro T hT
    obtain ⟨hTS, hTcard⟩ := mem_powersetCard.mp hT
    obtain ⟨τ, hτS0, hτAT⟩ := exists_perm_map_subset subset_union_left hTS hTcard.symm
    have hτS : S.image τ = S := hτS0
    have hτinvS : S.image (⇑(τ⁻¹)) = S := by
      ext x; simp only [mem_image]
      constructor
      · rintro ⟨y, hyS, rfl⟩
        have : y ∈ S.image τ := hτS.symm ▸ hyS
        obtain ⟨z, hzS, rfl⟩ := mem_image.mp this
        have hinv : (τ⁻¹ : Equiv.Perm (Fin n)) (τ z) = z := by simp
        rw [hinv]; exact hzS
      · intro hxS
        have hmem : τ x ∈ S := hτS ▸ mem_image_of_mem τ hxS
        exact ⟨τ x, hmem, by simp⟩
    have hsp_comp : ∀ σ : Equiv.Perm (Fin n),
        smallestPrefix (σ * τ) S A.card = (smallestPrefix σ S A.card).image (⇑(τ⁻¹)) := by
      intro σ
      ext x
      simp only [smallestPrefix, mem_image, mem_filter]
      constructor
      · rintro ⟨hxS, hcard⟩
        have hτxS : τ x ∈ S := hτS ▸ mem_image_of_mem τ hxS
        refine ⟨τ x, ⟨hτxS, ?_⟩, by simp⟩
        have hbij : (S.filter fun y => σ y < σ (τ x)) =
            (S.filter fun z => (σ * τ) z < (σ * τ) x).image τ := by
          ext y
          rw [mem_filter, mem_image]
          constructor
          · rintro ⟨hyS, hlt⟩
            refine ⟨(τ⁻¹ : Equiv.Perm (Fin n)) y, mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
            · exact hτinvS ▸ mem_image_of_mem (⇑(τ⁻¹)) hyS
            · simp only [Equiv.Perm.mul_apply]
              have : τ ((τ⁻¹ : Equiv.Perm (Fin n)) y) = y := by simp
              rwa [this]
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨hzS, hlt⟩ := mem_filter.mp hz
            exact ⟨hτS ▸ mem_image_of_mem τ hzS, by simpa [Equiv.Perm.mul_apply] using hlt⟩
        rw [hbij, Finset.card_image_of_injective _ τ.injective]
        exact hcard
      · rintro ⟨y, ⟨hyS, hcard⟩, rfl⟩
        have hinvS : (τ⁻¹ : Equiv.Perm (Fin n)) y ∈ S := hτinvS ▸ mem_image_of_mem (⇑(τ⁻¹)) hyS
        refine ⟨hinvS, ?_⟩
        have hbij : (S.filter fun z => (σ * τ) z < (σ * τ) ((τ⁻¹ : Equiv.Perm (Fin n)) y)) =
            (S.filter fun w => σ w < σ y).image (⇑(τ⁻¹)) := by
          ext z
          rw [mem_filter, mem_image]
          have hty : τ ((τ⁻¹ : Equiv.Perm (Fin n)) y) = y := by simp
          constructor
          · rintro ⟨hzS, hlt⟩
            refine ⟨τ z, mem_filter.mpr ⟨hτS ▸ mem_image_of_mem τ hzS, ?_⟩, by simp⟩
            simp only [Equiv.Perm.mul_apply, hty] at hlt
            exact hlt
          · rintro ⟨w, hw, rfl⟩
            obtain ⟨hwS, hlt⟩ := mem_filter.mp hw
            have htw : τ ((τ⁻¹ : Equiv.Perm (Fin n)) w) = w := by simp
            refine ⟨hτinvS ▸ mem_image_of_mem (⇑(τ⁻¹)) hwS, ?_⟩
            simp only [Equiv.Perm.mul_apply, htw, hty]
            exact hlt
        rw [hbij, Finset.card_image_of_injective _ (τ⁻¹ : Equiv.Perm (Fin n)).injective]
        exact hcard
    refine Finset.card_nbij (fun σ => σ * τ) ?_ ?_ ?_
    · intro σ hσ
      have hsp := (mem_filter.mp (mem_coe.mp hσ)).2
      rw [mem_coe, mem_precedesPerms_iff_smallestPrefix hdisj, hsp_comp, hsp]
      ext x; simp only [mem_image]
      constructor
      · rintro ⟨y, hyT, rfl⟩
        rw [← hτAT] at hyT
        obtain ⟨z, hzA, rfl⟩ := mem_image.mp hyT
        have hinv : (τ⁻¹ : Equiv.Perm (Fin n)) (τ z) = z := by simp
        rwa [hinv]
      · intro hxA
        exact ⟨τ x, hτAT ▸ mem_image_of_mem τ hxA, by simp⟩
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro ρ hρ
      refine ⟨ρ * τ⁻¹, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), by simp⟩
      have hρA : smallestPrefix ρ S A.card = A :=
        (mem_precedesPerms_iff_smallestPrefix hdisj ρ).mp (mem_coe.mp hρ)
      have hcomp := hsp_comp (ρ * τ⁻¹)
      have hcancel : ρ * τ⁻¹ * τ = ρ := by rw [mul_assoc, inv_mul_cancel, mul_one]
      rw [hcancel, hρA] at hcomp
      ext y
      have hmem_img : y ∈ smallestPrefix (ρ * τ⁻¹) S A.card ↔
          (τ⁻¹ : Equiv.Perm (Fin n)) y ∈ (smallestPrefix (ρ * τ⁻¹) S A.card).image (⇑(τ⁻¹)) := by
        rw [mem_image]
        constructor
        · intro hy; exact ⟨y, hy, rfl⟩
        · rintro ⟨z, hz, heq⟩; rw [← (τ⁻¹ : Equiv.Perm (Fin n)).injective heq]; exact hz
      have hmem : y ∈ smallestPrefix (ρ * τ⁻¹) S A.card ↔ (τ⁻¹ : Equiv.Perm (Fin n)) y ∈ A := by
        rwa [← hcomp] at hmem_img
      rw [hmem, ← hτAT, mem_image]
      constructor
      · intro h; exact ⟨(τ⁻¹ : Equiv.Perm (Fin n)) y, h, by simp⟩
      · rintro ⟨z, hzA, rfl⟩
        have hinv : (τ⁻¹ : Equiv.Perm (Fin n)) (τ z) = z := by simp
        rwa [hinv]
  have hsum : ∑ T ∈ S.powersetCard A.card,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => smallestPrefix σ S A.card = T).card =
      (A.card + B.card).choose A.card * (precedesPerms A B).card := by
    calc ∑ T ∈ S.powersetCard A.card,
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => smallestPrefix σ S A.card = T).card
        = ∑ _T ∈ S.powersetCard A.card, (precedesPerms A B).card := sum_congr rfl hfiber
      _ = (S.powersetCard A.card).card * (precedesPerms A B).card := by rw [sum_const, smul_eq_mul]
      _ = (A.card + B.card).choose A.card * (precedesPerms A B).card := by
          rw [Finset.card_powersetCard, hScard]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  linarith

/-- **Bollobás Two-Families Theorem (1965) (`TL` Proven Top-Level):**
for any finite family of pairs `(A i, B i)` of subsets of `Fin n` indexed by `I` satisfying
`Disjoint (A i) (B i)` for all `i ∈ I` and `¬ Disjoint (A i) (B j)` for all `i ≠ j` in `I`:
  `∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) ≤ 1`! -/
theorem bollobas_two_families {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A B : ι → Finset (Fin n))
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) ≤ 1 := by
  have hpair_disj : Set.PairwiseDisjoint (↑I) (fun i => precedesPerms (A i) (B i)) := by
    intro i hi j hj hne
    exact precedesPerms_disjoint (hcross i (mem_coe.mp hi) j (mem_coe.mp hj) hne)
      (hcross j (mem_coe.mp hj) i (mem_coe.mp hi) hne.symm)
  have hsum_nat : ∑ i ∈ I, (precedesPerms (A i) (B i)).card ≤ n.factorial := by
    calc ∑ i ∈ I, (precedesPerms (A i) (B i)).card
        = (I.biUnion (fun i => precedesPerms (A i) (B i))).card :=
            (Finset.card_biUnion hpair_disj).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := card_le_card (subset_univ _)
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
  have hterm : ∀ i ∈ I,
      (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) =
        ((precedesPerms (A i) (B i)).card : ℚ) / (n.factorial : ℚ) := by
    intro i hi
    have hch_pos : (0 : ℚ) < (((A i).card + (B i).card).choose (A i).card : ℚ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card)
    have hmul : (((A i).card + (B i).card).choose (A i).card : ℚ) *
        ((precedesPerms (A i) (B i)).card : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast card_precedesPerms_mul_choose (hdisj i hi)
    rw [div_eq_div_iff hch_pos.ne' hfac_pos.ne', one_mul, mul_comm]
    exact hmul.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_le_one hfac_pos]
  exact_mod_cast hsum_nat

/-- **Uniform Bollobás Two-Families Corollary:**
if every pair satisfies `(A i).card = r` and `(B i).card = s`, then `I.card ≤ (r + s).choose r`! -/
theorem bollobas_uniform_bound {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (A B : ι → Finset (Fin n)) (r s : ℕ)
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j))
    (hA : ∀ i ∈ I, (A i).card = r) (hB : ∀ i ∈ I, (B i).card = s) :
    I.card ≤ (r + s).choose r := by
  have hmain := bollobas_two_families I A B hdisj hcross
  have hsum : ∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) =
      (I.card : ℚ) / ((r + s).choose r : ℚ) := by
    calc ∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ)
        = ∑ _i ∈ I, (1 : ℚ) / ((r + s).choose r : ℚ) :=
            sum_congr rfl fun i hi => by rw [hA i hi, hB i hi]
      _ = (I.card : ℚ) / ((r + s).choose r : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
  have hch_pos : (0 : ℚ) < ((r + s).choose r : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right r s)
  rw [hsum, div_le_one hch_pos] at hmain
  exact_mod_cast hmain

/-- **LYM Inequality (Lubell–Yamamoto–Meshalkin, 1954–1966):**
applying Bollobás to `(A, Aᶜ)` for ANY antichain `ℱ : Finset (Finset (Fin n))` immediately proves
`∑ A ∈ ℱ, (1 : ℚ) / (n.choose A.card : ℚ) ≤ 1`! -/
theorem lym_inequality (ℱ : Finset (Finset (Fin n)))
    (hanti : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → ¬ A ⊆ B) :
    ∑ A ∈ ℱ, (1 : ℚ) / (n.choose A.card : ℚ) ≤ 1 := by
  have hmain := bollobas_two_families ℱ id (fun A => Aᶜ)
    (fun A _ => disjoint_compl_right)
    (fun A hA B hB hne hdisj =>
      hanti A hA B hB hne fun x hx => by
        by_contra hxnot
        exact Finset.disjoint_left.mp hdisj hx (mem_compl.mpr hxnot))
  have hsum : ∑ A ∈ ℱ, (1 : ℚ) / (((id A).card + (Aᶜ).card).choose (id A).card : ℚ) =
      ∑ A ∈ ℱ, (1 : ℚ) / (n.choose A.card : ℚ) := by
    refine sum_congr rfl fun A _ => ?_
    have hadd : A.card + (Aᶜ).card = n := by
      have h := Finset.card_add_card_compl A
      rw [Fintype.card_fin] at h
      exact h
    simp only [id_eq, hadd]
  linarith

end
end ExactFlickerTheorem.Research.PegBoardSprint33
