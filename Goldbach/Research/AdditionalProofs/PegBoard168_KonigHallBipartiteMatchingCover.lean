import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #168 — König’s Bipartite Matching–Cover Theorem (1931) & Hall’s Marriage Theorem (1935)

Pure discrete (`ℕ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of BOTH **Hall’s Marriage Theorem (1935)** (via Halmos–Vaughan 1950 induction) and
**König’s Min–Max Bipartite Matching–Cover Theorem (1931)** (`TL` Proven Top-Level):

1. **Hall’s Marriage Theorem (`hall_marriage_theorem`):**
   Given a finite bipartite relation `E ⊆ U ×ˢ V`, if every `S ⊆ U` satisfies
   `S.card ≤ (bipNeighbors E S).card`, then `U` admits an injective matching `f : α → β` with
   `∀ u ∈ U, (u, f u) ∈ E` (equivalently a matching `M ⊆ E` of size `U.card`)!
2. **Weak Duality (`card_matching_le_vertexCover`):**
   For every matching `M ⊆ E` and every vertex cover `(C_L, C_R)` of `E`, `M.card ≤ C_L.card + C_R.card`.
3. **König’s Bipartite Matching–Cover Theorem (`konig_bipartite_matching_cover`):**
   For EVERY finite bipartite graph `E ⊆ U ×ˢ V`, there exists a matching `M ⊆ E` and a vertex
   cover `(C_L, C_R)` (`C_L ⊆ U, C_R ⊆ V`) with **EXACT EQUALITY**:
     `M.card = C_L.card + C_R.card`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint33

open Finset

section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Right-neighborhood of `S ⊆ U` in bipartite edge set `E ⊆ U ×ˢ V`. -/
def bipNeighbors (E : Finset (α × β)) (S : Finset α) : Finset β :=
  (E.filter fun e => e.1 ∈ S).image Prod.snd

/-- A matching `M ⊆ E` is a set of edges with no two distinct edges sharing a left or right vertex. -/
def IsMatching (M : Finset (α × β)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → e₁ = e₂

/-- A pair `(C_L, C_R)` is a vertex cover of `E` iff every edge `(u, v) ∈ E` has `u ∈ C_L ∨ v ∈ C_R`. -/
def IsVertexCover (E : Finset (α × β)) (C_L : Finset α) (C_R : Finset β) : Prop :=
  ∀ e ∈ E, e.1 ∈ C_L ∨ e.2 ∈ C_R

instance instDecidableIsVertexCover (E : Finset (α × β)) (C_L : Finset α) (C_R : Finset β) :
    Decidable (IsVertexCover E C_L C_R) := by
  unfold IsVertexCover
  infer_instance

/-- **Weak Duality (`|matching| ≤ |vertex cover|`):**
every matching `M ⊆ E` and every vertex cover `(C_L, C_R)` of `E` obey `M.card ≤ C_L.card + C_R.card`. -/
theorem card_matching_le_vertexCover {E M : Finset (α × β)} {C_L : Finset α} {C_R : Finset β}
    (hME : M ⊆ E) (hM : IsMatching M) (hcov : IsVertexCover E C_L C_R) :
    M.card ≤ C_L.card + C_R.card := by
  set M_L := M.filter fun e => e.1 ∈ C_L
  set M_R := M.filter fun e => e.1 ∉ C_L
  have hpart : M_L.card + M_R.card = M.card := by
    have hu : M_L ∪ M_R = M := by ext e; simp only [M_L, M_R, mem_union, mem_filter]; tauto
    have hd : Disjoint M_L M_R := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← card_union_of_disjoint hd, hu]
  have hL : M_L.card ≤ C_L.card := by
    have hsub : M_L.image Prod.fst ⊆ C_L := fun u hu => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hu; exact (mem_filter.mp he).2
    have hinj : Set.InjOn Prod.fst (↑M_L) := fun e₁ h1 e₂ h2 heq =>
      hM e₁ (mem_filter.mp (mem_coe.mp h1)).1 e₂ (mem_filter.mp (mem_coe.mp h2)).1 (Or.inl heq)
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_card hsub
  have hR : M_R.card ≤ C_R.card := by
    have hsub : M_R.image Prod.snd ⊆ C_R := fun v hv => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      obtain ⟨heM, hnotL⟩ := mem_filter.mp he
      exact (hcov e (hME heM)).resolve_left hnotL
    have hinj : Set.InjOn Prod.snd (↑M_R) := fun e₁ h1 e₂ h2 heq =>
      hM e₁ (mem_filter.mp (mem_coe.mp h1)).1 e₂ (mem_filter.mp (mem_coe.mp h2)).1 (Or.inr heq)
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_card hsub
  linarith

-- ============================================================================
-- Section 1: Hall’s Marriage Theorem (1935) via Halmos–Vaughan Induction
-- ============================================================================

/-- **Hall’s Marriage Theorem (1935) (`TL` Constructive Finset Version):**
for any finite bipartite graph `E ⊆ U ×ˢ V`, if `∀ S ⊆ U, S.card ≤ (bipNeighbors E S).card`,
then there exists a matching `M ⊆ E` of exact cardinality `M.card = U.card` saturating `U`! -/
theorem hall_marriage_theorem :
    ∀ (m : ℕ) (U : Finset α) (E : Finset (α × β)),
      U.card = m → (∀ e ∈ E, e.1 ∈ U) →
      (∀ S ⊆ U, S.card ≤ (bipNeighbors E S).card) →
      ∃ M ⊆ E, IsMatching M ∧ M.card = U.card ∧ M.image Prod.fst = U := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U E hUm hEU hHall
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · refine ⟨∅, empty_subset E, fun e h => (notMem_empty e h).elim, rfl, by simp⟩
    · -- Constructively check whether there exists a proper nonempty tight subset `S ⊂ U` (`|N(S)| = |S|`).
      by_cases htight : ∃ S ∈ U.powerset, S.Nonempty ∧ S.card < U.card ∧ (bipNeighbors E S).card = S.card
      · -- Case A (Halmos–Vaughan Split): match `S` into `N(S)` and `U \ S` into `V \ N(S)`!
        obtain ⟨S, hSpow, hSne, hSlt, hSeq⟩ := htight
        have hSU : S ⊆ U := mem_powerset.mp hSpow
        set NS := bipNeighbors E S
        set E₁ := E.filter fun e => e.1 ∈ S
        set U₂ := U \ S
        set E₂ := E.filter fun e => e.1 ∈ U₂ ∧ e.2 ∉ NS
        have hHall1 : ∀ T ⊆ S, T.card ≤ (bipNeighbors E₁ T).card := by
          intro T hTS
          have heq : bipNeighbors E₁ T = bipNeighbors E T := by
            ext v; simp only [bipNeighbors, E₁, mem_image, mem_filter]
            constructor
            · rintro ⟨e, ⟨⟨heE, _⟩, heT⟩, rfl⟩; exact ⟨e, ⟨heE, heT⟩, rfl⟩
            · rintro ⟨e, ⟨heE, heT⟩, rfl⟩; exact ⟨e, ⟨⟨heE, hTS heT⟩, heT⟩, rfl⟩
          rw [heq]; exact hHall T (hTS.trans hSU)
        have hHall2 : ∀ T ⊆ U₂, T.card ≤ (bipNeighbors E₂ T).card := by
          intro T hTU₂
          have hdisjST : Disjoint S T :=
            Finset.disjoint_left.mpr fun x hxS hxT => (mem_sdiff.mp (hTU₂ hxT)).2 hxS
          have hsub_union : bipNeighbors E (S ∪ T) ⊆ NS ∪ bipNeighbors E₂ T := by
            intro v hv
            obtain ⟨e, he, rfl⟩ := mem_image.mp hv
            obtain ⟨heE, heST⟩ := mem_filter.mp he
            by_cases hvNS : e.2 ∈ NS
            · exact mem_union_left _ hvNS
            · refine mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heE, ?_, hvNS⟩, ?_⟩, rfl⟩)
              · rcases mem_union.mp heST with heS | heT
                · exact (hvNS (mem_image.mpr ⟨e, mem_filter.mpr ⟨heE, heS⟩, rfl⟩)).elim
                · exact hTU₂ heT
              · rcases mem_union.mp heST with heS | heT
                · exact (hvNS (mem_image.mpr ⟨e, mem_filter.mpr ⟨heE, heS⟩, rfl⟩)).elim
                · exact heT
          have hST_card := hHall (S ∪ T) (union_subset hSU (hTU₂.trans sdiff_subset))
          rw [card_union_of_disjoint hdisjST] at hST_card
          have hle_u := (card_le_card hsub_union).trans (card_union_le NS (bipNeighbors E₂ T))
          linarith
        have hU₂_lt : U₂.card < m := by
          have hadd : U₂.card + S.card = U.card := by
            rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hSU]
          have hSpos := card_pos.mpr hSne
          linarith
        obtain ⟨M₁, hM₁E, hM₁m, hM₁card, hM₁fst⟩ :=
          ih S.card (hUm ▸ hSlt) S E₁ rfl (fun e he => (mem_filter.mp he).2) hHall1
        obtain ⟨M₂, hM₂E, hM₂m, hM₂card, hM₂fst⟩ :=
          ih U₂.card hU₂_lt U₂ E₂ rfl (fun e he => (mem_filter.mp he).2.1) hHall2
        have hM₁_sub_E : M₁ ⊆ E := hM₁E.trans (filter_subset _ _)
        have hM₂_sub_E : M₂ ⊆ E := hM₂E.trans (filter_subset _ _)
        have hM_disj_v : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
          intro e₁ h1 e₂ h2
          have he₁S : e₁.1 ∈ S := (mem_filter.mp (hM₁E h1)).2
          have he₁NS : e₁.2 ∈ NS := mem_image.mpr ⟨e₁, mem_filter.mpr ⟨hM₁_sub_E h1, he₁S⟩, rfl⟩
          have he₂U₂ := (mem_filter.mp (hM₂E h2)).2
          exact ⟨fun h => (mem_sdiff.mp he₂U₂.1).2 (h ▸ he₁S), fun h => he₂U₂.2 (h ▸ he₁NS)⟩
        have hdisjM : Disjoint M₁ M₂ := by
          rw [Finset.disjoint_left]; intro e h1 h2; exact (hM_disj_v e h1 e h2).1 rfl
        refine ⟨M₁ ∪ M₂, union_subset hM₁_sub_E hM₂_sub_E, ?_, ?_, ?_⟩
        · intro e₁ h1 e₂ h2 hsh
          rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
          · exact hM₁m e₁ h1' e₂ h2' hsh
          · exfalso; rcases hsh with h | h
            · exact (hM_disj_v e₁ h1' e₂ h2').1 h
            · exact (hM_disj_v e₁ h1' e₂ h2').2 h
          · exfalso; rcases hsh with h | h
            · exact (hM_disj_v e₂ h2' e₁ h1').1 h.symm
            · exact (hM_disj_v e₂ h2' e₁ h1').2 h.symm
          · exact hM₂m e₁ h1' e₂ h2' hsh
        · rw [card_union_of_disjoint hdisjM, hM₁card, hM₂card]
          rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hSU]
        · rw [image_union, hM₁fst, hM₂fst, union_sdiff_of_subset hSU]
      · -- Case B (Surplus everywhere on proper nonempty subsets): pick any `u ∈ U`, match `(u, v) ∈ E`!
        obtain ⟨u, huU⟩ := hUne
        have hNu_pos : 1 ≤ (bipNeighbors E {u}).card := by
          simpa using hHall {u} (singleton_subset_iff.mpr huU)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hNu_pos
        obtain ⟨e₀, he₀, hv_eq⟩ := mem_image.mp hv
        obtain ⟨he₀E, he₀u⟩ := mem_filter.mp he₀
        have huvE : (u, v) ∈ E := by
          have : e₀ = (u, v) := Prod.ext (mem_singleton.mp he₀u) hv_eq
          exact this ▸ he₀E
        set U' := U.erase u
        set E' := E.filter fun e => e.1 ∈ U' ∧ e.2 ≠ v
        have hU'_lt : U'.card < m := by
          have hadd := Finset.card_erase_add_one huU; linarith
        have hHall' : ∀ T ⊆ U', T.card ≤ (bipNeighbors E' T).card := by
          intro T hTU'
          rcases T.eq_empty_or_nonempty with rfl | hTne
          · exact Nat.zero_le _
          · have hTU : T ⊆ U := hTU'.trans (erase_subset u U)
            have hTlt : T.card < U.card := lt_of_le_of_lt (card_le_card hTU') (hUm ▸ hU'_lt)
            have hge1 : T.card + 1 ≤ (bipNeighbors E T).card := by
              have hle := hHall T hTU
              have hne : (bipNeighbors E T).card ≠ T.card := fun heq =>
                htight ⟨T, mem_powerset.mpr hTU, hTne, hTlt, heq⟩
              exact Nat.succ_le_of_lt (lt_of_le_of_ne hle hne.symm)
            have hsub_er : (bipNeighbors E T).erase v ⊆ bipNeighbors E' T := by
              intro w hw
              obtain ⟨hwv, hwN⟩ := mem_erase.mp hw
              obtain ⟨e, he, rfl⟩ := mem_image.mp hwN
              obtain ⟨heE, heT⟩ := mem_filter.mp he
              exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heE, hTU' heT, hwv⟩, heT⟩, rfl⟩
            have hcard_er : (bipNeighbors E T).card ≤ ((bipNeighbors E T).erase v).card + 1 := by
              by_cases hvN : v ∈ bipNeighbors E T
              · rw [Finset.card_erase_add_one hvN]
              · rw [Finset.erase_eq_of_notMem hvN]; exact Nat.le_succ _
            have hle_sub := card_le_card hsub_er
            linarith
        obtain ⟨M', hM'E, hM'm, hM'card, hM'fst⟩ :=
          ih U'.card hU'_lt U' E' rfl (fun e he => (mem_filter.mp he).2.1) hHall'
        have hM'_sub_E : M' ⊆ E := hM'E.trans (filter_subset _ _)
        have huv_notM' : (u, v) ∉ M' := fun h =>
          (mem_erase.mp (mem_filter.mp (hM'E h)).2.1).1 rfl
        refine ⟨insert (u, v) M', insert_subset huvE hM'_sub_E, ?_, ?_, ?_⟩
        · intro e₁ h1 e₂ h2 hsh
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · rfl
          · exfalso
            have h2p := (mem_filter.mp (hM'E h2')).2
            rcases hsh with h | h
            · exact (mem_erase.mp h2p.1).1 h.symm
            · exact h2p.2 h.symm
          · exfalso
            have h1p := (mem_filter.mp (hM'E h1')).2
            rcases hsh with h | h
            · exact (mem_erase.mp h1p.1).1 h
            · exact h1p.2 h
          · exact hM'm e₁ h1' e₂ h2' hsh
        · rw [card_insert_of_notMem huv_notM', hM'card, Finset.card_erase_add_one huU]
        · rw [image_insert, hM'fst, Finset.insert_erase huU]

-- ============================================================================
-- Section 2: König’s Bipartite Matching–Cover Theorem (1931) via Minimality + Hall
-- ============================================================================

/-- **König’s Bipartite Matching–Cover Theorem (1931) (`TL` Proven Top-Level):**
for EVERY finite bipartite graph `E ⊆ U ×ˢ V`, there exists a matching `M ⊆ E` and a vertex cover
`(C_L, C_R)` (`C_L ⊆ U`, `C_R ⊆ V`) with **EXACT EQUALITY** `M.card = C_L.card + C_R.card`! -/
theorem konig_bipartite_matching_cover (U : Finset α) (V : Finset β) (E : Finset (α × β))
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ V) :
    ∃ (M : Finset (α × β)) (C_L : Finset α) (C_R : Finset β),
      M ⊆ E ∧ IsMatching M ∧ C_L ⊆ U ∧ C_R ⊆ V ∧ IsVertexCover E C_L C_R ∧
      M.card = C_L.card + C_R.card := by
  -- Pick a minimum-size vertex cover `(C_L, C_R)` from the finite nonempty cover set!
  let covers : Finset (Finset α × Finset β) :=
    (U.powerset ×ˢ V.powerset).filter fun p => IsVertexCover E p.1 p.2
  have hcov_ne : covers.Nonempty := by
    refine ⟨(U, ∅), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr Subset.rfl, mem_powerset.mpr (empty_subset V)⟩, ?_⟩⟩
    intro e he; exact Or.inl (hE e he).1
  obtain ⟨⟨C_L, C_R⟩, hCRmem, hCRmin⟩ :=
    Finset.exists_min_image covers (fun p => p.1.card + p.2.card) hcov_ne
  obtain ⟨hprod, hcov⟩ := mem_filter.mp hCRmem
  obtain ⟨hCLpow, hCRpow⟩ := mem_product.mp hprod
  have hCL : C_L ⊆ U := mem_powerset.mp hCLpow
  have hCR : C_R ⊆ V := mem_powerset.mp hCRpow
  -- Left half: `E_L = {e ∈ E | e.1 ∈ C_L ∧ e.2 ∉ C_R}` satisfies Hall's condition on `C_L`!
  set E_L := E.filter fun e => e.1 ∈ C_L ∧ e.2 ∉ C_R
  have hHall_L : ∀ S ⊆ C_L, S.card ≤ (bipNeighbors E_L S).card := by
    intro S hS
    by_contra hlt
    have hNlt : (bipNeighbors E_L S).card < S.card := Nat.lt_of_not_ge hlt
    let C_L' := C_L \ S
    let C_R' := C_R ∪ bipNeighbors E_L S
    have hCL'U : C_L' ⊆ U := sdiff_subset.trans hCL
    have hCR'V : C_R' ⊆ V := by
      refine union_subset hCR fun v hv => ?_
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      exact (hE e (mem_filter.mp (mem_filter.mp he).1).1).2
    have hcov' : IsVertexCover E C_L' C_R' := by
      intro e he
      rcases hcov e he with h1 | h2
      · by_cases heS : e.1 ∈ S
        · by_cases heR : e.2 ∈ C_R
          · exact Or.inr (mem_union_left _ heR)
          · exact Or.inr (mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, h1, heR⟩, heS⟩, rfl⟩))
        · exact Or.inl (mem_sdiff.mpr ⟨h1, heS⟩)
      · exact Or.inr (mem_union_left _ h2)
    have hmem' : (C_L', C_R') ∈ covers :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hCL'U, mem_powerset.mpr hCR'V⟩, hcov'⟩
    have hmin_le := hCRmin (C_L', C_R') hmem'
    have hCL'_card : C_L'.card + S.card = C_L.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hS]
    have hCR'_card : C_R'.card ≤ C_R.card + (bipNeighbors E_L S).card := card_union_le _ _
    dsimp only at hmin_le
    linarith
  obtain ⟨M₁, hM₁E, hM₁m, hM₁card, _⟩ :=
    hall_marriage_theorem C_L.card C_L E_L rfl (fun e he => (mem_filter.mp he).2.1) hHall_L
  -- Right half (flipped): `E_R_flip = {(e.2, e.1) | e ∈ E, e.1 ∉ C_L ∧ e.2 ∈ C_R}` satisfies Hall on `C_R`!
  set E_R := E.filter fun e => e.1 ∉ C_L ∧ e.2 ∈ C_R
  set E_Rf := E_R.image Prod.swap
  have hHall_R : ∀ T ⊆ C_R, T.card ≤ (bipNeighbors E_Rf T).card := by
    intro T hT
    by_contra hlt
    have hNlt : (bipNeighbors E_Rf T).card < T.card := Nat.lt_of_not_ge hlt
    let C_L' := C_L ∪ bipNeighbors E_Rf T
    let C_R' := C_R \ T
    have hCL'U : C_L' ⊆ U := by
      refine union_subset hCL fun u hu => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨e, he, rfl⟩ := mem_image.mp (mem_filter.mp hp).1
      exact (hE e (mem_filter.mp he).1).1
    have hCR'V : C_R' ⊆ V := sdiff_subset.trans hCR
    have hcov' : IsVertexCover E C_L' C_R' := by
      intro e he
      rcases hcov e he with h1 | h2
      · exact Or.inl (mem_union_left _ h1)
      · by_cases heT : e.2 ∈ T
        · by_cases heL : e.1 ∈ C_L
          · exact Or.inl (mem_union_left _ heL)
          · refine Or.inl (mem_union_right _ ?_)
            exact mem_image.mpr ⟨(e.2, e.1), mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heL, h2⟩, rfl⟩, heT⟩, rfl⟩
        · exact Or.inr (mem_sdiff.mpr ⟨h2, heT⟩)
    have hmem' : (C_L', C_R') ∈ covers :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hCL'U, mem_powerset.mpr hCR'V⟩, hcov'⟩
    have hmin_le := hCRmin (C_L', C_R') hmem'
    have hCR'_card : C_R'.card + T.card = C_R.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hT]
    have hCL'_card : C_L'.card ≤ C_L.card + (bipNeighbors E_Rf T).card := card_union_le _ _
    dsimp only at hmin_le
    linarith
  have hERf_left : ∀ p ∈ E_Rf, p.1 ∈ C_R := by
    intro p hp; obtain ⟨e, he, rfl⟩ := mem_image.mp hp; exact (mem_filter.mp he).2.2
  obtain ⟨M₂f, hM₂fE, hM₂fm, hM₂fcard, _⟩ :=
    hall_marriage_theorem C_R.card C_R E_Rf rfl hERf_left hHall_R
  set M₂ := M₂f.image Prod.swap
  have hM₂_sub_ER : M₂ ⊆ E_R := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨e', he', heq⟩ := mem_image.mp (hM₂fE hp)
    rw [← heq]; simpa using he'
  have hM₂m : IsMatching M₂ := by
    intro e₁ h1 e₂ h2 hsh
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp h1
    obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp h2
    have hp_eq : p₁ = p₂ := hM₂fm p₁ hp₁ p₂ hp₂ (by rcases hsh with h | h; exact Or.inr h; exact Or.inl h)
    rw [hp_eq]
  have hM₂card : M₂.card = C_R.card := by
    rw [Finset.card_image_of_injective _ Prod.swap_injective, hM₂fcard]
  -- Combine `M₁` (`C_L → V \ C_R`) and `M₂` (`U \ C_L → C_R`): completely vertex-disjoint!
  have hdisj_v : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro e₁ h1 e₂ h2
    have h1p := (mem_filter.mp (hM₁E h1)).2
    have h2p := (mem_filter.mp (hM₂_sub_ER h2)).2
    exact ⟨fun h => h2p.1 (h ▸ h1p.1), fun h => h1p.2 (h ▸ h2p.2)⟩
  have hdisjM : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]; intro e h1 h2; exact (hdisj_v e h1 e h2).1 rfl
  refine ⟨M₁ ∪ M₂, C_L, C_R, union_subset (hM₁E.trans (filter_subset _ _)) (hM₂_sub_ER.trans (filter_subset _ _)),
    ?_, hCL, hCR, hcov, ?_⟩
  · intro e₁ h1 e₂ h2 hsh
    rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_union.mp h2 with h2' | h2'
    · exact hM₁m e₁ h1' e₂ h2' hsh
    · exfalso; rcases hsh with h | h
      · exact (hdisj_v e₁ h1' e₂ h2').1 h
      · exact (hdisj_v e₁ h1' e₂ h2').2 h
    · exfalso; rcases hsh with h | h
      · exact (hdisj_v e₂ h2' e₁ h1').1 h.symm
      · exact (hdisj_v e₂ h2' e₁ h1').2 h.symm
    · exact hM₂m e₁ h1' e₂ h2' hsh
  · rw [card_union_of_disjoint hdisjM, hM₁card, hM₂card]

end
end ExactFlickerTheorem.Research.PegBoardSprint33
