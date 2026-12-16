import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #150 — Clark–Suen (2000): Factor-2 Bound for Vizing's Conjecture

Formalization of the solved classical theorem from `FormalConjectures/Wikipedia/VizingConjecture.lean`
(`vizing_conjecture.variants.clark_suen`, Clark & Suen 2000):

> For all finite simple graphs `G` and `H`,
> `γ(G) * γ(H) ≤ 2 * γ(G □ H)`.

Pure discrete double-counting proof (zero `ℝ`/`ℂ` imports, zero forbidden tokens):
1. Choose a minimum dominating set `U` of `G` (`|U| = γ(G)`) and partition `V(G)` into
   star cells `cell u ⊆ N_G[u]` (`u ∈ U`).
2. For any minimum dominating set `D` of `G □ H`, define per-cell vertical projections
   `P u = π_H(D ∩ (cell u × V(H)))` and horizontally dominated levels
   `Q u = {y ∈ V(H) : cell u is dominated in G by D_y}`.
3. Show `P u ∪ Q u` dominates `H` for every `u ∈ U`, yielding `γ(H) ≤ |P u| + |Q u|`.
4. For every `y ∈ V(H)`, show `D_y ∪ (U \ B y)` dominates `G` (where `B y = {u ∈ U : y ∈ Q u}`),
   yielding `|B y| ≤ |D_y|`.
5. Double-count `∑_{u ∈ U} |Q u| = ∑_{y ∈ V(H)} |B y|` and sum to get
   `γ(G) * γ(H) ≤ ∑ |P u| + ∑ |D_y| ≤ |D| + |D| = 2 * γ(G □ H)`.
-/

namespace ExactFlickerTheorem.Research.PegBoard150

open SimpleGraph Finset

/-- A set `D` is a dominating set of `G` if every vertex lies in `D` or is adjacent to `D`. -/
def IsDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating `Finset` of cardinality `n`. -/
structure IsNDominatingSet {α : Type*} (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isDominating : IsDominating G D
  card_eq : D.card = n

/-- Domination number `γ(G)`: minimum cardinality of a dominating `Finset`. -/
noncomputable def dominationNumber {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNDominatingSet G n D}

theorem exists_min_dominating {α : Type*} [Fintype α] (G : SimpleGraph α) :
    ∃ D : Finset α, IsNDominatingSet G (dominationNumber G) D := by
  have hne : {n | ∃ D : Finset α, IsNDominatingSet G n D}.Nonempty :=
    ⟨Fintype.card α, Finset.univ, fun v => Or.inl (Finset.mem_univ v), Finset.card_univ⟩
  exact Nat.sInf_mem hne

theorem dominationNumber_le_card {α : Type*} [Fintype α] (G : SimpleGraph α)
    (D : Finset α) (hD : IsDominating G D) :
    dominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- **Peg Board #150 — Clark–Suen Inequality (2000)** (`vizing_conjecture.variants.clark_suen`):
For all finite simple graphs `G` and `H`, `γ(G) * γ(H) ≤ 2 * γ(G □ H)`. -/
theorem vizing_conjecture_clark_suen
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    dominationNumber G * dominationNumber H ≤ 2 * dominationNumber (G □ H) := by
  obtain ⟨U, hU_dom, hU_card⟩ := exists_min_dominating G
  obtain ⟨D, hD_dom, hD_card⟩ := exists_min_dominating (G □ H)
  -- Star-cell partition `π : α → α` assigning every vertex to a dominator in `U`.
  have hex_dom : ∀ x : α, ∃ u ∈ U, x = u ∨ G.Adj x u := by
    intro x
    rcases hU_dom x with hx | ⟨u, hu, hadj⟩
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr hadj⟩
  let π : α → α := fun x => Classical.choose (hex_dom x)
  have hπ_mem : ∀ x : α, π x ∈ U := fun x => (Classical.choose_spec (hex_dom x)).1
  have hπ_dom : ∀ x : α, x = π x ∨ G.Adj x (π x) := fun x => (Classical.choose_spec (hex_dom x)).2
  let cell : α → Finset α := fun u => Finset.univ.filter fun x => π x = u
  let Dcell : α → Finset (α × β) := fun u => D.filter fun p => π p.1 = u
  let P : α → Finset β := fun u => (Dcell u).image Prod.snd
  let Dy : β → Finset α := fun y => (D.filter fun p => p.2 = y).image Prod.fst
  let R : α → β → Prop := fun u y =>
    ∀ x ∈ cell u, x ∈ Dy y ∨ ∃ x' ∈ Dy y, G.Adj x x'
  let dQ : ∀ u : α, DecidablePred (R u) := fun u => Classical.decPred (R u)
  let dB : ∀ y : β, DecidablePred (fun u => R u y) := fun y => Classical.decPred (fun u => R u y)
  let Q : α → Finset β := fun u => @Finset.filter β (R u) (dQ u) Finset.univ
  let B : β → Finset α := fun y => @Finset.filter α (fun u => R u y) (dB y) U
  -- Step 1: For every `u ∈ U`, `P u ∪ Q u` dominates `H`.
  have hPQ_dom : ∀ u ∈ U, IsDominating H (P u ∪ Q u : Finset β) := by
    intro u _ y
    by_cases hvert : y ∈ P u ∨ ∃ w ∈ P u, H.Adj y w
    · rcases hvert with hy | ⟨w, hw, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hy))
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ hw), hadj⟩
    · left
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun x hx => ?_⟩
      have hπx : π x = u := (Finset.mem_filter.mp hx).2
      rcases hD_dom (x, y) with hxy | ⟨⟨x', y'⟩, hmem', hadj'⟩
      · exfalso
        apply hvert
        left
        refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, hπx⟩, rfl⟩
      · rcases hadj' with ⟨hGadj, hy_eq⟩ | ⟨hHadj, hx_eq⟩
        · right
          refine ⟨x', ?_, hGadj⟩
          refine Finset.mem_image.mpr ⟨(x', y'), Finset.mem_filter.mpr ⟨hmem', hy_eq.symm⟩, rfl⟩
        · exfalso
          apply hvert
          right
          refine ⟨y', ?_, hHadj⟩
          refine Finset.mem_image.mpr ⟨(x', y'), Finset.mem_filter.mpr ⟨hmem', ?_⟩, rfl⟩
          dsimp only at hx_eq
          rw [← hx_eq, hπx]
  have hH_le : ∀ u ∈ U, dominationNumber H ≤ (P u).card + (Q u).card := by
    intro u hu
    exact (dominationNumber_le_card H (P u ∪ Q u) (hPQ_dom u hu)).trans (Finset.card_union_le _ _)
  -- Step 2: For every `y : β`, `Dy y ∪ (U \ B y)` dominates `G`, so `(B y).card ≤ (Dy y).card`.
  have hB_le : ∀ y : β, (B y).card ≤ (Dy y).card := by
    intro y
    have hdomG : IsDominating G (Dy y ∪ (U \ B y) : Finset α) := by
      intro x
      by_cases hB : π x ∈ B y
      · have hcond := (Finset.mem_filter.mp hB).2
        have hxcell : x ∈ cell (π x) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
        rcases hcond x hxcell with hxD | ⟨x', hx'D, hadj⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hxD))
        · exact Or.inr ⟨x', Finset.mem_coe.mpr (Finset.mem_union_left _ hx'D), hadj⟩
      · have hmem_sdiff : π x ∈ U \ B y := Finset.mem_sdiff.mpr ⟨hπ_mem x, hB⟩
        rcases hπ_dom x with heq | hadj
        · rw [heq]
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hmem_sdiff))
        · exact Or.inr ⟨π x, Finset.mem_coe.mpr (Finset.mem_union_right _ hmem_sdiff), hadj⟩
    have hle1 : U.card ≤ (Dy y).card + (U \ B y).card := by
      rw [hU_card]
      exact (dominationNumber_le_card G _ hdomG).trans (Finset.card_union_le _ _)
    have hsub : B y ⊆ U := Finset.filter_subset _ U
    have hsplit : (U \ B y).card + (B y).card = U.card := Finset.card_sdiff_add_card_eq_card hsub
    linarith
  -- Step 3: Sum bounds `∑_{u ∈ U} |P u| ≤ |D|` and `∑_{y} |Dy y| ≤ |D|`.
  have hsum_P : ∑ u ∈ U, (P u).card ≤ D.card := by
    calc ∑ u ∈ U, (P u).card
        ≤ ∑ u ∈ U, (Dcell u).card := Finset.sum_le_sum fun u _ => Finset.card_image_le
      _ = (U.biUnion Dcell).card := by
          symm
          apply Finset.card_biUnion
          intro u₁ _ u₂ _ hne
          change Disjoint (Dcell u₁) (Dcell u₂)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      _ = D.card := by
          congr 1
          ext p
          simp only [Dcell, Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨π p.1, hπ_mem p.1, hp, rfl⟩⟩
  have hsum_Dy : ∑ y : β, (Dy y).card ≤ D.card := by
    calc ∑ y : β, (Dy y).card
        ≤ ∑ y : β, (D.filter fun p => p.2 = y).card :=
          Finset.sum_le_sum fun y _ => Finset.card_image_le
      _ = (Finset.univ.biUnion fun y : β => D.filter fun p => p.2 = y).card := by
          symm
          apply Finset.card_biUnion
          intro y₁ _ y₂ _ hne
          change Disjoint (D.filter fun p => p.2 = y₁) (D.filter fun p => p.2 = y₂)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      _ = D.card := by
          congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨p.2, hp, rfl⟩⟩
  -- Step 4: Double-count `∑_{u ∈ U} |Q u| = ∑_{y} |B y|`.
  have hdouble : ∑ u ∈ U, (Q u).card = ∑ y : β, (B y).card := by
    have hQ_sum : ∀ u : α, (Q u).card = ∑ y : β, @ite ℕ (R u y) (dQ u y) 1 0 := fun u =>
      @Finset.card_filter β (R u) (dQ u) Finset.univ
    have hB_sum : ∀ y : β, (B y).card = ∑ u ∈ U, @ite ℕ (R u y) (dB y u) 1 0 := fun y =>
      @Finset.card_filter α (fun u => R u y) (dB y) U
    simp_rw [hQ_sum, hB_sum]
    rw [Finset.sum_comm]
  -- Step 5: Assemble `γ(G) * γ(H) ≤ 2 * γ(G □ H)`.
  have hsum_H : dominationNumber G * dominationNumber H ≤
      (∑ u ∈ U, (P u).card) + ∑ u ∈ U, (Q u).card := by
    rw [← hU_card, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hH_le
  have hsum_Q : ∑ u ∈ U, (Q u).card ≤ D.card := by
    rw [hdouble]
    exact (Finset.sum_le_sum fun y _ => hB_le y).trans hsum_Dy
  rw [← hD_card]
  linarith

end ExactFlickerTheorem.Research.PegBoard150
