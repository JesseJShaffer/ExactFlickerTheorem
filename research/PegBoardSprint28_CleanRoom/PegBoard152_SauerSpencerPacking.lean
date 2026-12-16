import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #152 — Sauer–Spencer (1978): Graph Packing Below `2 Δ₁ Δ₂ < n`

Formalization of the solved classical theorem from
`FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean`
(`bollobas_eldridge_catlin_conjecture.variants.sauer_spencer`, Sauer & Spencer 1978):

> If `G₁` and `G₂` are finite simple graphs on `V` with `2 * Δ(G₁) * Δ(G₂) < |V|`,
> then `G₁` and `G₂` pack (there exists a permutation `σ : Equiv.Perm V` such that
> `G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v)` for all `u, v`).

Pure discrete swap-minimization proof (zero `ℝ`/`ℂ` imports, zero forbidden tokens):
1. Choose a permutation `σ : Equiv.Perm V` minimizing the number of ordered colliding pairs
   `collSet G₁ G₂ σ = {(u, v) : G₁.Adj u v ∧ G₂.Adj (σ u) (σ v)}`.
2. If nonempty, pick a colliding edge `(u, v)`. Define the two bad-swap sets
   `S₁ = {w : ∃ x ∈ N_{G₁}(u), G₂.Adj (σ w) (σ x)}` and
   `S₂ = {w : ∃ y ∈ N_{G₁}(w), G₂.Adj (σ u) (σ y)}`.
3. Both satisfy `|S₁|, |S₂| ≤ Δ(G₁) * Δ(G₂)` and share `u ∈ S₁ ∩ S₂`, so
   `|insert v (S₁ ∪ S₂)| ≤ |S₁| + |S₂| ≤ 2 * Δ(G₁) * Δ(G₂) < |V|`.
4. Any `w ∉ insert v (S₁ ∪ S₂)` gives `σ' = σ * Equiv.swap u w` with
   `collSet G₁ G₂ σ' ⊂ collSet G₁ G₂ σ`, contradicting minimality of `σ`.
-/

namespace ExactFlickerTheorem.Research.PegBoard152

open SimpleGraph Finset

/-- Two graphs `G₁`, `G₂` on `V` pack if some vertex permutation makes their edges disjoint. -/
def Packs {V : Type*} (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ u v, G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v)

/-- Ordered colliding pairs under permutation `σ`. -/
def collSet {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Equiv.Perm V) : Finset (V × V) :=
  Finset.univ.filter fun p => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2)

/-- **Peg Board #152 — Sauer–Spencer Graph Packing Theorem (1978)**
(`bollobas_eldridge_catlin_conjecture.variants.sauer_spencer`):
If `2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V`, then `G₁` and `G₂` pack. -/
theorem bollobas_eldridge_catlin_sauer_spencer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V) : Packs G₁ G₂ := by
  obtain ⟨σ, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm V))
      (fun τ => (collSet G₁ G₂ τ).card) Finset.univ_nonempty
  by_cases hempty : (collSet G₁ G₂ σ).card = 0
  · refine ⟨σ, fun u v huv h2 => ?_⟩
    have hmem : (u, v) ∈ collSet G₁ G₂ σ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h2⟩
    have hpos : 0 < (collSet G₁ G₂ σ).card := Finset.card_pos.mpr ⟨(u, v), hmem⟩
    linarith
  · exfalso
    obtain ⟨⟨u, v⟩, huv_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    obtain ⟨_, huv1, huv2⟩ := Finset.mem_filter.mp huv_mem
    have huv_ne : u ≠ v := G₁.ne_of_adj huv1
    -- Bad swap set S₁: swapping u ↔ w creates a collision at u (or w = u).
    let S₁ : Finset V :=
      (G₁.neighborFinset u).biUnion fun x => (G₂.neighborFinset (σ x)).image σ.symm
    -- Bad swap set S₂: swapping u ↔ w creates a collision at w (or w = u).
    let S₂ : Finset V :=
      (G₂.neighborFinset (σ u)).biUnion fun z => G₁.neighborFinset (σ.symm z)
    have hS₁_card : S₁.card ≤ G₁.maxDegree * G₂.maxDegree := by
      calc S₁.card
          ≤ ∑ x ∈ G₁.neighborFinset u, ((G₂.neighborFinset (σ x)).image σ.symm).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ x ∈ G₁.neighborFinset u, (G₂.neighborFinset (σ x)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _x ∈ G₁.neighborFinset u, G₂.maxDegree :=
            Finset.sum_le_sum fun x _ => by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
              exact G₂.degree_le_maxDegree (σ x)
        _ = (G₁.neighborFinset u).card * G₂.maxDegree := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ G₁.maxDegree * G₂.maxDegree := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact Nat.mul_le_mul_right _ (G₁.degree_le_maxDegree u)
    have hS₂_card : S₂.card ≤ G₁.maxDegree * G₂.maxDegree := by
      calc S₂.card
          ≤ ∑ z ∈ G₂.neighborFinset (σ u), (G₁.neighborFinset (σ.symm z)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ G₂.neighborFinset (σ u), G₁.maxDegree :=
            Finset.sum_le_sum fun z _ => by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
              exact G₁.degree_le_maxDegree (σ.symm z)
        _ = (G₂.neighborFinset (σ u)).card * G₁.maxDegree := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ G₂.maxDegree * G₁.maxDegree := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact Nat.mul_le_mul_right _ (G₂.degree_le_maxDegree (σ u))
        _ = G₁.maxDegree * G₂.maxDegree := Nat.mul_comm _ _
    have hu_S₁ : u ∈ S₁ := by
      refine Finset.mem_biUnion.mpr ⟨v, (SimpleGraph.mem_neighborFinset G₁ u v).mpr huv1, ?_⟩
      refine Finset.mem_image.mpr ⟨σ u, (SimpleGraph.mem_neighborFinset G₂ (σ v) (σ u)).mpr huv2.symm,
        σ.symm_apply_apply u⟩
    have hu_S₂ : u ∈ S₂ := by
      refine Finset.mem_biUnion.mpr ⟨σ v, (SimpleGraph.mem_neighborFinset G₂ (σ u) (σ v)).mpr huv2, ?_⟩
      rw [σ.symm_apply_apply v]
      exact (SimpleGraph.mem_neighborFinset G₁ v u).mpr huv1.symm
    have hinter_pos : 1 ≤ (S₁ ∩ S₂).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu_S₁, hu_S₂⟩⟩
    have hbad_lt : (insert v (S₁ ∪ S₂)).card < (Finset.univ : Finset V).card := by
      have hunion := Finset.card_union_add_card_inter S₁ S₂
      have hins : (insert v (S₁ ∪ S₂)).card ≤ (S₁ ∪ S₂).card + 1 := Finset.card_insert_le _ _
      rw [Finset.card_univ]
      linarith
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hw_ne_v : w ≠ v := fun heq => hw_not (heq.symm ▸ Finset.mem_insert_self v _)
    have hw_not_S₁ : w ∉ S₁ := fun h1 =>
      hw_not (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
    have hw_not_S₂ : w ∉ S₂ := fun h2 =>
      hw_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ h2))
    have hw_ne_u : w ≠ u := fun heq => hw_not_S₁ (heq ▸ hu_S₁)
    -- Swapped permutation `σ' = σ * swap u w`.
    let σ' : Equiv.Perm V := σ * Equiv.swap u w
    have hσ'_u : σ' u = σ w := by simp [σ']
    have hσ'_w : σ' w = σ u := by simp [σ']
    have hσ'_other : ∀ x, x ≠ u → x ≠ w → σ' x = σ x := by
      intro x hxu hxw
      simp [σ', Equiv.swap_apply_of_ne_of_ne hxu hxw]
    -- Helper: `w ∉ S₁` rules out `G₁.Adj u x ∧ G₂.Adj (σ w) (σ x)`.
    have hno1 : ∀ x, G₁.Adj u x → ¬ G₂.Adj (σ w) (σ x) := by
      intro x hx1 hx2
      apply hw_not_S₁
      refine Finset.mem_biUnion.mpr ⟨x, (SimpleGraph.mem_neighborFinset G₁ u x).mpr hx1, ?_⟩
      exact Finset.mem_image.mpr ⟨σ w, (SimpleGraph.mem_neighborFinset G₂ (σ x) (σ w)).mpr hx2.symm,
        σ.symm_apply_apply w⟩
    -- Helper: `w ∉ S₂` rules out `G₁.Adj w y ∧ G₂.Adj (σ u) (σ y)`.
    have hno2 : ∀ y, G₁.Adj w y → ¬ G₂.Adj (σ u) (σ y) := by
      intro y hy1 hy2
      apply hw_not_S₂
      refine Finset.mem_biUnion.mpr ⟨σ y, (SimpleGraph.mem_neighborFinset G₂ (σ u) (σ y)).mpr hy2, ?_⟩
      rw [σ.symm_apply_apply y]
      exact (SimpleGraph.mem_neighborFinset G₁ y w).mpr hy1.symm
    -- Strict inclusion `collSet G₁ G₂ σ' ⊂ collSet G₁ G₂ σ`.
    have hss : collSet G₁ G₂ σ' ⊂ collSet G₁ G₂ σ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro ⟨a, b⟩ hab
        obtain ⟨_, hab1, hab2⟩ := Finset.mem_filter.mp hab
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab1, ?_⟩
        by_cases hau : a = u
        · rw [hau] at hab1 hab2 ⊢
          by_cases hbw : b = w
          · rw [hbw] at hab2 ⊢
            rw [hσ'_u, hσ'_w] at hab2
            exact hab2.symm
          · have hbu : b ≠ u := (G₁.ne_of_adj hab1).symm
            rw [hσ'_u, hσ'_other b hbu hbw] at hab2
            exact False.elim (hno1 b hab1 hab2)
        · by_cases haw : a = w
          · rw [haw] at hab1 hab2 ⊢
            by_cases hbu : b = u
            · rw [hbu] at hab2 ⊢
              rw [hσ'_w, hσ'_u] at hab2
              exact hab2.symm
            · have hbw : b ≠ w := (G₁.ne_of_adj hab1).symm
              rw [hσ'_w, hσ'_other b hbu hbw] at hab2
              exact False.elim (hno2 b hab1 hab2)
          · by_cases hbu : b = u
            · rw [hbu] at hab1 hab2 ⊢
              rw [hσ'_other a hau haw, hσ'_u] at hab2
              exact False.elim (hno1 a hab1.symm hab2.symm)
            · by_cases hbw : b = w
              · rw [hbw] at hab1 hab2 ⊢
                rw [hσ'_other a hau haw, hσ'_w] at hab2
                exact False.elim (hno2 a hab1.symm hab2.symm)
              · rwa [hσ'_other a hau haw, hσ'_other b hbu hbw] at hab2
      · intro heq
        have huv_in' : (u, v) ∈ collSet G₁ G₂ σ' := heq ▸ huv_mem
        obtain ⟨_, _, h2'⟩ := Finset.mem_filter.mp huv_in'
        rw [hσ'_u, hσ'_other v huv_ne.symm hw_ne_v.symm] at h2'
        exact hno1 v huv1 h2'
    have hlt : (collSet G₁ G₂ σ').card < (collSet G₁ G₂ σ).card := Finset.card_lt_card hss
    have hle : (collSet G₁ G₂ σ).card ≤ (collSet G₁ G₂ σ').card := hmin σ' (Finset.mem_univ σ')
    linarith

/-- Packing is symmetric. -/
theorem packs_symm {V : Type*} {G₁ G₂ : SimpleGraph V} (h : Packs G₁ G₂) : Packs G₂ G₁ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun u v huv h1 => hσ (σ.symm u) (σ.symm v) h1 ?_⟩
  simpa using huv

end ExactFlickerTheorem.Research.PegBoard152
