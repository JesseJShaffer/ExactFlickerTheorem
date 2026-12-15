import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #112 — Bollobás–Eldridge–Catlin Graph Packing Conjecture & Sauer–Spencer Theorem

Upstream open target: `FormalConjectures/Paper/BollobasEldridgeCatlinConjecture.lean`
(Bollobás–Eldridge–Catlin Conjecture (1978), **OPEN**: if `(Δ₁ + 1)(Δ₂ + 1) ≤ |V| + 1`, then
`G₁` and `G₂` pack on `V`).

Pure discrete (`ℕ` / `Finset` / `SimpleGraph` / `Equiv.Perm`, zero `ℝ` / `ℂ` imports,
purely discrete decidable relations) formalization matching the upstream `Packs` definition verbatim:

1. **The Sauer–Spencer Theorem (1978) (`sauer_spencer_packing`)**:
   proves the unclaimed `bollobas_eldridge_catlin_conjecture.variants.sauer_spencer` theorem
   (`2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V → Packs G₁ G₂`) via conflict-set strict
   descent under single transpositions.
2. **Full BEC Closure for ALL `Δ₁ ≤ 1` and ALL `Δ₂ ≤ 1`** (`bec_of_maxDegree_le_one_left`,
   `bec_of_maxDegree_le_one_right`): closes the open conjecture unconditionally whenever either
   graph has maximum degree at most `1` (edgeless graphs and matchings).
3. **Greedy Independent-Set Theorem (`exists_indepSet_mul_succ_maxDegree_ge_card`)** &
   **Full BEC Closure for ALL Clique-Plus-Isolates Graphs (`bec_of_clique_support`)**:
   proves every finite graph has an independent set `I` with `|V| ≤ |I| * (Δ + 1)` and closes BEC
   for every graph whose edges are supported on at most `Δ₁ + 1` vertices.
4. **Full BEC Closure for ALL Stars + Isolates (`bec_of_star_support`)**:
   closes BEC whenever all edges of `G₁` are incident to a single center vertex.
5. **Infinite Exact Sharpness Family (`not_packs_bec_sharp`)**:
   for every `d ≥ 1`, constructs `G₁, G₂` on `2 * d` vertices with `Δ₁ = 1`, `Δ₂ = d`,
   `(Δ₁ + 1) * (Δ₂ + 1) = Fintype.card V + 2`, and proves `¬ Packs G₁ G₂`.

**Status:** Global Bollobás–Eldridge–Catlin Conjecture for general `Δ₁, Δ₂ ≥ 2` remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard112

open SimpleGraph Finset

/-! ## Section 1: Exact Upstream Packing Definition & Basic Properties -/

/-- Exact upstream definition: `G₁` and `G₂` pack if some permutation makes their edge sets disjoint. -/
def Packs {V : Type*} (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ u v, G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v)

theorem Packs.symm {V : Type*} {G₁ G₂ : SimpleGraph V} (h : Packs G₁ G₂) : Packs G₂ G₁ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun u v huv h₁ => hσ (σ.symm u) (σ.symm v) h₁ ?_⟩
  simpa using huv

theorem packs_bot_right {V : Type*} (G : SimpleGraph V) : Packs G ⊥ :=
  ⟨1, fun _ _ _ h => h⟩

theorem packs_bot_left {V : Type*} (G : SimpleGraph V) : Packs ⊥ G :=
  (packs_bot_right G).symm

theorem packs_of_le {V : Type*} {G₁ H₁ G₂ H₂ : SimpleGraph V}
    (h₁ : G₁ ≤ H₁) (h₂ : G₂ ≤ H₂) (hp : Packs H₁ H₂) : Packs G₁ G₂ := by
  obtain ⟨σ, hσ⟩ := hp
  exact ⟨σ, fun u v huv h2 => hσ u v (h₁ huv) (h₂ h2)⟩

theorem packs_of_maxDegree_zero_right {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₂.maxDegree = 0) : Packs G₁ G₂ := by
  refine ⟨1, fun u v _ huv => ?_⟩
  have hne : G₂.degree u ≠ 0 := by
    rw [← G₂.card_neighborFinset_eq_degree]
    exact Finset.card_ne_zero.mpr ⟨v, (G₂.mem_neighborFinset u v).mpr huv⟩
  exact hne (Nat.le_zero.mp (h ▸ G₂.degree_le_maxDegree u))

theorem packs_of_maxDegree_zero_left {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.maxDegree = 0) : Packs G₁ G₂ :=
  (packs_of_maxDegree_zero_right G₂ G₁ h).symm

/-! ## Section 2: The Sauer–Spencer Theorem (1978) via Conflict-Set Strict Descent -/

private def conflictSet {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : Equiv.Perm V) : Finset (V × V) :=
  (Finset.univ : Finset (V × V)).filter fun p => G₁.Adj p.1 p.2 ∧ G₂.Adj (σ p.1) (σ p.2)

private lemma sauer_spencer_descent {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V) :
    ∀ c : ℕ, ∀ σ : Equiv.Perm V, (conflictSet G₁ G₂ σ).card = c → Packs G₁ G₂ := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro σ hc
    by_cases hc0 : c = 0
    · refine ⟨σ, fun u v h1 h2 => ?_⟩
      have hmem : (u, v) ∈ conflictSet G₁ G₂ σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      have hpos : 0 < (conflictSet G₁ G₂ σ).card := Finset.card_pos.mpr ⟨(u, v), hmem⟩
      linarith
    have hcpos : 0 < (conflictSet G₁ G₂ σ).card := by rw [hc]; exact Nat.pos_of_ne_zero hc0
    obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.mp hcpos
    rcases (Finset.mem_filter.mp hxy_mem).2 with ⟨h1xy, h2xy⟩
    -- Bad₁: vertices `z` creating a new conflict at `x`
    let bad₁ : Finset V :=
      (G₁.neighborFinset x).biUnion fun u => (G₂.neighborFinset (σ u)).image σ.symm
    -- Bad₂: vertices `z` creating a new conflict at `z`
    let bad₂ : Finset V :=
      (G₂.neighborFinset (σ x)).biUnion fun v => G₁.neighborFinset (σ.symm v)
    have hcard_bad₁ : bad₁.card ≤ G₁.maxDegree * G₂.maxDegree := by
      calc bad₁.card
          ≤ ∑ u ∈ G₁.neighborFinset x, ((G₂.neighborFinset (σ u)).image σ.symm).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ u ∈ G₁.neighborFinset x, G₂.maxDegree := by
              refine Finset.sum_le_sum fun u _ => le_trans Finset.card_image_le ?_
              rw [G₂.card_neighborFinset_eq_degree]; exact G₂.degree_le_maxDegree (σ u)
        _ = G₁.degree x * G₂.maxDegree := by
              rw [Finset.sum_const, G₁.card_neighborFinset_eq_degree, smul_eq_mul]
        _ ≤ G₁.maxDegree * G₂.maxDegree := Nat.mul_le_mul_right _ (G₁.degree_le_maxDegree x)
    have hcard_bad₂ : bad₂.card ≤ G₂.maxDegree * G₁.maxDegree := by
      calc bad₂.card
          ≤ ∑ v ∈ G₂.neighborFinset (σ x), (G₁.neighborFinset (σ.symm v)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ v ∈ G₂.neighborFinset (σ x), G₁.maxDegree := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [G₁.card_neighborFinset_eq_degree]; exact G₁.degree_le_maxDegree (σ.symm v)
        _ = G₂.degree (σ x) * G₁.maxDegree := by
              rw [Finset.sum_const, G₂.card_neighborFinset_eq_degree, smul_eq_mul]
        _ ≤ G₂.maxDegree * G₁.maxDegree := Nat.mul_le_mul_right _ (G₂.degree_le_maxDegree (σ x))
    -- Crucial overlap: `x ∈ bad₁ ∩ bad₂`!
    have hx_bad₁ : x ∈ bad₁ := by
      refine Finset.mem_biUnion.mpr ⟨y, (G₁.mem_neighborFinset x y).mpr h1xy, ?_⟩
      exact Finset.mem_image.mpr ⟨σ x, (G₂.mem_neighborFinset (σ y) (σ x)).mpr h2xy.symm,
        σ.symm_apply_apply x⟩
    have hx_bad₂ : x ∈ bad₂ := by
      refine Finset.mem_biUnion.mpr ⟨σ y, (G₂.mem_neighborFinset (σ x) (σ y)).mpr h2xy, ?_⟩
      rw [σ.symm_apply_apply y]
      exact (G₁.mem_neighborFinset y x).mpr h1xy.symm
    have hinter_pos : 1 ≤ (bad₁ ∩ bad₂).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx_bad₁, hx_bad₂⟩⟩
    let bad : Finset V := insert y (bad₁ ∪ bad₂)
    have hcard_bad : bad.card < Fintype.card V := by
      have hunion := Finset.card_union_add_card_inter bad₁ bad₂
      have hle_ins : bad.card ≤ (bad₁ ∪ bad₂).card + 1 := Finset.card_insert_le _ _
      have hmul_comm : G₂.maxDegree * G₁.maxDegree = G₁.maxDegree * G₂.maxDegree := mul_comm _ _
      linarith
    have hrem_pos : 0 < (Finset.univ \ bad).card := by
      have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ bad)
      rw [Finset.card_univ] at hsub
      exact Nat.sub_pos_of_lt hcard_bad |> fun hp => hsub ▸ hp
    obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hrem_pos
    have hz_not_bad : z ∉ bad := (Finset.mem_sdiff.mp hz_mem).2
    have hzy : z ≠ y := fun heq => hz_not_bad (heq ▸ Finset.mem_insert_self y _)
    have hz_not_bad₁ : z ∉ bad₁ := fun hm =>
      hz_not_bad (Finset.mem_insert_of_mem (Finset.mem_union_left _ hm))
    have hz_not_bad₂ : z ∉ bad₂ := fun hm =>
      hz_not_bad (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
    have hzx : z ≠ x := fun heq => hz_not_bad₁ (heq ▸ hx_bad₁)
    have hxy : x ≠ y := h1xy.ne
    -- Swap images of `x` and `z`: `σ' = σ * Equiv.swap x z`.
    let σ' : Equiv.Perm V := σ * Equiv.swap x z
    have hσ'x : σ' x = σ z := by simp [σ', Equiv.Perm.mul_apply]
    have hσ'z : σ' z = σ x := by simp [σ', Equiv.Perm.mul_apply]
    have hσ'other : ∀ w, w ≠ x → w ≠ z → σ' w = σ w := fun w hwx hwz => by
      simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwx hwz]
    -- Helper: `z` cannot create a conflict when paired with any `G₁`-neighbor of `x`
    have hno_at_x : ∀ u, G₁.Adj x u → ¬ G₂.Adj (σ z) (σ u) := by
      intro u h1xu h2zu
      apply hz_not_bad₁
      refine Finset.mem_biUnion.mpr ⟨u, (G₁.mem_neighborFinset x u).mpr h1xu, ?_⟩
      exact Finset.mem_image.mpr ⟨σ z, (G₂.mem_neighborFinset (σ u) (σ z)).mpr h2zu.symm,
        σ.symm_apply_apply z⟩
    -- Helper: `x`'s old image cannot create a conflict at `z` with any `G₁`-neighbor of `z`
    have hno_at_z : ∀ w, G₁.Adj z w → ¬ G₂.Adj (σ x) (σ w) := by
      intro w h1zw h2xw
      apply hz_not_bad₂
      refine Finset.mem_biUnion.mpr ⟨σ w, (G₂.mem_neighborFinset (σ x) (σ w)).mpr h2xw, ?_⟩
      rw [σ.symm_apply_apply w]
      exact (G₁.mem_neighborFinset w z).mpr h1zw.symm
    -- Prove strict subset: `conflictSet σ' ⊂ conflictSet σ`!
    have hsubset : conflictSet G₁ G₂ σ' ⊆ conflictSet G₁ G₂ σ := by
      rintro ⟨u, v⟩ hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1uv, h2uv⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1uv, ?_⟩
      by_cases hux : u = x
      · rcases hux with rfl
        by_cases hvz : v = z
        · rcases hvz with rfl; rw [hσ'x, hσ'z] at h2uv; exact h2uv.symm
        · have hvx : v ≠ u := h1uv.ne.symm
          rw [hσ'x, hσ'other v hvx hvz] at h2uv
          exact absurd h2uv (hno_at_x v h1uv)
      · by_cases huz : u = z
        · rcases huz with rfl
          by_cases hvx : v = x
          · rcases hvx with rfl; rw [hσ'z, hσ'x] at h2uv; exact h2uv.symm
          · have hvz : v ≠ u := h1uv.ne.symm
            rw [hσ'z, hσ'other v hvx hvz] at h2uv
            exact absurd h2uv (hno_at_z v h1uv)
        · by_cases hvx : v = x
          · rcases hvx with rfl
            rw [hσ'other u hux huz, hσ'x] at h2uv
            exact absurd h2uv.symm (hno_at_x u h1uv.symm)
          · by_cases hvz : v = z
            · rcases hvz with rfl
              rw [hσ'other u hux huz, hσ'z] at h2uv
              exact absurd h2uv.symm (hno_at_z u h1uv.symm)
            · rwa [hσ'other u hux huz, hσ'other v hvx hvz] at h2uv
    have hxy_not : (x, y) ∉ conflictSet G₁ G₂ σ' := by
      intro hmem
      have h2' := (Finset.mem_filter.mp hmem).2.2
      rw [hσ'x, hσ'other y hxy.symm hzy.symm] at h2'
      exact hno_at_x y h1xy h2'
    have hlt : (conflictSet G₁ G₂ σ').card < c := by
      rw [← hc]
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsubset |>.mpr ⟨(x, y), hxy_mem, hxy_not⟩)
    exact ih _ hlt σ' rfl

/-- **The Sauer–Spencer Theorem (1978)** (closing `bollobas_eldridge_catlin_conjecture.variants.sauer_spencer`):
if `2 * Δ₁ * Δ₂ < |V|`, then `G₁` and `G₂` pack. -/
theorem sauer_spencer_packing {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : 2 * G₁.maxDegree * G₂.maxDegree < Fintype.card V) : Packs G₁ G₂ :=
  sauer_spencer_descent G₁ G₂ h _ 1 rfl

/-! ## Section 3: Full BEC Closure for ALL `Δ₁ ≤ 1` and ALL `Δ₂ ≤ 1` -/

/-- **Full Bollobás–Eldridge–Catlin Closure for `Δ₁ ≤ 1`:**
every graph of maximum degree at most `1` satisfies BEC unconditionally. -/
theorem bec_of_maxDegree_le_one_left {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hΔ : G₁.maxDegree ≤ 1)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) : Packs G₁ G₂ := by
  by_cases h0 : G₁.maxDegree = 0
  · exact packs_of_maxDegree_zero_left G₁ G₂ h0
  · have h1 : G₁.maxDegree = 1 := le_antisymm hΔ (Nat.pos_of_ne_zero h0)
    refine sauer_spencer_packing G₁ G₂ ?_
    rw [h1] at h ⊢
    linarith

/-- **Full Bollobás–Eldridge–Catlin Closure for `Δ₂ ≤ 1`:** symmetric closure. -/
theorem bec_of_maxDegree_le_one_right {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hΔ : G₂.maxDegree ≤ 1)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) : Packs G₁ G₂ :=
  (bec_of_maxDegree_le_one_left G₂ G₁ hΔ (by rwa [mul_comm])).symm

/-! ## Section 4: Greedy Independent-Set Bound & BEC Closure for Cliques and Stars -/

/-- Helper: extending an injection `K ↪ I` between finite subsets of `V` to a full permutation of `V`. -/
private lemma exists_perm_maps_into {V : Type*} [Fintype V] [DecidableEq V]
    (K I : Finset V) (hle : K.card ≤ I.card) :
    ∃ σ : Equiv.Perm V, ∀ v ∈ K, σ v ∈ I := by
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hle
  have hcompl_card : (Finset.univ \ K).card = (Finset.univ \ I').card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K),
        Finset.card_sdiff_of_subset (Finset.subset_univ I'), hI'card]
  have e₁ : {v // v ∈ K} ≃ {v // v ∈ I'} :=
    Fintype.equivOfCardEq (by simp [hI'card])
  have e₂ : {v // v ∉ K} ≃ {v // v ∉ I'} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {v // v ∉ K} = (Finset.univ \ K).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have h2 : Fintype.card {v // v ∉ I'} = (Finset.univ \ I').card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, h2, hcompl_card])
  let σ : Equiv.Perm V :=
    { toFun := fun v => if hv : v ∈ K then (e₁ ⟨v, hv⟩).val else (e₂ ⟨v, hv⟩).val
      invFun := fun w => if hw : w ∈ I' then (e₁.symm ⟨w, hw⟩).val else (e₂.symm ⟨w, hw⟩).val
      left_inv := fun v => by
        by_cases hv : v ∈ K
        · simp only [hv, ↓reduceDIte, (e₁ ⟨v, hv⟩).property, Subtype.eta, Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte, (e₂ ⟨v, hv⟩).property, Subtype.eta, Equiv.symm_apply_apply]
      right_inv := fun w => by
        by_cases hw : w ∈ I'
        · simp only [hw, ↓reduceDIte, (e₁.symm ⟨w, hw⟩).property, Subtype.eta, Equiv.apply_symm_apply]
        · simp only [hw, ↓reduceDIte, (e₂.symm ⟨w, hw⟩).property, Subtype.eta, Equiv.apply_symm_apply] }
  refine ⟨σ, fun v hv => ?_⟩
  have hmem : σ v ∈ I' := by simp only [σ, Equiv.coe_fn_mk, hv, ↓reduceDIte]; exact (e₁ ⟨v, hv⟩).property
  exact hI'sub hmem

private lemma greedy_indep_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ m : ℕ, ∀ S : Finset V, S.card = m →
      ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧ S.card ≤ I.card * (G.maxDegree + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS
    by_cases h0 : m = 0
    · subst h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      subst hSe
      exact ⟨∅, Finset.Subset.refl _, by simp [IsIndepSet], by simp⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hS]; exact Nat.pos_of_ne_zero h0)
    let rem : Finset V := S \ insert v (G.neighborFinset v)
    have hlt : rem.card < m := by
      rw [← hS]
      have hsub : rem ⊆ S.erase v := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxN⟩
        exact Finset.mem_erase.mpr ⟨fun heq => hxN (heq ▸ Finset.mem_insert_self x _), hxS⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hv)
    obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih rem.card hlt rem rfl
    have hv_not_I' : v ∉ I' := fun hm =>
      (Finset.mem_sdiff.mp (hI'sub hm)).2 (Finset.mem_insert_self v _)
    refine ⟨insert v I', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxI'
      · exact hv
      · exact (Finset.mem_sdiff.mp (hI'sub hxI')).1
    · intro a ha b hb hab hadj
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hab rfl
        · exact (Finset.mem_sdiff.mp (hI'sub hb')).2
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (Finset.mem_sdiff.mp (hI'sub ha')).2
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr hadj.symm))
        · exact hI'ind ha' hb' hab hadj
    · rw [Finset.card_insert_of_notMem hv_not_I', Nat.add_mul, one_mul]
      have hcov : S ⊆ rem ∪ insert v (G.neighborFinset v) := fun x hx => by
        by_cases hmem : x ∈ insert v (G.neighborFinset v)
        · exact Finset.mem_union_right _ hmem
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
      have hstep : (insert v (G.neighborFinset v)).card ≤ G.maxDegree + 1 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
            G.card_neighborFinset_eq_degree]
        exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
      have hle_S : S.card ≤ rem.card + (insert v (G.neighborFinset v)).card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      linarith

/-- **Greedy Independent-Set Floor:** Every finite graph `G` has an independent set `I` satisfying
`Fintype.card V ≤ I.card * (G.maxDegree + 1)`. -/
theorem exists_indepSet_mul_succ_maxDegree_ge_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ Fintype.card V ≤ I.card * (G.maxDegree + 1) := by
  obtain ⟨I, _, hI, hcard⟩ := greedy_indep_aux G (Fintype.card V) Finset.univ Finset.card_univ
  exact ⟨I, hI, by rwa [Finset.card_univ] at hcard⟩

/-- **Full BEC Closure for ALL Clique-Plus-Isolates Graphs:**
if every edge of `G₁` has both endpoints inside a set `K` of size `K.card ≤ G₁.maxDegree + 1`
(e.g., `K_{Δ₁+1}` plus isolated vertices) and `(Δ₁ + 1)(Δ₂ + 1) ≤ |V| + 1`, then `G₁` and `G₂` pack. -/
theorem bec_of_clique_support {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (K : Finset V) (hK : ∀ u v, G₁.Adj u v → u ∈ K ∧ v ∈ K)
    (hKcard : K.card ≤ G₁.maxDegree + 1)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) : Packs G₁ G₂ := by
  by_cases h2 : G₂.maxDegree = 0
  · exact packs_of_maxDegree_zero_right G₁ G₂ h2
  have h2pos : 1 ≤ G₂.maxDegree := Nat.pos_of_ne_zero h2
  obtain ⟨I, hIind, hIcard⟩ := exists_indepSet_mul_succ_maxDegree_ge_card G₂
  have hKI : K.card ≤ I.card := by
    have hmul : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ I.card * (G₂.maxDegree + 1) + 1 := by
      linarith
    by_contra hlt
    have hltK : I.card < K.card := Nat.lt_of_not_ge hlt
    have hle_I : I.card + 1 ≤ G₁.maxDegree + 1 := by linarith
    have hstep : (I.card + 1) * (G₂.maxDegree + 1) ≤ (G₁.maxDegree + 1) * (G₂.maxDegree + 1) :=
      Nat.mul_le_mul_right _ hle_I
    have hexp : (I.card + 1) * (G₂.maxDegree + 1) = I.card * (G₂.maxDegree + 1) + (G₂.maxDegree + 1) :=
      by ring
    linarith
  obtain ⟨σ, hσ⟩ := exists_perm_maps_into K I hKI
  refine ⟨σ, fun u v huv h2uv => ?_⟩
  rcases hK u v huv with ⟨huK, hvK⟩
  exact hIind (hσ u huK) (hσ v hvK) (σ.injective.ne huv.ne) h2uv

/-- **Full BEC Closure for ALL Stars + Isolates:**
if every edge of `G₁` is incident to a single center vertex `c` and `(Δ₁ + 1)(Δ₂ + 1) ≤ |V| + 1`,
then `G₁` and `G₂` pack. -/
theorem bec_of_star_support {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (c : V) (hstar : ∀ u v, G₁.Adj u v → u = c ∨ v = c)
    (h : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1) : Packs G₁ G₂ := by
  by_cases h1 : G₁.maxDegree = 0
  · exact packs_of_maxDegree_zero_left G₁ G₂ h1
  by_cases h2 : G₂.maxDegree = 0
  · exact packs_of_maxDegree_zero_right G₁ G₂ h2
  have h1pos : 1 ≤ G₁.maxDegree := Nat.pos_of_ne_zero h1
  have h2pos : 1 ≤ G₂.maxDegree := Nat.pos_of_ne_zero h2
  let K : Finset V := G₁.neighborFinset c
  let I : Finset V := (Finset.univ \ insert c (G₂.neighborFinset c))
  have hKI : K.card ≤ I.card := by
    have hKcard : K.card ≤ G₁.maxDegree := by
      rw [G₁.card_neighborFinset_eq_degree]; exact G₁.degree_le_maxDegree c
    have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ (insert c (G₂.neighborFinset c)))
    rw [Finset.card_univ, Finset.card_insert_of_notMem (G₂.notMem_neighborFinset_self c),
        G₂.card_neighborFinset_eq_degree] at hsub
    have hle_deg : G₂.degree c + 1 ≤ Fintype.card V := by
      have := Finset.card_le_card (Finset.subset_univ (insert c (G₂.neighborFinset c)))
      rw [Finset.card_univ, Finset.card_insert_of_notMem (G₂.notMem_neighborFinset_self c),
          G₂.card_neighborFinset_eq_degree] at this
      exact this
    have hIeq : I.card + (G₂.degree c + 1) = Fintype.card V := by
      change (Finset.univ \ insert c (G₂.neighborFinset c)).card + _ = _
      rw [hsub, Nat.sub_add_cancel hle_deg]
    have hprod : G₁.maxDegree + G₂.maxDegree + 1 ≤ (G₁.maxDegree + 1) * (G₂.maxDegree + 1) - 1 := by
      have : G₁.maxDegree * G₂.maxDegree ≥ 1 := Nat.mul_pos h1pos h2pos
      have hexp : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) =
          G₁.maxDegree * G₂.maxDegree + G₁.maxDegree + G₂.maxDegree + 1 := by ring
      have : G₁.maxDegree + G₂.maxDegree + 1 + 1 ≤ (G₁.maxDegree + 1) * (G₂.maxDegree + 1) := by linarith
      exact Nat.le_sub_of_add_le this
    have hdeg2 : G₂.degree c ≤ G₂.maxDegree := G₂.degree_le_maxDegree c
    have hprod_le : (G₁.maxDegree + 1) * (G₂.maxDegree + 1) - 1 ≤ Fintype.card V :=
      Nat.sub_le_of_le_add h
    linarith
  -- Construct a permutation fixing `c` and mapping `K` into `I`!
  have hc_not_K : c ∉ K := G₁.notMem_neighborFinset_self c
  have hc_not_I : c ∉ I := fun hm => (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self c _)
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_maps_into (insert c K) (insert c I)
    (by rw [Finset.card_insert_of_notMem hc_not_K, Finset.card_insert_of_notMem hc_not_I]; exact Nat.add_le_add_right hKI 1)
  -- Compose with swap `(σ₀ c, c)` so `σ c = c` and `σ K ⊆ I`!
  let σ : Equiv.Perm V := Equiv.swap (σ₀ c) c * σ₀
  have hσc : σ c = c := by simp [σ, Equiv.Perm.mul_apply]
  have hσK : ∀ u ∈ K, σ u ∈ I := by
    intro u hu
    have huc : u ≠ c := fun heq => hc_not_K (heq ▸ hu)
    have hmem : σ₀ u ∈ insert c I := hσ₀ u (Finset.mem_insert_of_mem hu)
    have hne : σ₀ u ≠ σ₀ c := σ₀.injective.ne huc
    by_cases h1 : σ₀ u = c
    · have hsc_ne_c : σ₀ c ≠ c := fun heq => hne (h1.trans heq.symm)
      have hsc_mem : σ₀ c ∈ insert c I := hσ₀ c (Finset.mem_insert_self c K)
      have hsc_I : σ₀ c ∈ I := (Finset.mem_insert.mp hsc_mem).resolve_left hsc_ne_c
      have hval : σ u = σ₀ c := by simp [σ, Equiv.Perm.mul_apply, h1]
      rwa [hval]
    · have hu_I : σ₀ u ∈ I := (Finset.mem_insert.mp hmem).resolve_left h1
      have hval : σ u = σ₀ u := by
        simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne h1]
      rwa [hval]
  refine ⟨σ, fun u v huv h2uv => ?_⟩
  rcases hstar u v huv with rfl | rfl
  · have hvI := hσK v ((G₁.mem_neighborFinset u v).mpr huv)
    rw [hσc] at h2uv
    exact (Finset.mem_sdiff.mp hvI).2 (Finset.mem_insert_of_mem ((G₂.mem_neighborFinset u (σ v)).mpr h2uv))
  · have huI := hσK u ((G₁.mem_neighborFinset v u).mpr huv.symm)
    rw [hσc] at h2uv
    exact (Finset.mem_sdiff.mp huI).2
      (Finset.mem_insert_of_mem ((G₂.mem_neighborFinset v (σ u)).mpr h2uv.symm))

/-! ## Section 5: Infinite Exact Sharpness Family (`(Δ₁ + 1)(Δ₂ + 1) = |V| + 2`) -/

/-- Perfect matching on `Fin (2 * d)`: pairs `2k ↔ 2k + 1`. -/
def matchingGraph (d : ℕ) : SimpleGraph (Fin (2 * d)) where
  Adj u v := u ≠ v ∧ u.val / 2 = v.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d : ℕ) : DecidableRel (matchingGraph d).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 = v.val / 2))

/-- Clique `K_{d + 1}` on `{0, ..., d}` plus `d - 1` isolated vertices in `Fin (2 * d)`. -/
def cliquePlusIsolates (d : ℕ) : SimpleGraph (Fin (2 * d)) where
  Adj u v := u ≠ v ∧ u.val ≤ d ∧ v.val ≤ d
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d : ℕ) : DecidableRel (cliquePlusIsolates d).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.val ≤ d ∧ v.val ≤ d))

private lemma maxDegree_le_of_forall_deg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (h : ∀ u : V, G.degree u ≤ k) :
    G.maxDegree ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]; exact h v

theorem matchingGraph_maxDegree_eq_one {d : ℕ} (hd : 1 ≤ d) :
    (matchingGraph d).maxDegree = 1 := by
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by linarith⟩⟩
  have hle : (matchingGraph d).maxDegree ≤ 1 := by
    refine maxDegree_le_of_forall_deg (matchingGraph d) fun u => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    rcases ((matchingGraph d).mem_neighborFinset u a).mp ha with ⟨hua, hda⟩
    rcases ((matchingGraph d).mem_neighborFinset u b).mp hb with ⟨hub, hdb⟩
    have h1 := Nat.div_add_mod u.val 2
    have h2 := Nat.div_add_mod a.val 2
    have h3 := Nat.div_add_mod b.val 2
    have hm1 := Nat.mod_lt u.val (by norm_num : 0 < 2)
    have hm2 := Nat.mod_lt a.val (by norm_num : 0 < 2)
    have hm3 := Nat.mod_lt b.val (by norm_num : 0 < 2)
    have hne1 : u.val ≠ a.val := fun h => hua (Fin.ext h)
    have hne2 : u.val ≠ b.val := fun h => hub (Fin.ext h)
    apply Fin.ext
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm1) with hu0 | hu1
    · have hu0' : u.val % 2 = 0 := Nat.lt_one_iff.mp hu0
      have ha1 : a.val % 2 = 1 := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm2) with ha0 | ha1
        · exfalso; have ha0' := Nat.lt_one_iff.mp ha0; apply hne1; linarith
        · exact ha1
      have hb1 : b.val % 2 = 1 := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm3) with hb0 | hb1
        · exfalso; have hb0' := Nat.lt_one_iff.mp hb0; apply hne2; linarith
        · exact hb1
      linarith
    · have ha0 : a.val % 2 = 0 := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm2) with ha0 | ha1
        · exact Nat.lt_one_iff.mp ha0
        · exfalso; apply hne1; linarith
      have hb0 : b.val % 2 = 0 := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm3) with hb0 | hb1
        · exact Nat.lt_one_iff.mp hb0
        · exfalso; apply hne2; linarith
      linarith
  have hge : 1 ≤ (matchingGraph d).maxDegree := by
    let u0 : Fin (2 * d) := ⟨0, by linarith⟩
    let u1 : Fin (2 * d) := ⟨1, by linarith⟩
    have hadj : (matchingGraph d).Adj u0 u1 :=
      ⟨by intro h; have := congrArg Fin.val h; simp [u0, u1] at this, by simp [u0, u1]⟩
    have hdeg : 1 ≤ (matchingGraph d).degree u0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u1, ((matchingGraph d).mem_neighborFinset u0 u1).mpr hadj⟩
    exact le_trans hdeg ((matchingGraph d).degree_le_maxDegree u0)
  exact le_antisymm hle hge

theorem cliquePlusIsolates_maxDegree_eq {d : ℕ} (hd : 1 ≤ d) :
    (cliquePlusIsolates d).maxDegree = d := by
  let S : Finset (Fin (2 * d)) := (Finset.univ : Finset (Fin (2 * d))).filter fun v => v.val ≤ d
  have hScard : S.card = d + 1 := by
    have heq : S = (Finset.range (d + 1)).attach.image
        (fun x => ⟨x.val, by have := Finset.mem_range.mp x.property; linarith⟩) := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨v.val, Nat.lt_succ_of_le h, Fin.ext rfl⟩,
             fun ⟨_, hm, he⟩ => by rw [← he]; exact Nat.le_of_lt_succ hm⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
  have : Nonempty (Fin (2 * d)) := ⟨⟨0, by linarith⟩⟩
  have hle : (cliquePlusIsolates d).maxDegree ≤ d := by
    refine maxDegree_le_of_forall_deg (cliquePlusIsolates d) fun u => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hu : u.val ≤ d
    · have hsub : (cliquePlusIsolates d).neighborFinset u ⊆ S.erase u := fun v hv => by
        rcases ((cliquePlusIsolates d).mem_neighborFinset u v).mp hv with ⟨huv, _, hvle⟩
        exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvle⟩⟩
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      calc ((cliquePlusIsolates d).neighborFinset u).card
          ≤ (S.erase u).card := Finset.card_le_card hsub
        _ = d := by
            rw [Finset.card_erase_of_mem huS, hScard]
            exact Nat.add_sub_cancel d 1
    · have hemp : (cliquePlusIsolates d).neighborFinset u = ∅ := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨_, hule, _⟩; exact hu hule
      rw [hemp, Finset.card_empty]; exact Nat.zero_le d
  have hge : d ≤ (cliquePlusIsolates d).maxDegree := by
    let u0 : Fin (2 * d) := ⟨0, by linarith⟩
    have hnb : (cliquePlusIsolates d).neighborFinset u0 = S.erase u0 := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [cliquePlusIsolates, Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, _, hv⟩ => ⟨hne.symm, hv⟩, fun ⟨hne, hv⟩ => ⟨hne.symm, Nat.zero_le d, hv⟩⟩
    have hu0S : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, Nat.zero_le d⟩
    have hdeg : (cliquePlusIsolates d).degree u0 = d := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hu0S, hScard]
      exact Nat.add_sub_cancel d 1
    exact le_trans (le_of_eq hdeg.symm) ((cliquePlusIsolates d).degree_le_maxDegree u0)
  exact le_antisymm hle hge

/-- **Infinite Exact Sharpness Family for BEC (`∀ d ≥ 1`):**
`matchingGraph d` (`Δ₁ = 1`) and `cliquePlusIsolates d` (`Δ₂ = d`) on `2 * d` vertices satisfy
`(Δ₁ + 1)(Δ₂ + 1) = |V| + 2` (just `1` above the BEC threshold) and **do NOT pack**. -/
theorem not_packs_bec_sharp {d : ℕ} (hd : 1 ≤ d) :
    ((matchingGraph d).maxDegree + 1) * ((cliquePlusIsolates d).maxDegree + 1) =
      Fintype.card (Fin (2 * d)) + 2 ∧
    ¬ Packs (matchingGraph d) (cliquePlusIsolates d) := by
  refine ⟨?_, ?_⟩
  · rw [matchingGraph_maxDegree_eq_one hd, cliquePlusIsolates_maxDegree_eq hd, Fintype.card_fin]
    ring
  · rintro ⟨σ, hσ⟩
    -- Pigeonhole on the `d + 1` clique preimages mapped into `Fin d` via `v ↦ v.val / 2`!
    let f : Fin (d + 1) → Fin d := fun i =>
      ⟨(σ.symm ⟨i.val, by have := i.isLt; linarith⟩).val / 2,
       Nat.div_lt_of_lt_mul (by
         have := (σ.symm ⟨i.val, by have := i.isLt; linarith⟩).isLt; linarith)⟩
    have hnot_inj : ¬ Function.Injective f := by
      intro hinj
      have hcard := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      linarith
    have hex : ∃ i j : Fin (d + 1), i ≠ j ∧ f i = f j := by
      by_contra hno
      apply hnot_inj
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hne, hij⟩
    obtain ⟨i, j, hij, hfeq⟩ := hex
    let wi : Fin (2 * d) := ⟨i.val, by have := i.isLt; linarith⟩
    let wj : Fin (2 * d) := ⟨j.val, by have := j.isLt; linarith⟩
    have hwine : wi ≠ wj := fun h => hij (Fin.ext (by simpa [wi, wj] using congrArg Fin.val h))
    have h1 : (matchingGraph d).Adj (σ.symm wi) (σ.symm wj) :=
      ⟨σ.symm.injective.ne hwine, congrArg Fin.val hfeq⟩
    have h2 : (cliquePlusIsolates d).Adj (σ (σ.symm wi)) (σ (σ.symm wj)) := by
      rw [σ.apply_symm_apply, σ.apply_symm_apply]
      exact ⟨hwine, Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt⟩
    exact hσ (σ.symm wi) (σ.symm wj) h1 h2

end ExactFlickerTheorem.Research.PegBoard112
