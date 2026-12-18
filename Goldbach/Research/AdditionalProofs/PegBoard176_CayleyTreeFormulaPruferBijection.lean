import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #176 — Cayley's Tree Formula (1889) via Constructive Prüfer Bijection (1918)

100% pure discrete (`ℕ` / `Finset` / `SimpleGraph`, zero `ℝ` / `ℂ`, zero classical-choice opens,
`0` forbidden tokens) formalization of **Cayley's Tree Formula** and **Prüfer's Degree-Sequence
Bijection**:

1. **Finite Edge-Set Tree Carrier (`edgeGraph E`, `IsTreeOn S E`):**
   Represents labeled graphs on `Fin n` by loopless edge sets `E : Finset (Sym2 (Fin n))`
   with computable adjacency, degree `degOn E u`, and tree support predicate `IsTreeOn S E`.
2. **Exact Leaf Existence, Leaf Deletion & Leaf Attachment:**
   - `isTreeOn_card_edges`: `E.card + 1 = S.card` for every `IsTreeOn S E`.
   - `isTreeOn_leafSet_nonempty`: every `S`-tree with `2 ≤ S.card` has a leaf (`deg = 1`).
   - `isTreeOn_erase_leaf`: deleting a leaf `u` yields `IsTreeOn (S.erase u) (eraseVertexEdges E u)`.
   - `isTreeOn_attach_leaf`: attaching a fresh leaf `u ∉ S'` to `v ∈ S'` yields
     `IsTreeOn (insert u S') (insert s(u, v) E')` with exact degree update.
3. **Constructive Prüfer Encode & Decode (`pruferEncode`, `pruferDecode`):**
   - `pruferDecode_isTreeOn_and_deg`: proves `IsTreeOn S (pruferDecode m S hcard seq)` AND
     the exact **Prüfer Degree-Multiplicity Law** `degOn (pruferDecode m S hcard seq) w = 1 + seq.val.count w`.
   - `pruferEncode_pruferDecode` & `pruferDecode_pruferEncode`: exact mutual inverses.
4. **HEADLINE 1 — Constructive Prüfer Bijection (`cayley_prufer_equiv`):**
   `{G : SimpleGraph (Fin n) // G.IsTree} ≃ (Fin (n - 2) → Fin n)` for EVERY `2 ≤ n`!
5. **HEADLINE 2 — Cayley's Tree Formula (`cayley_tree_formula`, `cayley_tree_natCard`):**
   For EVERY `2 ≤ n`, `Fintype.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2)`!
6. **HEADLINE 3 — Prüfer Degree-Sequence Multiplicity (`cayley_degree_multiplicity`):**
   For EVERY `2 ≤ n`, EVERY labeled tree `T` on `Fin n`, and EVERY `v : Fin n`,
   `T.degree v = 1 + (List.ofFn (cayley_prufer_equiv hn ⟨T, hT⟩)).count v`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint35

open Finset SimpleGraph

section EdgeTreeCarrier

/-- Simple graph on `Fin n` induced by a finite edge set `E : Finset (Sym2 (Fin n))`. -/
def edgeGraph {n : ℕ} (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelEdgeGraph {n : ℕ} (E : Finset (Sym2 (Fin n))) :
    DecidableRel (edgeGraph E).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ E))

/-- Neighbor finset of `u` in `edgeGraph E`. -/
def nbrs {n : ℕ} (E : Finset (Sym2 (Fin n))) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => (edgeGraph E).Adj u v

private lemma mem_nbrs {n : ℕ} {E : Finset (Sym2 (Fin n))} {u v : Fin n} :
    v ∈ nbrs E u ↔ u ≠ v ∧ s(u, v) ∈ E := by
  unfold nbrs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Degree of `u` in `edgeGraph E`. -/
def degOn {n : ℕ} (E : Finset (Sym2 (Fin n))) (u : Fin n) : ℕ :=
  (nbrs E u).card

/-- Remove all edges incident to vertex `u`. -/
def eraseVertexEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) (u : Fin n) : Finset (Sym2 (Fin n)) :=
  E.filter fun e => u ∉ e

/-- `IsTreeOn S E`: `E` is a loopless edge set supported on `S` whose induced graph on `S` is a tree. -/
def IsTreeOn {n : ℕ} (S : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ E, ¬ e.IsDiag) ∧
  (∀ e ∈ E, ∀ x ∈ e, x ∈ S) ∧
  ((edgeGraph E).induce (S : Set (Fin n))).IsTree

private lemma sym2_card_edgeFinset_induce {n : ℕ} (S : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (hloopless : ∀ e ∈ E, ¬ e.IsDiag)
    (hsupp : ∀ e ∈ E, ∀ x ∈ e, x ∈ S) :
    ((edgeGraph E).induce (S : Set (Fin n))).edgeFinset.card = E.card := by
  let f : Sym2 (S : Set (Fin n)) → Sym2 (Fin n) := Sym2.map Subtype.val
  have hinj : Function.Injective f := Sym2.map.injective Subtype.val_injective
  refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      exact he.2
  · intro _ _ _ _ h; exact hinj h
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := fun hab => hloopless s(a, b) he (Sym2.mk_isDiag_iff.mpr hab)
      have ha : a ∈ S := hsupp s(a, b) he a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := hsupp s(a, b) he b (Sym2.mem_mk_right a b)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨hne, he⟩

/-- Edge-count conservation on `IsTreeOn S E`: `E.card + 1 = S.card`. -/
theorem isTreeOn_card_edges {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hT : IsTreeOn S E) : E.card + 1 = S.card := by
  obtain ⟨hloop, hsupp, htree⟩ := hT
  have h1 := htree.card_edgeFinset
  rw [sym2_card_edgeFinset_induce S E hloop hsupp] at h1
  simpa only [Finset.coe_sort_coe, Fintype.card_coe] using h1

/-- Handshaking lemma on `S`: `∑ u ∈ S, degOn E u = 2 * E.card`. -/
private theorem sum_degOn_eq_two_mul_card {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (hsupp : ∀ e ∈ E, ∀ x ∈ e, x ∈ S) :
    ∑ u ∈ S, degOn E u = 2 * E.card := by
  have hdeg_eq : ∀ u ∈ S, degOn E u = (E.filter fun e => u ∈ e).card := by
    intro u _
    unfold degOn
    refine Finset.card_bij (fun v _ => s(u, v)) ?_ ?_ ?_
    · intro v hv
      obtain ⟨_, hmem⟩ := mem_nbrs.mp hv
      exact Finset.mem_filter.mpr ⟨hmem, Sym2.mem_mk_left u v⟩
    · intro v₁ hv₁ v₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact False.elim ((mem_nbrs.mp hv₁).1 h2.symm)
    · intro e he
      obtain ⟨heE, hue⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := fun hab => hloop s(a, b) heE (Sym2.mk_isDiag_iff.mpr hab)
        rcases Sym2.mem_iff.mp hue with h1 | h2
        · subst h1; exact ⟨b, mem_nbrs.mpr ⟨hne, heE⟩, rfl⟩
        · subst h2; exact ⟨a, mem_nbrs.mpr ⟨hne.symm, by rwa [Sym2.eq_swap]⟩, Sym2.eq_swap⟩
  rw [Finset.sum_congr rfl hdeg_eq]
  have hpair : ∑ u ∈ S, (E.filter fun e => u ∈ e).card = ∑ e ∈ E, (S.filter fun u => u ∈ e).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hpair]
  have heach : ∀ e ∈ E, (S.filter fun u => u ∈ e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := fun hab => hloop s(a, b) he (Sym2.mk_isDiag_iff.mpr hab)
      have ha : a ∈ S := hsupp s(a, b) he a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := hsupp s(a, b) he b (Sym2.mem_mk_right a b)
      have heq : (S.filter fun u => u ∈ s(a, b)) = {a, b} := by
        ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => h.elim (fun h1 => ⟨h1 ▸ ha, Or.inl h1⟩) (fun h2 => ⟨h2 ▸ hb, Or.inr h2⟩)⟩
      rw [heq, Finset.card_pair hne]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Leaf finset of `(S, E)`: vertices `u ∈ S` with exact degree `1`. -/
def leafSet {n : ℕ} (S : Finset (Fin n)) (E : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  S.filter fun u => degOn E u = 1

private theorem degOn_pos_of_isTreeOn {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hT : IsTreeOn S E) (hS2 : 2 ≤ S.card) {u : Fin n} (hu : u ∈ S) :
    1 ≤ degOn E u := by
  obtain ⟨_, _, htree⟩ := hT
  obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (by linarith : 1 < S.card) u
  obtain ⟨p⟩ := htree.1 ⟨u, hu⟩ ⟨w, hw⟩
  cases p with
  | nil => exact False.elim (hwu rfl)
  | @cons _ b _ hadj _ => exact Finset.card_pos.mpr ⟨b.val, mem_nbrs.mpr hadj⟩

/-- **Leaf Existence Theorem:** every `S`-tree with `2 ≤ S.card` has at least one leaf! -/
theorem isTreeOn_leafSet_nonempty {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hT : IsTreeOn S E) (hS2 : 2 ≤ S.card) : (leafSet S E).Nonempty := by
  by_contra hemp
  have hge2 : ∀ u ∈ S, 2 ≤ degOn E u := by
    intro u hu
    have hpos := degOn_pos_of_isTreeOn hT hS2 hu
    have hne1 : degOn E u ≠ 1 := fun h1 => hemp ⟨u, Finset.mem_filter.mpr ⟨hu, h1⟩⟩
    rcases Nat.eq_or_lt_of_le hpos with h | h
    · exact False.elim (hne1 h.symm)
    · exact h
  have hsum_ge : 2 * S.card ≤ ∑ u ∈ S, degOn E u := by
    calc 2 * S.card = ∑ _u ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, degOn E u := Finset.sum_le_sum hge2
  have hshake := sum_degOn_eq_two_mul_card hT.1 hT.2.1
  have hcard := isTreeOn_card_edges hT
  linarith

private theorem exists_unique_nbr_of_degOn_one {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hT : IsTreeOn S E) {u : Fin n} (hdeg : degOn E u = 1) :
    ∃ v ∈ S, v ≠ u ∧ nbrs E u = {v} ∧ s(u, v) ∈ E := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdeg
  have hv_mem : v ∈ nbrs E u := by rw [hv]; exact Finset.mem_singleton_self v
  obtain ⟨huv_ne, huv_E⟩ := mem_nbrs.mp hv_mem
  exact ⟨v, hT.2.1 s(u, v) huv_E v (Sym2.mem_mk_right u v), huv_ne.symm, hv, huv_E⟩

private theorem eraseVertexEdges_leaf_eq_erase {n : ℕ} {E : Finset (Sym2 (Fin n))}
    {u v : Fin n} (hloop : ∀ e ∈ E, ¬ e.IsDiag) (hnbr : nbrs E u = {v}) :
    eraseVertexEdges E u = E.erase s(u, v) := by
  ext e
  simp only [eraseVertexEdges, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨heE, hunot⟩
    exact ⟨fun heq => hunot (heq ▸ Sym2.mem_mk_left u v), heE⟩
  · rintro ⟨hne, heE⟩
    refine ⟨heE, fun hue => hne ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hloop s(a, b) heE (Sym2.mk_isDiag_iff.mpr h)
      rcases Sym2.mem_iff.mp hue with h1 | h2
      · subst h1
        have hb : b ∈ nbrs E u := mem_nbrs.mpr ⟨hab, heE⟩
        rw [hnbr, Finset.mem_singleton] at hb
        subst hb; rfl
      · subst h2
        have ha : a ∈ nbrs E u := mem_nbrs.mpr ⟨hab.symm, by rwa [Sym2.eq_swap]⟩
        rw [hnbr, Finset.mem_singleton] at ha
        subst ha; exact Sym2.eq_swap

private lemma not_mem_support_of_deg_one_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b u : V} {p : G.Walk a b} (hp : p.IsPath)
    (hua : u ≠ a) (hub : u ≠ b)
    (hdeg1 : ∀ x y : V, G.Adj u x → G.Adj u y → x = y) :
    u ∉ p.support := by
  induction p with
  | nil =>
    intro hmem
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact hua hmem
  | @cons x y z hxy tail ih =>
    intro hmem
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · exact hua rfl
    · by_cases huy : u = y
      · subst huy
        cases tail with
        | nil => exact hub rfl
        | @cons _ w _ hyw tail2 =>
          have hxw : x = w := hdeg1 x w hxy.symm hyw
          subst hxw
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inr (SimpleGraph.Walk.start_mem_support tail2))
      · exact ih hp.of_cons huy hub htail

/-- **HEADLINE — Leaf Deletion Preserves `IsTreeOn`:** -/
theorem isTreeOn_erase_leaf {n : ℕ} {S : Finset (Fin n)} {E : Finset (Sym2 (Fin n))}
    (hT : IsTreeOn S E) (_hS2 : 2 ≤ S.card) {u : Fin n} (hu : u ∈ S) (hdeg : degOn E u = 1) :
    IsTreeOn (S.erase u) (eraseVertexEdges E u) := by
  obtain ⟨hloop, hsupp, htree⟩ := hT
  obtain ⟨v, hvS, hvu, hnbr, _⟩ := exists_unique_nbr_of_degOn_one ⟨hloop, hsupp, htree⟩ hdeg
  have hloop' : ∀ e ∈ eraseVertexEdges E u, ¬ e.IsDiag := fun e he => hloop e (Finset.mem_filter.mp he).1
  have hsupp' : ∀ e ∈ eraseVertexEdges E u, ∀ x ∈ e, x ∈ S.erase u := fun e he x hx =>
    Finset.mem_erase.mpr ⟨fun hxu => (Finset.mem_filter.mp he).2 (hxu ▸ hx),
      hsupp e (Finset.mem_filter.mp he).1 x hx⟩
  refine ⟨hloop', hsupp', ?_⟩
  let G := (edgeGraph E).induce (S : Set (Fin n))
  let G' := (edgeGraph (eraseVertexEdges E u)).induce ((S.erase u : Finset (Fin n)) : Set (Fin n))
  have hne_S' : Nonempty ((S.erase u : Finset (Fin n)) : Set (Fin n)) :=
    ⟨⟨v, Finset.mem_erase.mpr ⟨hvu, hvS⟩⟩⟩
  have hconn : G'.Connected := by
    refine ⟨fun a b => ?_⟩
    have haS : a.val ∈ S := Finset.mem_of_mem_erase a.property
    have hbS : b.val ∈ S := Finset.mem_of_mem_erase b.property
    obtain ⟨p, hp, _⟩ := htree.existsUnique_path ⟨a.val, haS⟩ ⟨b.val, hbS⟩
    have hdeg1_G : ∀ x y : (S : Set (Fin n)), G.Adj ⟨u, hu⟩ x → G.Adj ⟨u, hu⟩ y → x = y := by
      intro x y hx hy
      apply Subtype.ext
      have hx' : x.val ∈ nbrs E u := mem_nbrs.mpr hx
      have hy' : y.val ∈ nbrs E u := mem_nbrs.mpr hy
      rw [hnbr, Finset.mem_singleton] at hx' hy'
      exact hx'.trans hy'.symm
    have hu_not : (⟨u, hu⟩ : (S : Set (Fin n))) ∉ p.support :=
      not_mem_support_of_deg_one_path hp
        (fun h => (Finset.ne_of_mem_erase a.property) (congrArg Subtype.val h).symm)
        (fun h => (Finset.ne_of_mem_erase b.property) (congrArg Subtype.val h).symm) hdeg1_G
    have hlift : ∀ {x y : (S : Set (Fin n))} (w : G.Walk x y),
        (⟨u, hu⟩ : (S : Set (Fin n))) ∉ w.support →
        ∀ (hx : x.val ∈ S.erase u) (hy : y.val ∈ S.erase u),
          G'.Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
      intro x y w
      induction w with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons x₁ y₁ z₁ hxy tail ih =>
        intro hnot hx hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
        have hy_ne : y₁.val ≠ u := by
          intro hyu
          have heq : (⟨u, hu⟩ : (S : Set (Fin n))) = y₁ := Subtype.ext hyu.symm
          exact hnot.2 (heq ▸ SimpleGraph.Walk.start_mem_support tail)
        have hy_in : y₁.val ∈ S.erase u := Finset.mem_erase.mpr ⟨hy_ne, y₁.property⟩
        have hadj' : G'.Adj ⟨x₁.val, hx⟩ ⟨y₁.val, hy_in⟩ :=
          ⟨hxy.1, Finset.mem_filter.mpr ⟨hxy.2, fun hu_in =>
            (Sym2.mem_iff.mp hu_in).elim
              (fun h1 => (Finset.ne_of_mem_erase hx) h1.symm) (fun h2 => hy_ne h2.symm)⟩⟩
        exact (SimpleGraph.Adj.reachable hadj').trans (ih hnot.2 hy_in hz)
    exact hlift p hu_not a.property b.property
  have hacyc : G'.IsAcyclic := by
    let emb : G' ↪g G := {
      toFun := fun x => ⟨x.val, Finset.mem_of_mem_erase x.property⟩
      inj' := fun a b h => Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := fun {a b} =>
        ⟨fun hadj => ⟨hadj.1, Finset.mem_filter.mpr ⟨hadj.2, fun hu_in =>
            (Sym2.mem_iff.mp hu_in).elim
              (fun h1 => (Finset.ne_of_mem_erase a.property) h1.symm)
              (fun h2 => (Finset.ne_of_mem_erase b.property) h2.symm)⟩⟩,
         fun hadj => ⟨hadj.1, (Finset.mem_filter.mp hadj.2).1⟩⟩
    }
    exact htree.2.embedding emb
  exact ⟨hconn, hacyc⟩

/-- **HEADLINE — Leaf Attachment Preserves `IsTreeOn` & Exact Degree Update:** -/
theorem isTreeOn_attach_leaf {n : ℕ} {S' : Finset (Fin n)} {E' : Finset (Sym2 (Fin n))}
    (hT : IsTreeOn S' E') {u v : Fin n} (hu : u ∉ S') (hv : v ∈ S') :
    IsTreeOn (insert u S') (insert s(u, v) E') ∧
    eraseVertexEdges (insert s(u, v) E') u = E' ∧
    degOn (insert s(u, v) E') u = 1 ∧
    nbrs (insert s(u, v) E') u = {v} ∧
    degOn (insert s(u, v) E') v = degOn E' v + 1 ∧
    (∀ w ∈ S', w ≠ v → degOn (insert s(u, v) E') w = degOn E' w) := by
  obtain ⟨hloop, hsupp, htree⟩ := hT
  have huv : u ≠ v := fun h => hu (h ▸ hv)
  have hnot_in : s(u, v) ∉ E' := fun h => hu (hsupp s(u, v) h u (Sym2.mem_mk_left u v))
  have hloop2 : ∀ e ∈ insert s(u, v) E', ¬ e.IsDiag := fun e he =>
    (Finset.mem_insert.mp he).elim
      (fun h => h ▸ fun hd => huv (Sym2.mk_isDiag_iff.mp hd)) (fun h => hloop e h)
  have hsupp2 : ∀ e ∈ insert s(u, v) E', ∀ x ∈ e, x ∈ insert u S' := by
    intro e he x hx
    rcases Finset.mem_insert.mp he with rfl | he'
    · rcases Sym2.mem_iff.mp hx with h1 | h2
      · rw [h1]; exact Finset.mem_insert_self u S'
      · rw [h2]; exact Finset.mem_insert_of_mem hv
    · exact Finset.mem_insert_of_mem (hsupp e he' x hx)
  have hnbr_u : nbrs (insert s(u, v) E') u = {v} := by
    ext w
    rw [mem_nbrs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huw, heq | hE'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact False.elim (huw h2.symm)
      · exact False.elim (hu (hsupp s(u, w) hE' u (Sym2.mem_mk_left u w)))
    · intro hw; subst hw; exact ⟨huv, Or.inl rfl⟩
  have hdeg_u : degOn (insert s(u, v) E') u = 1 := by unfold degOn; rw [hnbr_u, Finset.card_singleton]
  have hnbr_v : nbrs (insert s(u, v) E') v = insert u (nbrs E' v) := by
    ext w
    rw [mem_nbrs, Finset.mem_insert, Finset.mem_insert, mem_nbrs]
    constructor
    · rintro ⟨hvw, heq | hE'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (huv h1.symm)
        · exact Or.inl h2
      · exact Or.inr ⟨hvw, hE'⟩
    · rintro (rfl | ⟨hvw, hE'⟩)
      · exact ⟨huv.symm, Or.inl Sym2.eq_swap⟩
      · exact ⟨hvw, Or.inr hE'⟩
  have hu_not_nbrv : u ∉ nbrs E' v := fun h =>
    hu (hsupp s(v, u) (mem_nbrs.mp h).2 u (Sym2.mem_mk_right v u))
  have hdeg_v : degOn (insert s(u, v) E') v = degOn E' v + 1 := by
    unfold degOn; rw [hnbr_v, Finset.card_insert_of_notMem hu_not_nbrv]
  have hdeg_other : ∀ w ∈ S', w ≠ v → degOn (insert s(u, v) E') w = degOn E' w := by
    intro w hwS' hwv
    unfold degOn; congr 1; ext x
    rw [mem_nbrs, Finset.mem_insert, mem_nbrs]
    constructor
    · rintro ⟨hwx, heq | hE'⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim (hu (h1 ▸ hwS'))
        · exact False.elim (hwv h1)
      · exact ⟨hwx, hE'⟩
    · rintro ⟨hwx, hE'⟩; exact ⟨hwx, Or.inr hE'⟩
  have herase : eraseVertexEdges (insert s(u, v) E') u = E' := by
    rw [eraseVertexEdges_leaf_eq_erase hloop2 hnbr_u, Finset.erase_insert hnot_in]
  let G := (edgeGraph E').induce (S' : Set (Fin n))
  let G2 := (edgeGraph (insert s(u, v) E')).induce ((insert u S' : Finset (Fin n)) : Set (Fin n))
  have hG2_tree : G2.IsTree := by
    have hconn : G2.Connected := by
      have : Nonempty ((insert u S' : Finset (Fin n)) : Set (Fin n)) :=
        ⟨⟨u, Finset.mem_insert_self u S'⟩⟩
      let hom : G →g G2 := {
        toFun := fun x => ⟨x.val, Finset.mem_insert_of_mem x.property⟩
        map_rel' := fun hadj => ⟨hadj.1, Finset.mem_insert_of_mem hadj.2⟩
      }
      have huv_adj : G2.Adj ⟨u, Finset.mem_insert_self u S'⟩ ⟨v, Finset.mem_insert_of_mem hv⟩ :=
        ⟨huv, Finset.mem_insert_self s(u, v) E'⟩
      have hreach_v : ∀ x : ((insert u S' : Finset (Fin n)) : Set (Fin n)),
          G2.Reachable x ⟨v, Finset.mem_insert_of_mem hv⟩ := fun x =>
        (Finset.mem_insert.mp x.property).elim
          (fun hxu => (Subtype.ext hxu : x = ⟨u, Finset.mem_insert_self u S'⟩) ▸
            SimpleGraph.Adj.reachable huv_adj)
          (fun hxS' => (htree.1 ⟨x.val, hxS'⟩ ⟨v, hv⟩).map hom)
      exact ⟨fun a b => (hreach_v a).trans (hreach_v b).symm⟩
    have hcard : G2.edgeFinset.card + 1 = Fintype.card ((insert u S' : Finset (Fin n)) : Set (Fin n)) := by
      rw [sym2_card_edgeFinset_induce (insert u S') (insert s(u, v) E') hloop2 hsupp2]
      simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_insert_of_notMem hnot_in,
        Finset.card_insert_of_notMem hu]
      have h1 := isTreeOn_card_edges ⟨hloop, hsupp, htree⟩
      linarith
    have hcard_nat : Nat.card G2.edgeSet + 1 = Nat.card ((insert u S' : Finset (Fin n)) : Set (Fin n)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hedge_eq : G2.edgeFinset.card = Fintype.card G2.edgeSet := by
        simp [SimpleGraph.edgeFinset]
      rwa [← hedge_eq]
    exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_nat⟩
  exact ⟨⟨hloop2, hsupp2, hG2_tree⟩, herase, hdeg_u, hnbr_u, hdeg_v, hdeg_other⟩

end EdgeTreeCarrier

section PruferBijection

/-- Valid Prüfer sequences of length `m` taking values in `S : Finset (Fin n)`. -/
def PruferSeq {n : ℕ} (S : Finset (Fin n)) (m : ℕ) : Type :=
  { l : List (Fin n) // l.length = m ∧ ∀ x ∈ l, x ∈ S }

/-- Valid `S`-trees encoded by loopless edge finsets. -/
def EdgeTreeOn {n : ℕ} (S : Finset (Fin n)) : Type :=
  { E : Finset (Sym2 (Fin n)) // IsTreeOn S E }

private lemma avail_nonempty {n m : ℕ} {S : Finset (Fin n)} (hcard : S.card = m + 3)
    {l : List (Fin n)} (hlen : l.length = m + 1) :
    (S.filter fun x => x ∉ l).Nonempty := by
  by_contra hemp
  have hsub : S ⊆ l.toFinset := by
    intro x hx
    by_contra hnot
    exact hemp ⟨x, Finset.mem_filter.mpr ⟨hx, fun hm => hnot (List.mem_toFinset.mpr hm)⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le l
  linarith

/-- Constructive Prüfer encoder on any `S`-tree with `S.card = m + 2`. -/
def pruferEncode {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)) (_ : S.card = m + 2) (E : Finset (Sym2 (Fin n))) (_ : IsTreeOn S E),
      PruferSeq S m
  | 0, _, _, _, _ => ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | m + 1, S, hcard, E, hT =>
    let hS2 : 2 ≤ S.card := by linarith
    let hne := isTreeOn_leafSet_nonempty hT hS2
    let u := (leafSet S E).min' hne
    let hu_mem := Finset.min'_mem (leafSet S E) hne
    let huS := (Finset.mem_filter.mp hu_mem).1
    let hu_deg := (Finset.mem_filter.mp hu_mem).2
    let hnbr_ne : (nbrs E u).Nonempty := Finset.card_pos.mp (by unfold degOn at hu_deg; linarith)
    let v := (nbrs E u).min' hnbr_ne
    let hvS : v ∈ S := hT.2.1 s(u, v) (mem_nbrs.mp (Finset.min'_mem (nbrs E u) hnbr_ne)).2 v (Sym2.mem_mk_right u v)
    let hcard' : (S.erase u).card = m + 2 := by rw [Finset.card_erase_of_mem huS, hcard]; rfl
    let hT' := isTreeOn_erase_leaf hT hS2 huS hu_deg
    let tail := pruferEncode m (S.erase u) hcard' (eraseVertexEdges E u) hT'
    ⟨v :: tail.val, by simp [tail.property.1], fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ hvS) (fun h => Finset.mem_of_mem_erase (tail.property.2 x h))⟩

/-- Constructive Prüfer decoder from any sequence `seq : PruferSeq S m` (`S.card = m + 2`). -/
def pruferDecode {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)) (_ : S.card = m + 2), PruferSeq S m → Finset (Sym2 (Fin n))
  | 0, S, hcard, _ =>
    let hne1 : S.Nonempty := Finset.card_pos.mp (by linarith)
    let a := S.min' hne1
    let hne2 : (S.erase a).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.min'_mem S hne1), hcard]; norm_num)
    {s(a, (S.erase a).min' hne2)}
  | m + 1, S, hcard, ⟨v :: rest, hlen, hmem⟩ =>
    let av := S.filter fun x => x ∉ v :: rest
    let hav_ne := avail_nonempty hcard hlen
    let u := av.min' hav_ne
    let hu_mem := Finset.min'_mem av hav_ne
    let huS := (Finset.mem_filter.mp hu_mem).1
    let hu_not := (Finset.mem_filter.mp hu_mem).2
    let hcard' : (S.erase u).card = m + 2 := by rw [Finset.card_erase_of_mem huS, hcard]; rfl
    let restSeq : PruferSeq (S.erase u) m :=
      ⟨rest, Nat.succ.inj hlen, fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxu => hu_not (by
            change u ∈ v :: rest
            rw [← hxu]
            exact List.mem_cons_of_mem v hx),
          hmem x (List.mem_cons_of_mem v hx)⟩⟩
    insert s(u, v) (pruferDecode m (S.erase u) hcard' restSeq)
  | _ + 1, _, _, ⟨[], hlen, _⟩ => False.elim (Nat.succ_ne_zero _ hlen.symm)

/-- **HEADLINE — Prüfer Decode Soundness & Exact Degree-Multiplicity Invariant:** -/
theorem pruferDecode_isTreeOn_and_deg {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)) (hcard : S.card = m + 2) (seq : PruferSeq S m),
      IsTreeOn S (pruferDecode m S hcard seq) ∧
      ∀ w ∈ S, degOn (pruferDecode m S hcard seq) w = 1 + seq.val.count w
  | 0, S, hcard, ⟨l, hlen, _⟩ => by
    cases l with
    | nil =>
      dsimp only [pruferDecode]
      set hne1 : S.Nonempty := Finset.card_pos.mp (by linarith)
      set a := S.min' hne1
      have haS : a ∈ S := Finset.min'_mem S hne1
      set hne2 : (S.erase a).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS, hcard]; norm_num)
      set b := (S.erase a).min' hne2
      have hb_er : b ∈ S.erase a := Finset.min'_mem (S.erase a) hne2
      have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
      have hbS : b ∈ S := Finset.mem_of_mem_erase hb_er
      have hS_eq : insert a ({b} : Finset (Fin n)) = S := by
        have hsub : insert a ({b} : Finset (Fin n)) ⊆ S := fun x hx =>
          (Finset.mem_insert.mp hx).elim (fun h => h ▸ haS) (fun h => (Finset.mem_singleton.mp h) ▸ hbS)
        have hce : (insert a ({b} : Finset (Fin n))).card = S.card := by
          rw [Finset.card_insert_of_notMem (by simp [hba.symm]), Finset.card_singleton, hcard]
        exact Finset.eq_of_subset_of_card_le hsub hce.ge
      have hT_single : IsTreeOn ({b} : Finset (Fin n)) ∅ := by
        refine ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
        have : Subsingleton (({b} : Finset (Fin n)) : Set (Fin n)) :=
          ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.property).trans
            (Finset.mem_singleton.mp y.property).symm)⟩
        have : Nonempty (({b} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨b, Finset.mem_singleton_self b⟩⟩
        exact SimpleGraph.IsTree.of_subsingleton
      have hattach := isTreeOn_attach_leaf hT_single (u := a) (v := b)
        (by simp [hba.symm]) (Finset.mem_singleton_self b)
      have hdeg_empty : degOn (∅ : Finset (Sym2 (Fin n))) b = 0 := by
        unfold degOn; simp [nbrs, edgeGraph]
      rw [hS_eq] at hattach
      refine ⟨hattach.1, fun w hw => ?_⟩
      simp only [List.count_nil, add_zero]
      rw [← hS_eq] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hattach.2.2.1
      · rw [Finset.mem_singleton.mp hw']
        change degOn (insert s(a, b) ∅) b = 1
        rw [hattach.2.2.2.2.1, hdeg_empty]
    | cons _ _ => simp at hlen
  | m + 1, S, hcard, ⟨l, hlen, hmem⟩ => by
    cases l with
    | nil => simp at hlen
    | cons v rest =>
      dsimp only [pruferDecode]
      set av := S.filter fun x => x ∉ v :: rest
      set hav_ne := avail_nonempty hcard hlen
      set u := av.min' hav_ne
      have hu_mem : u ∈ av := Finset.min'_mem av hav_ne
      have huS : u ∈ S := (Finset.mem_filter.mp hu_mem).1
      have hu_not : u ∉ v :: rest := (Finset.mem_filter.mp hu_mem).2
      have hvS' : v ∈ S.erase u :=
        Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ List.mem_cons_self), hmem v List.mem_cons_self⟩
      have hcard' : (S.erase u).card = m + 2 := by rw [Finset.card_erase_of_mem huS, hcard]; rfl
      let restSeq : PruferSeq (S.erase u) m :=
        ⟨rest, Nat.succ.inj hlen, fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxu => hu_not (List.mem_cons_of_mem v (hxu ▸ hx)),
            hmem x (List.mem_cons_of_mem v hx)⟩⟩
      obtain ⟨hT', hdeg'⟩ := pruferDecode_isTreeOn_and_deg m (S.erase u) hcard' restSeq
      have hattach := isTreeOn_attach_leaf hT' (Finset.notMem_erase u S) hvS'
      rw [Finset.insert_erase huS] at hattach
      refine ⟨hattach.1, fun w hw => ?_⟩
      by_cases hwu : w = u
      · subst hwu; rw [hattach.2.2.1, List.count_eq_zero.mpr hu_not, add_zero]
      · have hwS' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
        by_cases hwv : w = v
        · subst hwv; rw [hattach.2.2.2.2.1, hdeg' w hwS', List.count_cons_self]; ring
        · rw [hattach.2.2.2.2.2 w hwS' hwv, hdeg' w hwS', List.count_cons_of_ne (Ne.symm hwv)]

/-- **Left Inverse:** `pruferEncode (pruferDecode seq) = seq`! -/
theorem pruferEncode_pruferDecode {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)) (hcard : S.card = m + 2) (seq : PruferSeq S m),
      (pruferEncode m S hcard (pruferDecode m S hcard seq)
        (pruferDecode_isTreeOn_and_deg m S hcard seq).1).val = seq.val
  | 0, _, _, ⟨l, hlen, _⟩ => by cases l with | nil => rfl | cons _ _ => simp at hlen
  | m + 1, S, hcard, ⟨l, hlen, hmem⟩ => by
    cases l with
    | nil => simp at hlen
    | cons v rest =>
      set E := pruferDecode (m + 1) S hcard ⟨v :: rest, hlen, hmem⟩
      set hT := (pruferDecode_isTreeOn_and_deg (m + 1) S hcard ⟨v :: rest, hlen, hmem⟩).1
      set hdeg := (pruferDecode_isTreeOn_and_deg (m + 1) S hcard ⟨v :: rest, hlen, hmem⟩).2
      set av := S.filter fun x => x ∉ v :: rest
      have hleaf_eq : leafSet S E = av := by
        ext w; simp only [leafSet, av, Finset.mem_filter]
        exact ⟨fun ⟨hwS, hdw⟩ => ⟨hwS, List.count_eq_zero.mp (by have := hdeg w hwS; linarith)⟩,
          fun ⟨hwS, hnot⟩ => ⟨hwS, by rw [hdeg w hwS, List.count_eq_zero.mpr hnot, add_zero]⟩⟩
      have hS2 : 2 ≤ S.card := by linarith
      have hne_leaf := isTreeOn_leafSet_nonempty hT hS2
      set hne_av := avail_nonempty hcard hlen
      set u := av.min' hne_av
      have hu_eq : (leafSet S E).min' hne_leaf = u := by simp only [u]; congr 1
      have huS : u ∈ S := (Finset.mem_filter.mp (Finset.min'_mem av hne_av)).1
      have hu_not : u ∉ v :: rest := (Finset.mem_filter.mp (Finset.min'_mem av hne_av)).2
      have hvS' : v ∈ S.erase u :=
        Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ List.mem_cons_self), hmem v List.mem_cons_self⟩
      have hcard' : (S.erase u).card = m + 2 := by rw [Finset.card_erase_of_mem huS, hcard]; rfl
      let restSeq : PruferSeq (S.erase u) m :=
        ⟨rest, Nat.succ.inj hlen, fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxu => hu_not (List.mem_cons_of_mem v (hxu ▸ hx)),
            hmem x (List.mem_cons_of_mem v hx)⟩⟩
      set E' := pruferDecode m (S.erase u) hcard' restSeq
      have hE_eq : E = insert s(u, v) E' := rfl
      have hT' := (pruferDecode_isTreeOn_and_deg m (S.erase u) hcard' restSeq).1
      have hattach := isTreeOn_attach_leaf hT' (Finset.notMem_erase u S) hvS'
      have hnbr_u : nbrs E u = {v} := hE_eq ▸ hattach.2.2.2.1
      have herase_E : eraseVertexEdges E u = E' := hE_eq ▸ hattach.2.1
      have hih := pruferEncode_pruferDecode m (S.erase u) hcard' restSeq
      unfold pruferEncode; dsimp only
      have hmin_v : (nbrs E ((leafSet S E).min' hne_leaf)).min'
          (Finset.card_pos.mp (by
            have := (Finset.mem_filter.mp (Finset.min'_mem (leafSet S E) hne_leaf)).2
            unfold degOn at this; linarith)) = v := by
        simp only [hu_eq, hnbr_u, Finset.min'_singleton]
      rw [hmin_v]; congr 1
      have hcongr : ∀ (u₁ u₂ : Fin n) (h12 : u₁ = u₂)
          (hc1 : (S.erase u₁).card = m + 2) (hc2 : (S.erase u₂).card = m + 2)
          (E₁ E₂ : Finset (Sym2 (Fin n))) (hE12 : E₁ = E₂)
          (hT1 : IsTreeOn (S.erase u₁) E₁) (hT2 : IsTreeOn (S.erase u₂) E₂),
          (pruferEncode m (S.erase u₁) hc1 E₁ hT1).val =
            (pruferEncode m (S.erase u₂) hc2 E₂ hT2).val := by
        intro u₁ u₂ h12 _ _ E₁ E₂ hE12 _ _; subst h12; subst hE12; rfl
      exact (hcongr _ u hu_eq _ hcard' _ E' (by rw [hu_eq, herase_E]) _ hT').trans hih

/-- **Right Inverse:** `pruferDecode (pruferEncode E) = E`! -/
theorem pruferDecode_pruferEncode {n : ℕ} :
    ∀ (m : ℕ) (S : Finset (Fin n)) (hcard : S.card = m + 2)
      (E : Finset (Sym2 (Fin n))) (hT : IsTreeOn S E),
      pruferDecode m S hcard (pruferEncode m S hcard E hT) = E
  | 0, S, hcard, E, hT => by
    dsimp only [pruferEncode, pruferDecode]
    set hne1 : S.Nonempty := Finset.card_pos.mp (by linarith)
    set a := S.min' hne1
    have haS : a ∈ S := Finset.min'_mem S hne1
    set hne2 : (S.erase a).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS, hcard]; norm_num)
    set b := (S.erase a).min' hne2
    have hb_er := Finset.min'_mem (S.erase a) hne2
    have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
    have hbS : b ∈ S := Finset.mem_of_mem_erase hb_er
    have hE_card : E.card = 1 := by have := isTreeOn_card_edges hT; linarith
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hE_card
    have heE : e ∈ E := by rw [he]; exact Finset.mem_singleton_self e
    have hS_eq : S = {a, b} := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ S := fun x hx =>
        (Finset.mem_insert.mp hx).elim (fun h => h ▸ haS) (fun h => (Finset.mem_singleton.mp h) ▸ hbS)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hba.symm, hcard])).symm
    have he_eq : e = s(a, b) := by
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := fun h => hT.1 s(x, y) heE (Sym2.mk_isDiag_iff.mpr h)
        have hxS : x ∈ ({a, b} : Finset (Fin n)) := hS_eq ▸ hT.2.1 s(x, y) heE x (Sym2.mem_mk_left x y)
        have hyS : y ∈ ({a, b} : Finset (Fin n)) := hS_eq ▸ hT.2.1 s(x, y) heE y (Sym2.mem_mk_right x y)
        rcases Finset.mem_insert.mp hxS with rfl | hx'
        · rcases Finset.mem_insert.mp hyS with rfl | hy'
          · exact False.elim (hxy rfl)
          · rw [Finset.mem_singleton.mp hy']
        · have hx_b : x = b := Finset.mem_singleton.mp hx'
          subst hx_b
          rcases Finset.mem_insert.mp hyS with rfl | hy'
          · exact Sym2.eq_swap
          · exact False.elim (hxy (Finset.mem_singleton.mp hy').symm)
    rw [he, he_eq]
  | m + 1, S, hcard, E, hT => by
    have hS2 : 2 ≤ S.card := by linarith
    have hne := isTreeOn_leafSet_nonempty hT hS2
    set u := (leafSet S E).min' hne
    have hu_mem := Finset.min'_mem (leafSet S E) hne
    have huS : u ∈ S := (Finset.mem_filter.mp hu_mem).1
    have hu_deg : degOn E u = 1 := (Finset.mem_filter.mp hu_mem).2
    have hnbr_ne : (nbrs E u).Nonempty := Finset.card_pos.mp (by unfold degOn at hu_deg; linarith)
    set v := (nbrs E u).min' hnbr_ne
    obtain ⟨v₀, _, hv₀u, hnbr_eq, hv₀E⟩ := exists_unique_nbr_of_degOn_one hT hu_deg
    have hv_eq : v = v₀ := by dsimp only [v]; simp only [hnbr_eq, Finset.min'_singleton]
    have hvu : v ≠ u := hv_eq ▸ hv₀u
    have hvE : s(u, v) ∈ E := hv_eq ▸ hv₀E
    have hnbr_v : nbrs E u = {v} := hv_eq ▸ hnbr_eq
    have hcard' : (S.erase u).card = m + 2 := by rw [Finset.card_erase_of_mem huS, hcard]; rfl
    set E' := eraseVertexEdges E u
    have hT' : IsTreeOn (S.erase u) E' := isTreeOn_erase_leaf hT hS2 huS hu_deg
    set tail := pruferEncode m (S.erase u) hcard' E' hT'
    have hih : pruferDecode m (S.erase u) hcard' tail = E' :=
      pruferDecode_pruferEncode m (S.erase u) hcard' E' hT'
    have hdeg_tail : ∀ w ∈ S.erase u, degOn E' w = 1 + tail.val.count w := fun w hw => by
      rw [← hih]; exact (pruferDecode_isTreeOn_and_deg m (S.erase u) hcard' tail).2 w hw
    have hu_not_seq : u ∉ v :: tail.val := fun hm =>
      (List.mem_cons.mp hm).elim (fun h => hvu h.symm)
        (fun h => (Finset.notMem_erase u S) (tail.property.2 u h))
    set av := S.filter fun x => x ∉ v :: tail.val
    have hu_in_av : u ∈ av := Finset.mem_filter.mpr ⟨huS, hu_not_seq⟩
    have hE_recon : insert s(u, v) E' = E := by
      rw [show E' = E.erase s(u, v) from eraseVertexEdges_leaf_eq_erase hT.1 hnbr_v,
        Finset.insert_erase hvE]
    have hu_min_av : ∀ w ∈ av, u ≤ w := by
      intro w hw
      obtain ⟨hwS, hwnot⟩ := Finset.mem_filter.mp hw
      by_cases hwu : w = u
      · rw [hwu]
      · have hwv : w ≠ v := fun h => hwnot (h ▸ List.mem_cons_self)
        have hwS' : w ∈ S.erase u := Finset.mem_erase.mpr ⟨hwu, hwS⟩
        have hdegE' : degOn E' w = 1 := by
          rw [hdeg_tail w hwS', List.count_eq_zero.mpr (fun h => hwnot (List.mem_cons_of_mem v h)), add_zero]
        have hattach := isTreeOn_attach_leaf hT' (Finset.notMem_erase u S)
          (Finset.mem_erase.mpr ⟨hvu, hT.2.1 s(u, v) hvE v (Sym2.mem_mk_right u v)⟩)
        have hdegE : degOn E w = 1 := by rw [← hE_recon, hattach.2.2.2.2.2 w hwS' hwv, hdegE']
        exact Finset.min'_le (leafSet S E) w (Finset.mem_filter.mpr ⟨hwS, hdegE⟩)
    have hmin_eq : av.min' (avail_nonempty hcard (by simp [tail.property.1])) = u :=
      le_antisymm (Finset.min'_le av u hu_in_av) (hu_min_av _ (Finset.min'_mem av _))
    have hstep : pruferDecode (m + 1) S hcard (pruferEncode (m + 1) S hcard E hT) =
        insert s(av.min' (avail_nonempty hcard (by simp [tail.property.1])), v)
          (pruferDecode m (S.erase (av.min' (avail_nonempty hcard (by simp [tail.property.1]))))
            (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (Finset.min'_mem av _)).1, hcard]; rfl)
            ⟨tail.val, tail.property.1, fun x hx =>
              Finset.mem_erase.mpr ⟨fun hxu =>
                (Finset.mem_filter.mp (Finset.min'_mem av _)).2 (List.mem_cons_of_mem v (hxu ▸ hx)),
                Finset.mem_of_mem_erase (tail.property.2 x hx)⟩⟩) := rfl
    rw [hstep]
    have hcongr : ∀ (u₁ u₂ : Fin n) (h12 : u₁ = u₂)
        (hc1 : (S.erase u₁).card = m + 2) (hc2 : (S.erase u₂).card = m + 2)
        (s1 : PruferSeq (S.erase u₁) m) (s2 : PruferSeq (S.erase u₂) m) (hs12 : s1.val = s2.val),
        insert s(u₁, v) (pruferDecode m (S.erase u₁) hc1 s1) =
          insert s(u₂, v) (pruferDecode m (S.erase u₂) hc2 s2) := by
      intro u₁ u₂ h12 _ _ s1 s2 hs12; subst h12; have : s1 = s2 := Subtype.ext hs12; subst this; rfl
    exact (hcongr _ u hmin_eq _ hcard' _ tail rfl).trans (by rw [hih, hE_recon])

end PruferBijection

section CayleyTheorem

/-- Bridge between `{G : SimpleGraph (Fin n) // G.IsTree}` and `EdgeTreeOn Finset.univ`. -/
noncomputable def simpleGraphTreeEquivEdgeTree (n : ℕ) :
    {G : SimpleGraph (Fin n) // G.IsTree} ≃ EdgeTreeOn (Finset.univ : Finset (Fin n)) where
  toFun := fun ⟨G, hG⟩ =>
    let E := (Set.toFinite G.edgeSet).toFinset
    have hE_eq : edgeGraph E = G := by
      ext u v
      change (u ≠ v ∧ s(u, v) ∈ E) ↔ G.Adj u v
      simp only [E, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩
    have hloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
      G.not_isDiag_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp he)
    have hsupp : ∀ e ∈ E, ∀ x ∈ e, x ∈ (Finset.univ : Finset (Fin n)) := fun _ _ _ _ => Finset.mem_univ _
    have hiso : ((edgeGraph E).induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g G := {
      toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => by rw [hE_eq]; rfl
    }
    ⟨E, ⟨hloop, hsupp, hiso.isTree_iff.mpr hG⟩⟩
  invFun := fun ⟨E, hT⟩ =>
    let hiso : ((edgeGraph E).induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g edgeGraph E := {
      toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl
    }
    ⟨edgeGraph E, hiso.isTree_iff.mp hT.2.2⟩
  left_inv := fun ⟨G, _⟩ => by
    apply Subtype.ext; ext u v
    change (u ≠ v ∧ s(u, v) ∈ (Set.toFinite G.edgeSet).toFinset) ↔ G.Adj u v
    simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩
  right_inv := fun ⟨E, hT⟩ => by
    apply Subtype.ext; ext e
    rw [Set.Finite.mem_toFinset]
    induction e using Sym2.ind with
    | _ u v =>
      change (u ≠ v ∧ s(u, v) ∈ E) ↔ s(u, v) ∈ E
      exact ⟨fun h => h.2, fun h => ⟨fun huv => hT.1 s(u, v) h (Sym2.mk_isDiag_iff.mpr huv), h⟩⟩

/-- Constructive equivalence `PruferSeq Finset.univ m ≃ (Fin m → Fin n)`. -/
def pruferSeqUnivEquivFun (n m : ℕ) :
    PruferSeq (Finset.univ : Finset (Fin n)) m ≃ (Fin m → Fin n) where
  toFun := fun ⟨l, hlen, _⟩ i => l[i.val]'(by rw [hlen]; exact i.isLt)
  invFun := fun f => ⟨List.ofFn f, List.length_ofFn, fun _ _ => Finset.mem_univ _⟩
  left_inv := fun ⟨l, hlen, _⟩ => Subtype.ext (List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp)
  right_inv := fun f => funext fun i => by simp

/-- **HEADLINE 1 — Constructive Prüfer Bijection (`∀ n ≥ 2`):**
`{G : SimpleGraph (Fin n) // G.IsTree} ≃ (Fin (n - 2) → Fin n)`! -/
noncomputable def cayley_prufer_equiv {n : ℕ} (hn : 2 ≤ n) :
    {G : SimpleGraph (Fin n) // G.IsTree} ≃ (Fin (n - 2) → Fin n) :=
  have hcard : (Finset.univ : Finset (Fin n)).card = (n - 2) + 2 := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hn]
  let eMid : EdgeTreeOn (Finset.univ : Finset (Fin n)) ≃ PruferSeq (Finset.univ : Finset (Fin n)) (n - 2) := {
    toFun := fun ⟨E, hT⟩ => pruferEncode (n - 2) Finset.univ hcard E hT
    invFun := fun seq => ⟨pruferDecode (n - 2) Finset.univ hcard seq,
      (pruferDecode_isTreeOn_and_deg (n - 2) Finset.univ hcard seq).1⟩
    left_inv := fun ⟨E, hT⟩ => Subtype.ext (pruferDecode_pruferEncode (n - 2) Finset.univ hcard E hT)
    right_inv := fun seq => Subtype.ext (pruferEncode_pruferDecode (n - 2) Finset.univ hcard seq)
  }
  (simpleGraphTreeEquivEdgeTree n).trans (eMid.trans (pruferSeqUnivEquivFun n (n - 2)))

/-- **HEADLINE 2 — Cayley's Tree Formula (`1889`, `Fintype.card` & `Nat.card`):**
For EVERY `n ≥ 2`, the number of labeled trees on `Fin n` is identically **`n ^ (n - 2)`**! -/
theorem cayley_tree_formula {n : ℕ} (hn : 2 ≤ n)
    [Fintype {G : SimpleGraph (Fin n) // G.IsTree}] :
    Fintype.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  rw [Fintype.card_congr (cayley_prufer_equiv hn)]
  simp [Fintype.card_fin]

theorem cayley_tree_natCard {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  rw [Nat.card_congr (cayley_prufer_equiv hn), Nat.card_eq_fintype_card]
  simp [Fintype.card_fin]

/-- **HEADLINE 3 — Prüfer Degree-Sequence Multiplicity Theorem (`1918`):**
For EVERY `n ≥ 2`, EVERY labeled tree `T : SimpleGraph (Fin n)` (`hT : T.IsTree`, `[DecidableRel T.Adj]`),
and EVERY vertex `v : Fin n`, `T.degree v = 1 + (List.ofFn (cayley_prufer_equiv hn ⟨T, hT⟩)).count v`! -/
theorem cayley_degree_multiplicity {n : ℕ} (hn : 2 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (v : Fin n) :
    T.degree v = 1 + (List.ofFn (cayley_prufer_equiv hn ⟨T, hT⟩)).count v := by
  have hcard : (Finset.univ : Finset (Fin n)).card = (n - 2) + 2 := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hn]
  set E_tree := simpleGraphTreeEquivEdgeTree n ⟨T, hT⟩
  set seq := pruferEncode (n - 2) Finset.univ hcard E_tree.val E_tree.property
  have hlist_eq : List.ofFn (cayley_prufer_equiv hn ⟨T, hT⟩) = seq.val :=
    congrArg Subtype.val ((pruferSeqUnivEquivFun n (n - 2)).left_inv seq)
  rw [hlist_eq]
  have hdec := pruferDecode_pruferEncode (n - 2) Finset.univ hcard E_tree.val E_tree.property
  have hdeg_E := (pruferDecode_isTreeOn_and_deg (n - 2) Finset.univ hcard seq).2 v (Finset.mem_univ v)
  rw [hdec] at hdeg_E
  have hdeg_T : T.degree v = degOn E_tree.val v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold degOn; congr 1; ext w
    rw [SimpleGraph.mem_neighborFinset, mem_nbrs]
    change T.Adj v w ↔ v ≠ w ∧ s(v, w) ∈ (Set.toFinite T.edgeSet).toFinset
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => ⟨T.ne_of_adj h, h⟩, fun h => h.2⟩
  rw [hdeg_T, hdeg_E]

end CayleyTheorem

end ExactFlickerTheorem.Research.PegBoardSprint35
