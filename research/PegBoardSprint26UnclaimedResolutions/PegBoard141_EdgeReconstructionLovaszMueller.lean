import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #141 — Edge Reconstruction: Lovász (1972) & Müller (1977) (`ReconstructionConjecture.lean`)

Full pure-discrete formalization of BOTH Lovász's Theorem (1972) and Müller's Theorem (1977)
on the Edge Reconstruction Conjecture, closing TWO unclaimed `research solved` targets from
`FormalConjectures/Wikipedia/ReconstructionConjecture.lean`:
- `edge_reconstruction_conjecture.variants.lovasz` (`(card V).choose 2 < 2 * |E(G)|`), and
- `edge_reconstruction_conjecture.variants.mueller` (`(card V)! < 2 ^ (|E(G)| - 1)`).

Both theorems follow cleanly from a single unified Kelly edge-deck counting lemma and an
exact alternating inclusion–exclusion identity over subgraphs `X ⊆ Y ⊆ E(G)`.

Companion open conjectures (`reconstruction_conjecture` and `edge_reconstruction_conjecture`)
and solved vertex-reconstruction variants (`tree`, `disconnected`) are not claimed here.
-/

open SimpleGraph Finset

namespace PegBoard141_EdgeReconstructionLovaszMueller

variable {V W : Type*}

/-- Two graphs are hypomorphic if there is a bijection `σ` between their vertex sets such
that the vertex-deleted subgraphs `G - v` and `H - σ v` are isomorphic for every vertex `v`. -/
def Hypomorphic (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : V ≃ W, ∀ v : V, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)

/-- Two graphs are edge-hypomorphic if there is a bijection `σ` between their edge sets
such that the edge-deleted subgraphs `G - e` and `H - σ e` are isomorphic for every edge `e`. -/
def EdgeHypomorphic (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ σ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
    Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {((σ e : H.edgeSet) : Sym2 W)})

/-- Isomorphic graphs are hypomorphic. -/
lemma Hypomorphic.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    Hypomorphic G H := by
  refine ⟨f.toEquiv, fun v => ⟨⟨Equiv.subtypeEquiv f.toEquiv fun x => ?_, ?_⟩⟩⟩
  · simp
  · intro a b
    exact f.map_rel_iff

/-- Hypomorphic graphs have the same number of vertices. -/
lemma Hypomorphic.card_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : Hypomorphic G H) : Fintype.card V = Fintype.card W := by
  obtain ⟨σ, -⟩ := h
  exact Fintype.card_congr σ

/-- Isomorphic graphs are edge-hypomorphic. -/
lemma EdgeHypomorphic.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    EdgeHypomorphic G H := by
  let σ : G.edgeSet ≃ H.edgeSet :=
    { toFun := fun e => ⟨Sym2.map f e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact f.map_rel_iff.mpr he⟩
      invFun := fun e => ⟨Sym2.map f.symm e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact f.symm.map_rel_iff.mpr he⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨e, _⟩ => Subtype.ext (by simp [Sym2.map_map]) }
  refine ⟨σ, fun e => ⟨⟨f.toEquiv, fun {a b} => ?_⟩⟩⟩
  simp only [deleteEdges_adj, Set.mem_singleton_iff, σ, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨hab, hne⟩
    refine ⟨f.map_rel_iff.mp hab, fun heq => hne ?_⟩
    rw [← heq]
    rfl
  · rintro ⟨hab, hne⟩
    refine ⟨f.map_rel_iff.mpr hab, fun heq => hne ?_⟩
    have h1 := congrArg (Sym2.map f.symm) heq
    simpa [Sym2.map_map] using h1

/-! ### Part 1: Permuted edge-inclusion counts and Kelly's Edge-Deck Lemma -/

section DecidableSection

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of vertex permutations `π : Equiv.Perm V` sending every edge in `Y` into `K.edgeFinset`. -/
private def embCount (Y : Finset (Sym2 V)) (K : SimpleGraph V) [DecidableRel K.Adj] : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm V)).filter fun π : Equiv.Perm V =>
    ∀ e ∈ Y, Sym2.map (π : V → V) e ∈ K.edgeFinset).card

/-- Number of vertex permutations `π : Equiv.Perm V` whose pull-back of `K.edgeFinset` inside
`E_G` equals `X` exactly. -/
private def exactCount (E_G X : Finset (Sym2 V)) (K : SimpleGraph V) [DecidableRel K.Adj] : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm V)).filter fun π : Equiv.Perm V =>
    E_G.filter (fun e => Sym2.map (π : V → V) e ∈ K.edgeFinset) = X).card

omit [DecidableEq V] in
/-- `Sym2.map φ` preserves membership in `edgeFinset` for any graph isomorphism `φ : K₁ ≃g K₂`. -/
private lemma mem_edgeFinset_map_iso {K₁ K₂ : SimpleGraph V} [DecidableRel K₁.Adj]
    [DecidableRel K₂.Adj] (φ : K₁ ≃g K₂) (e : Sym2 V) :
    Sym2.map φ e ∈ K₂.edgeFinset ↔ e ∈ K₁.edgeFinset := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk]
    exact φ.map_rel_iff

/-- Isomorphic graphs have equal `embCount Y`. -/
private lemma embCount_congr (Y : Finset (Sym2 V)) {K₁ K₂ : SimpleGraph V}
    [DecidableRel K₁.Adj] [DecidableRel K₂.Adj] (φ : K₁ ≃g K₂) :
    embCount Y K₁ = embCount Y K₂ := by
  unfold embCount
  refine Finset.card_bij (fun (π : Equiv.Perm V) _ => π.trans φ.toEquiv) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, fun e he => ?_⟩
    have h1 := hπ.2 e he
    have h2 : Sym2.map ((π.trans φ.toEquiv : Equiv.Perm V) : V → V) e =
        Sym2.map φ (Sym2.map (π : V → V) e) := by
      simp [Sym2.map_map, Equiv.coe_trans]
    rw [h2, mem_edgeFinset_map_iso φ]
    exact h1
  · intro π₁ _ π₂ _ h
    ext v
    have hv : (π₁.trans φ.toEquiv) v = (π₂.trans φ.toEquiv) v := congrArg (fun p : Equiv.Perm V => p v) h
    exact φ.injective hv
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    refine ⟨τ.trans φ.symm.toEquiv, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e he => ?_⟩
      have h1 := hτ.2 e he
      have h2 : Sym2.map ((τ.trans φ.symm.toEquiv : Equiv.Perm V) : V → V) e =
          Sym2.map φ.symm (Sym2.map (τ : V → V) e) := by
        simp [Sym2.map_map, Equiv.coe_trans]
      rw [h2, mem_edgeFinset_map_iso φ.symm]
      exact h1
    · ext v
      simp

/-- Edge-deleted graph `K.deleteEdges {e}` has `edgeFinset = K.edgeFinset.erase e`. -/
private lemma edgeFinset_deleteEdges_singleton (K : SimpleGraph V) [DecidableRel K.Adj]
    (e : Sym2 V) :
    (K.deleteEdges {e}).edgeFinset = K.edgeFinset.erase e := by
  ext f
  simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
    Finset.mem_erase, and_comm]

/-- Double-counting identity for edge-deleted decks:
`∑ e ∈ K.edgeFinset, embCount Y (K.deleteEdges {e}) = (K.edgeFinset.card - Y.card) * embCount Y K`. -/
private lemma sum_embCount_deleteEdges (Y : Finset (Sym2 V)) (K : SimpleGraph V)
    [DecidableRel K.Adj] :
    ∑ e ∈ K.edgeFinset, embCount Y (K.deleteEdges {e}) =
      (K.edgeFinset.card - Y.card) * embCount Y K := by
  unfold embCount
  have h1 :
      ∑ e ∈ K.edgeFinset,
        ((Finset.univ : Finset (Equiv.Perm V)).filter fun π : Equiv.Perm V =>
          ∀ f ∈ Y, Sym2.map (π : V → V) f ∈ (K.deleteEdges {e}).edgeFinset).card =
      ∑ e ∈ K.edgeFinset,
        ∑ π : Equiv.Perm V,
          if ∀ f ∈ Y, Sym2.map (π : V → V) f ∈ K.edgeFinset.erase e then 1 else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [edgeFinset_deleteEdges_singleton, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ π : Equiv.Perm V,
        ∑ e ∈ K.edgeFinset,
          (if ∀ f ∈ Y, Sym2.map (π : V → V) f ∈ K.edgeFinset.erase e then 1 else 0) =
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm V)).filter
          (fun π : Equiv.Perm V => ∀ f ∈ Y, Sym2.map (π : V → V) f ∈ K.edgeFinset),
        (K.edgeFinset.card - Y.card) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with hgood
    · have himg_sub : Y.image (Sym2.map (π : V → V)) ⊆ K.edgeFinset := by
        intro g hg
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
        exact hgood f hf
      have himg_card : (Y.image (Sym2.map (π : V → V))).card = Y.card :=
        Finset.card_image_of_injective Y (Sym2.map.injective π.injective)
      rw [← himg_card, ← Finset.card_sdiff_of_subset himg_sub, ← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨he, hall⟩
        refine ⟨he, fun ⟨f, hf, hfe⟩ => ?_⟩
        exact (Finset.mem_erase.mp (hall f hf)).1 hfe
      · rintro ⟨he, hnot⟩
        refine ⟨he, fun f hf => Finset.mem_erase.mpr ⟨?_, hgood f hf⟩⟩
        intro heq
        exact hnot ⟨f, hf, heq⟩
    · refine Finset.sum_eq_zero fun e _ => ?_
      have hbad : ¬ ∀ f ∈ Y, Sym2.map (π : V → V) f ∈ K.edgeFinset.erase e := fun hall =>
        hgood fun f hf => Finset.mem_of_mem_erase (hall f hf)
      simp only [hbad, ↓reduceIte]
  rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Kelly's Edge-Deck Lemma:** edge-hypomorphic graphs have the same edge count and agree
on `embCount Y` for every edge set `Y` with `Y.card < G.edgeFinset.card`. -/
private lemma kelly_edge_count {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : EdgeHypomorphic G H) :
    G.edgeFinset.card = H.edgeFinset.card ∧
      ∀ Y : Finset (Sym2 V), Y.card < G.edgeFinset.card → embCount Y G = embCount Y H := by
  obtain ⟨σ, hσ⟩ := h
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
    have h1 : Fintype.card G.edgeSet = G.edgeFinset.card := (Set.toFinset_card G.edgeSet).symm
    have h2 : Fintype.card H.edgeSet = H.edgeFinset.card := (Set.toFinset_card H.edgeSet).symm
    rw [← h1, ← h2]
    exact Fintype.card_congr σ
  refine ⟨hcard_eq, fun Y hY => ?_⟩
  have hsumG := sum_embCount_deleteEdges Y G
  have hsumH := sum_embCount_deleteEdges Y H
  have hsum_eq :
      ∑ e ∈ G.edgeFinset, embCount Y (G.deleteEdges {e}) =
        ∑ e ∈ H.edgeFinset, embCount Y (H.deleteEdges {e}) := by
    refine Finset.sum_bij
      (fun e he => (σ ⟨e, mem_edgeFinset.mp he⟩ : Sym2 V))
      (fun e he => mem_edgeFinset.mpr (σ ⟨e, mem_edgeFinset.mp he⟩).2)
      (fun e₁ he₁ e₂ he₂ heq => ?_)
      (fun f hf => ?_)
      (fun e he => ?_)
    · have hsub : σ ⟨e₁, mem_edgeFinset.mp he₁⟩ = σ ⟨e₂, mem_edgeFinset.mp he₂⟩ :=
        Subtype.ext heq
      exact congrArg Subtype.val (σ.injective hsub)
    · refine ⟨(σ.symm ⟨f, mem_edgeFinset.mp hf⟩ : Sym2 V),
        mem_edgeFinset.mpr (σ.symm ⟨f, mem_edgeFinset.mp hf⟩).2, ?_⟩
      simp
    · obtain ⟨φ⟩ := hσ ⟨e, mem_edgeFinset.mp he⟩
      exact embCount_congr Y φ
  rw [hsumG, hsumH, hcard_eq] at hsum_eq
  have hpos : 0 < H.edgeFinset.card - Y.card := Nat.sub_pos_of_lt (hcard_eq ▸ hY)
  exact Nat.eq_of_mul_eq_mul_left hpos hsum_eq

/-! ### Part 2: Exact alternating inclusion–exclusion identity -/

/-- Alternating sum over the powerset of a finset `s` equals `1` if `s = ∅` and `0` otherwise. -/
private lemma sum_neg_one_pow_powerset {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ Z ∈ s.powerset, (-1 : ℤ) ^ Z.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte]
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro Z hZ1 hZ2
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ2
      exact ha (Finset.mem_powerset.mp hZ1 (Finset.mem_insert_self a W))
    rw [Finset.sum_union hdisj]
    have himg :
        ∑ Z ∈ s.powerset.image (insert a), (-1 : ℤ) ^ Z.card =
          -(∑ Z ∈ s.powerset, (-1 : ℤ) ^ Z.card) := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun Z hZ => ?_
        have haZ : a ∉ Z := fun hm => ha (Finset.mem_powerset.mp hZ hm)
        rw [Finset.card_insert_of_notMem haZ, pow_succ]
        ring
      · intro Z₁ hZ₁ Z₂ hZ₂ heq
        have ha1 : a ∉ Z₁ := fun hm => ha (Finset.mem_powerset.mp hZ₁ hm)
        have ha2 : a ∉ Z₂ := fun hm => ha (Finset.mem_powerset.mp hZ₂ hm)
        ext x
        by_cases hxa : x = a
        · subst hxa; exact iff_of_false ha1 ha2
        · have hx := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hxa] using hx
    rw [himg, add_neg_cancel]

/-- Exact inclusion–exclusion formula for `exactCount E_G X K` over `Y ∈ [X, E_G]`. -/
private lemma exactCount_eq_alt_sum (E_G X : Finset (Sym2 V)) (hX : X ⊆ E_G)
    (K : SimpleGraph V) [DecidableRel K.Adj] :
    (exactCount E_G X K : ℤ) =
      ∑ Y ∈ E_G.powerset.filter (fun Y => X ⊆ Y),
        (-1 : ℤ) ^ (Y.card - X.card) * (embCount Y K : ℤ) := by
  unfold exactCount embCount
  have hrhs :
      ∑ Y ∈ E_G.powerset.filter (fun Y => X ⊆ Y),
        (-1 : ℤ) ^ (Y.card - X.card) *
          (((Finset.univ : Finset (Equiv.Perm V)).filter fun π : Equiv.Perm V =>
            ∀ e ∈ Y, Sym2.map (π : V → V) e ∈ K.edgeFinset).card : ℤ) =
      ∑ π : Equiv.Perm V,
        ∑ Y ∈ E_G.powerset.filter (fun Y => X ⊆ Y),
          if ∀ e ∈ Y, Sym2.map (π : V → V) e ∈ K.edgeFinset then (-1 : ℤ) ^ (Y.card - X.card) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs <;> simp
  rw [hrhs, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  let A : Finset (Sym2 V) := E_G.filter fun e => Sym2.map (π : V → V) e ∈ K.edgeFinset
  have hA_sub : A ⊆ E_G := Finset.filter_subset _ _
  have hfilter_eq :
      (E_G.powerset.filter fun Y => X ⊆ Y).filter (fun Y => ∀ e ∈ Y, Sym2.map (π : V → V) e ∈ K.edgeFinset) =
        (E_G.powerset.filter fun Y => X ⊆ Y ∧ Y ⊆ A) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset, A]
    constructor
    · rintro ⟨⟨hYE, hXY⟩, hall⟩
      exact ⟨hYE, hXY, fun e he => Finset.mem_filter.mpr ⟨hYE he, hall e he⟩⟩
    · rintro ⟨hYE, hXY, hYA⟩
      exact ⟨⟨hYE, hXY⟩, fun e he => (Finset.mem_filter.mp (hYA he)).2⟩
  rw [← Finset.sum_filter, hfilter_eq]
  by_cases hXA : X ⊆ A
  · have hbij :
        ∑ Y ∈ E_G.powerset.filter (fun Y => X ⊆ Y ∧ Y ⊆ A), (-1 : ℤ) ^ (Y.card - X.card) =
          ∑ Z ∈ (A \ X).powerset, (-1 : ℤ) ^ Z.card := by
      refine Finset.sum_bij (fun Y _ => Y \ X) ?_ ?_ ?_ ?_
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_powerset] at hY ⊢
        exact Finset.sdiff_subset_sdiff hY.2.2 (Finset.Subset.refl X)
      · intro Y₁ hY₁ Y₂ hY₂ heq
        simp only [Finset.mem_filter] at hY₁ hY₂
        rw [← Finset.sdiff_union_of_subset hY₁.2.1, ← Finset.sdiff_union_of_subset hY₂.2.1, heq]
      · intro Z hZ
        have hZsub : Z ⊆ A \ X := Finset.mem_powerset.mp hZ
        refine ⟨Z ∪ X, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset ((hZsub.trans Finset.sdiff_subset).trans hA_sub) hX,
            Finset.subset_union_right,
            Finset.union_subset (hZsub.trans Finset.sdiff_subset) hXA⟩
        · have hdisj : Disjoint Z X :=
            Finset.disjoint_of_subset_left hZsub Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
      · intro Y hY
        simp only [Finset.mem_filter] at hY
        rw [Finset.card_sdiff_of_subset hY.2.1]
    rw [hbij, sum_neg_one_pow_powerset]
    have heq_iff : (A \ X = ∅) ↔ (A = X) := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hAX => Finset.Subset.antisymm hAX hXA, fun heq => heq ▸ Finset.Subset.refl X⟩
    by_cases hAX : A = X
    · have h1 : A \ X = ∅ := heq_iff.mpr hAX
      simp only [h1, ↓reduceIte]
      change ((if A = X then 1 else 0 : ℕ) : ℤ) = 1
      simp only [hAX, ↓reduceIte, Nat.cast_one]
    · have h1 : A \ X ≠ ∅ := fun hm => hAX (heq_iff.mp hm)
      simp only [h1, ↓reduceIte]
      change ((if A = X then 1 else 0 : ℕ) : ℤ) = 0
      simp only [hAX, ↓reduceIte, Nat.cast_zero]
  · have hempty : E_G.powerset.filter (fun Y => X ⊆ Y ∧ Y ⊆ A) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro Y hY
      simp only [Finset.mem_filter] at hY
      exact hXA (hY.2.1.trans hY.2.2)
    have hne : A ≠ X := fun heq => hXA (heq ▸ Finset.Subset.refl X)
    rw [hempty, Finset.sum_empty]
    change ((if A = X then 1 else 0 : ℕ) : ℤ) = 0
    simp only [hne, ↓reduceIte, Nat.cast_zero]

/-- **Unified Lovász–Müller Parity Identity:** for edge-hypomorphic `G, H` and any `X ⊆ G.edgeFinset`,
`exactCount E_G X G - exactCount E_G X H = (-1)^(m - |X|) * (embCount E_G G - embCount E_G H)`. -/
private lemma exactCount_diff_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : EdgeHypomorphic G H) {X : Finset (Sym2 V)} (hX : X ⊆ G.edgeFinset) :
    (exactCount G.edgeFinset X G : ℤ) - (exactCount G.edgeFinset X H : ℤ) =
      (-1 : ℤ) ^ (G.edgeFinset.card - X.card) *
        ((embCount G.edgeFinset G : ℤ) - (embCount G.edgeFinset H : ℤ)) := by
  have hkelly := (kelly_edge_count h).2
  rw [exactCount_eq_alt_sum G.edgeFinset X hX G, exactCount_eq_alt_sum G.edgeFinset X hX H,
    ← Finset.sum_sub_distrib]
  have htop_mem : G.edgeFinset ∈ G.edgeFinset.powerset.filter (fun Y => X ⊆ Y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hX⟩
  rw [← Finset.add_sum_erase _ _ htop_mem]
  have hrest :
      ∑ Y ∈ (G.edgeFinset.powerset.filter (fun Y => X ⊆ Y)).erase G.edgeFinset,
        ((-1 : ℤ) ^ (Y.card - X.card) * (embCount Y G : ℤ) -
          (-1 : ℤ) ^ (Y.card - X.card) * (embCount Y H : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun Y hY => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hY
    have hsub : Y ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
    have hlt : Y.card < G.edgeFinset.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [hkelly Y hlt, sub_self]
  rw [hrest, add_zero, ← mul_sub]

/-- If `1 ≤ embCount G.edgeFinset H` and `G, H` have equal edge counts, then `G ≃g H`. -/
private lemma iso_of_embCount_pos {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : G.edgeFinset.card = H.edgeFinset.card) (hpos : 0 < embCount G.edgeFinset H) :
    Nonempty (G ≃g H) := by
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
  have hall : ∀ e ∈ G.edgeFinset, Sym2.map (π : V → V) e ∈ H.edgeFinset := (Finset.mem_filter.mp hπ).2
  have himg_sub : G.edgeFinset.image (Sym2.map (π : V → V)) ⊆ H.edgeFinset := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    exact hall e he
  have himg_card : (G.edgeFinset.image (Sym2.map (π : V → V))).card = H.edgeFinset.card := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective π.injective), hcard]
  have himg_eq : G.edgeFinset.image (Sym2.map (π : V → V)) = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  refine ⟨⟨π, fun {a b} => ?_⟩⟩
  have hmem_iff : Sym2.map (π : V → V) s(a, b) ∈ H.edgeFinset ↔ s(a, b) ∈ G.edgeFinset := by
    rw [← himg_eq, Finset.mem_image]
    constructor
    · rintro ⟨e, he, heq⟩
      exact Sym2.map.injective π.injective heq ▸ he
    · intro hmem
      exact ⟨s(a, b), hmem, rfl⟩
  simpa [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] using hmem_iff

/-- `embCount G.edgeFinset G ≥ 1`, witnessed by the identity permutation. -/
private lemma one_le_embCount_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ embCount G.edgeFinset G := by
  refine Finset.card_pos.mpr
    ⟨(1 : Equiv.Perm V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩⟩
  simpa using he

/-- Cardinality of `(⊤ : SimpleGraph V).edgeFinset` equals `(Fintype.card V).choose 2`. -/
private lemma card_edgeFinset_top :
    (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 := by
  have hbij : (⊤ : SimpleGraph V).edgeFinset.card = ((Finset.univ : Finset V).powersetCard 2).card := by
    refine Finset.card_bij
      (fun e he => Sym2.toFinset e)
      (fun e he => ?_)
      (fun e₁ he₁ e₂ he₂ heq => ?_)
      (fun s hs => ?_)
    · induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := mem_edgeFinset.mp he
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        simpa [Sym2.toFinset_mk_eq] using Finset.card_pair hne
    · induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          have h1' : ({a, b} : Finset V) = {c, d} := by
            simpa [Sym2.toFinset_mk_eq] using heq
          have ha : a ∈ ({c, d} : Finset V) := h1' ▸ Finset.mem_insert_self a {b}
          have hb : b ∈ ({c, d} : Finset V) := h1' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          have hab : a ≠ b := mem_edgeFinset.mp he₁
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
    · rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      refine ⟨s(a, b), mem_edgeFinset.mpr hab, ?_⟩
      simp [Sym2.toFinset_mk_eq]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ]

/-- Decidable core of **Lovász's Theorem (1972)**. -/
private lemma lovasz_decidable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hE_ncard : (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard)
    (h : EdgeHypomorphic G H) : Nonempty (G ≃g H) := by
  have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card' G.edgeSet]
    congr 1
  have hE : (Fintype.card V).choose 2 < 2 * G.edgeFinset.card := hnc ▸ hE_ncard
  have hcard : G.edgeFinset.card = H.edgeFinset.card := (kelly_edge_count h).1
  have hexact_zero : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = G.edgeFinset.card → exactCount G.edgeFinset ∅ K = 0 := by
    intro K _ hKcard
    rw [exactCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    have hempty : G.edgeFinset.filter (fun e => Sym2.map (π : V → V) e ∈ K.edgeFinset) = ∅ :=
      (Finset.mem_filter.mp hπ).2
    have hdisj : Disjoint (G.edgeFinset.image (Sym2.map (π : V → V))) K.edgeFinset := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf1
      have hmem : e ∈ G.edgeFinset.filter (fun e => Sym2.map (π : V → V) e ∈ K.edgeFinset) :=
        Finset.mem_filter.mpr ⟨he, hf2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty e hmem
    have hsub : G.edgeFinset.image (Sym2.map (π : V → V)) ∪ K.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro f hf
      rw [Finset.mem_union] at hf
      rcases hf with hf1 | hf2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf1
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := G.ne_of_adj (mem_edgeFinset.mp he)
          simp only [mem_edgeFinset, mem_edgeSet, top_adj, Sym2.map_mk]
          exact π.injective.ne hab
      · induction f using Sym2.ind with
        | _ a b =>
          exact mem_edgeFinset.mpr (K.ne_of_adj (mem_edgeFinset.mp hf2))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Sym2.map.injective π.injective),
      hKcard, card_edgeFinset_top] at hle
    linarith
  have hdiff := exactCount_diff_eq h (Finset.empty_subset G.edgeFinset)
  rw [hexact_zero G rfl, hexact_zero H hcard.symm, Nat.cast_zero, sub_self] at hdiff
  have hsign : (-1 : ℤ) ^ (G.edgeFinset.card - (∅ : Finset (Sym2 V)).card) ≠ 0 := by
    apply pow_ne_zero
    norm_num
  have hemb_eq : (embCount G.edgeFinset G : ℤ) - (embCount G.edgeFinset H : ℤ) = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with h1 | h2
    · exact absurd h1 hsign
    · exact h2
  have hpos : 0 < embCount G.edgeFinset H := by
    have hself := one_le_embCount_self G
    have hnat : embCount G.edgeFinset G = embCount G.edgeFinset H :=
      Int.ofNat.inj (sub_eq_zero.mp hemb_eq)
    linarith
  exact iso_of_embCount_pos hcard hpos

/-- For any nonempty finset `s`, the number of subsets of even cardinality equals `2^(s.card - 1)`
and the number of subsets of odd cardinality equals `2^(s.card - 1)`. -/
private lemma card_even_odd_powerset {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) :
    (s.powerset.filter fun X => Even (s.card - X.card)).card = 2 ^ (s.card - 1) := by
  obtain ⟨a, ha⟩ := hs
  let s' : Finset α := s.erase a
  have hscard : s'.card + 1 = s.card := Finset.card_erase_add_one ha
  have hs_sub : s'.card = s.card - 1 := by
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨a, ha⟩
    linarith [Nat.sub_add_cancel hpos]
  rw [← hs_sub, ← Finset.card_powerset s']
  refine Finset.card_bij
    (fun X _ => X.erase a)
    (fun X hX => Finset.mem_powerset.mpr
      (Finset.erase_subset_erase a (Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1)))
    ?_ ?_
  · intro X₁ hX₁ X₂ hX₂ heq
    have h1 := (Finset.mem_filter.mp hX₁).2
    have h2 := (Finset.mem_filter.mp hX₂).2
    have hsub1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hX₁).1
    have hsub2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hX₂).1
    by_cases ha1 : a ∈ X₁ <;> by_cases ha2 : a ∈ X₂
    · rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
    · exfalso
      have hc1 : (X₁.erase a).card + 1 = X₁.card := Finset.card_erase_add_one ha1
      have hc2 : (X₂.erase a).card = X₂.card := by rw [Finset.erase_eq_of_notMem ha2]
      have hcard_rel : X₁.card = X₂.card + 1 := by
        rw [← hc1, heq, hc2]
      have hle1 : X₁.card ≤ s.card := Finset.card_le_card hsub1
      have hle2 : X₂.card ≤ s.card := Finset.card_le_card hsub2
      obtain ⟨k₁, hk₁⟩ := h1
      obtain ⟨k₂, hk₂⟩ := h2
      have hs1 := Nat.sub_add_cancel hle1
      have hs2 := Nat.sub_add_cancel hle2
      have hodd : 2 * k₂ = 2 * k₁ + 1 := by linarith
      have hmod := congrArg (· % 2) hodd
      norm_num [Nat.mul_mod_right, Nat.add_mod] at hmod
    · exfalso
      have hc1 : (X₁.erase a).card = X₁.card := by rw [Finset.erase_eq_of_notMem ha1]
      have hc2 : (X₂.erase a).card + 1 = X₂.card := Finset.card_erase_add_one ha2
      have hcard_rel : X₂.card = X₁.card + 1 := by
        rw [← hc2, ← heq, hc1]
      have hle1 : X₁.card ≤ s.card := Finset.card_le_card hsub1
      have hle2 : X₂.card ≤ s.card := Finset.card_le_card hsub2
      obtain ⟨k₁, hk₁⟩ := h1
      obtain ⟨k₂, hk₂⟩ := h2
      have hs1 := Nat.sub_add_cancel hle1
      have hs2 := Nat.sub_add_cancel hle2
      have hodd : 2 * k₁ = 2 * k₂ + 1 := by linarith
      have hmod := congrArg (· % 2) hodd
      norm_num [Nat.mul_mod_right, Nat.add_mod] at hmod
    · rw [Finset.erase_eq_of_notMem ha1, Finset.erase_eq_of_notMem ha2] at heq
      exact heq
  · intro Z hZ
    have hZs' : Z ⊆ s' := Finset.mem_powerset.mp hZ
    have hZs : Z ⊆ s := hZs'.trans (Finset.erase_subset a s)
    have haZ : a ∉ Z := fun hm => (Finset.notMem_erase a s) (hZs' hm)
    by_cases hev : Even (s.card - Z.card)
    · refine ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZs, hev⟩,
        Finset.erase_eq_of_notMem haZ⟩
    · refine ⟨insert a Z, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset ha hZs), ?_⟩, Finset.erase_insert haZ⟩
      have hle : (insert a Z).card ≤ s.card := Finset.card_le_card (Finset.insert_subset ha hZs)
      rw [Finset.card_insert_of_notMem haZ] at hle ⊢
      have hodd : Odd (s.card - Z.card) := Nat.not_even_iff_odd.mp hev
      obtain ⟨k, hk⟩ := hodd
      refine ⟨k, ?_⟩
      have hs1 := Nat.sub_add_cancel (Nat.le_of_succ_le hle)
      have hs2 := Nat.sub_add_cancel hle
      linarith

/-- Decidable core of **Müller's Theorem (1977)**. -/
private lemma mueller_decidable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hE_ncard : Nat.factorial (Fintype.card V) < 2 ^ (G.edgeSet.ncard - 1))
    (h : EdgeHypomorphic G H) : Nonempty (G ≃g H) := by
  have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card' G.edgeSet]
    congr 1
  have hE : Nat.factorial (Fintype.card V) < 2 ^ (G.edgeFinset.card - 1) := hnc ▸ hE_ncard
  have hcard : G.edgeFinset.card = H.edgeFinset.card := (kelly_edge_count h).1
  by_contra hnotiso
  have hembH : embCount G.edgeFinset H = 0 := by
    by_contra hne
    exact hnotiso (iso_of_embCount_pos hcard (Nat.pos_of_ne_zero hne))
  have hself : 1 ≤ embCount G.edgeFinset G := one_le_embCount_self G
  have hm_pos : 0 < G.edgeFinset.card := by
    by_contra hm0
    have h0 : G.edgeFinset.card = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0] at hE
    have hfac : 1 ≤ Nat.factorial (Fintype.card V) := Nat.factorial_pos _
    norm_num at hE
    linarith
  let evens : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun X => Even (G.edgeFinset.card - X.card)
  have heach_ge_one : ∀ X ∈ evens, 1 ≤ exactCount G.edgeFinset X G := by
    intro X hX
    have hXsub : X ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
    have hXev : Even (G.edgeFinset.card - X.card) := (Finset.mem_filter.mp hX).2
    have hdiff := exactCount_diff_eq h hXsub
    rw [hembH, Nat.cast_zero, sub_zero, Even.neg_one_pow hXev, one_mul] at hdiff
    have hge_int : (1 : ℤ) ≤ (exactCount G.edgeFinset X G : ℤ) := by
      have hself_int : (1 : ℤ) ≤ (embCount G.edgeFinset G : ℤ) := by exact_mod_cast hself
      have hH_nonneg : (0 : ℤ) ≤ (exactCount G.edgeFinset X H : ℤ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast hge_int
  have hsum_le_perm :
      ∑ X ∈ evens, exactCount G.edgeFinset X G ≤ (Finset.univ : Finset (Equiv.Perm V)).card := by
    let hit : Equiv.Perm V → Finset (Sym2 V) :=
      fun π => G.edgeFinset.filter fun e => Sym2.map π e ∈ G.edgeFinset
    have hfiber :
        ∑ X ∈ evens, exactCount G.edgeFinset X G =
          ((Finset.univ : Finset (Equiv.Perm V)).filter fun π => hit π ∈ evens).card := by
      have hfw := Finset.card_eq_sum_card_fiberwise (f := hit)
        (s := (Finset.univ : Finset (Equiv.Perm V)).filter fun π => hit π ∈ evens)
        (t := evens) (fun π hπ => (Finset.mem_filter.mp hπ).2)
      rw [hfw]
      refine Finset.sum_congr rfl fun X hX => ?_
      unfold exactCount
      congr 1
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hit]
      exact ⟨fun heq => ⟨heq ▸ hX, heq⟩, fun ⟨_, heq⟩ => heq⟩
    rw [hfiber]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hsum_ge : evens.card ≤ ∑ X ∈ evens, exactCount G.edgeFinset X G := by
    calc
      evens.card = ∑ _X ∈ evens, 1 := by simp
      _ ≤ ∑ X ∈ evens, exactCount G.edgeFinset X G := Finset.sum_le_sum heach_ge_one
  have hevens_card : evens.card = 2 ^ (G.edgeFinset.card - 1) :=
    card_even_odd_powerset G.edgeFinset (Finset.card_pos.mp hm_pos)
  have hperm_card : (Finset.univ : Finset (Equiv.Perm V)).card = Nat.factorial (Fintype.card V) := by
    rw [Finset.card_univ, Fintype.card_perm]
  linarith

end DecidableSection

/-! ### Part 3: Exact upstream theorems (Lovász 1972 and Müller 1977) -/

/-- **Lovász (1972): graphs with more than half of all possible edges are edge-reconstructible.**
Exact upstream target `edge_reconstruction_conjecture.variants.lovasz`. -/
theorem edge_reconstruction_conjecture_lovasz {V : Type} [Fintype V]
    (G H : SimpleGraph V) (hE : (Fintype.card V).choose 2 < 2 * G.edgeSet.ncard)
    (h : EdgeHypomorphic G H) : Nonempty (G ≃g H) :=
  @lovasz_decidable V _ (Classical.decEq V) G H (Classical.decRel G.Adj) (Classical.decRel H.Adj) hE h

/-- **Müller (1977): graphs with `n! < 2 ^ (m - 1)` are edge-reconstructible.**
Exact upstream target `edge_reconstruction_conjecture.variants.mueller`. -/
theorem edge_reconstruction_conjecture_mueller {V : Type} [Fintype V]
    (G H : SimpleGraph V) (hE : Nat.factorial (Fintype.card V) < 2 ^ (G.edgeSet.ncard - 1))
    (h : EdgeHypomorphic G H) : Nonempty (G ≃g H) :=
  @mueller_decidable V _ (Classical.decEq V) G H (Classical.decRel G.Adj) (Classical.decRel H.Adj) hE h

end PegBoard141_EdgeReconstructionLovaszMueller
