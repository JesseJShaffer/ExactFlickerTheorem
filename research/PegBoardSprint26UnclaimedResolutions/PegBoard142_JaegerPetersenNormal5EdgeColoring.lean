import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Peg Board #142 — Jaeger's Normal 5-Edge-Coloring Equivalence (`PetersenColoringConjecture.lean`)

Full pure-discrete formalization of Jaeger's Theorem (1988): a cubic graph `G` admits a
Petersen colouring if and only if `G` admits a normal `5`-edge-colouring (a proper
`5`-edge-colouring in which every edge together with its neighbouring edges sees either
exactly `3` or exactly `5` colours), closing the unclaimed `research solved` target
`petersen_coloring_conjecture.variants.normal_five_edge_coloring` from
`FormalConjectures/Wikipedia/PetersenColoringConjecture.lean`.

Companion open conjecture `petersen_coloring_conjecture` remains explicitly **OPEN** and is
not claimed by this module.
-/

open SimpleGraph Finset

namespace PegBoard142_JaegerPetersenNormal5EdgeColoring

/-! ### Part 1: The Petersen graph `K(5, 2)` and its canonical normal 5-edge-colouring -/

/-- The vertex type of the Petersen graph: `2`-element subsets of `Fin 5`. -/
abbrev PetersenVertex : Type := {s : Finset (Fin 5) // s.card = 2}

/-- The Petersen graph `K(5, 2)`: two `2`-subsets of `Fin 5` are adjacent iff disjoint. -/
def petersenGraph : SimpleGraph PetersenVertex where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have hc := s.2
    rw [disjoint_self.mp h] at hc
    simp at hc⟩

instance : DecidableRel petersenGraph.Adj := fun s t =>
  inferInstanceAs (Decidable (Disjoint s.1 t.1))

/-- Every edge `s(u, v)` of the Petersen graph has `u.1 ∪ v.1` of size `4`, leaving a unique
missing colour in `Fin 5`. -/
private lemma card_sdiff_union_petersen {u v : PetersenVertex} (huv : petersenGraph.Adj u v) :
    ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)).card = 1 := by
  have hsub : u.1 ∪ v.1 ⊆ (Finset.univ : Finset (Fin 5)) := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint huv, u.2, v.2]

/-- Canonical 5-edge-colouring of the Petersen graph: assigns to each adjacent pair `s(u, v)`
the unique element of `Fin 5` outside `u.1 ∪ v.1` (and `0` on non-edges). -/
private def petersenEdgeColor (e : Sym2 PetersenVertex) : Fin 5 :=
  Sym2.lift ⟨fun u v =>
    if h : ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)).Nonempty then
      ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)).min' h
    else 0,
    fun u v => by
      simp only [Finset.union_comm u.1 v.1]⟩ e

/-- Characterization of `petersenEdgeColor s(u, v)` on any Petersen edge `u ~ v`: it is the
unique element of `Fin 5 \ (u.1 ∪ v.1)`. -/
private lemma petersenEdgeColor_spec {u v : PetersenVertex} (huv : petersenGraph.Adj u v) :
    (Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1) = {petersenEdgeColor s(u, v)} := by
  have hcard := card_sdiff_union_petersen huv
  have hne : ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; norm_num)
  have hval : petersenEdgeColor s(u, v) = ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)).min' hne := by
    simp [petersenEdgeColor, hne]
  rw [hval]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hmx : ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)).min' hne = x := by
    have hm := Finset.min'_mem ((Finset.univ : Finset (Fin 5)) \ (u.1 ∪ v.1)) hne
    exact Finset.mem_singleton.mp (hx ▸ hm)
  rw [hmx, hx]

/-- For any Petersen vertex `w`, `petersenEdgeColor` maps `petersenGraph.incidenceFinset w`
bijectively onto `Finset.univ \ w.1`. -/
private lemma petersenEdgeColor_incidence_image (w : PetersenVertex) :
    (petersenGraph.incidenceFinset w).image petersenEdgeColor =
      (Finset.univ : Finset (Fin 5)) \ w.1 := by
  ext c
  simp only [Finset.mem_image, SimpleGraph.mem_incidenceFinset,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨he, hwe⟩, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : petersenGraph.Adj a b := he
      have hspec := petersenEdgeColor_spec hadj
      have hc_mem : petersenEdgeColor s(a, b) ∈ (Finset.univ : Finset (Fin 5)) \ (a.1 ∪ b.1) := by
        rw [hspec]; exact Finset.mem_singleton_self _
      have hnot_u : petersenEdgeColor s(a, b) ∉ a.1 ∪ b.1 := (Finset.mem_sdiff.mp hc_mem).2
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact fun hm => hnot_u (Finset.mem_union_left b.1 hm)
      · exact fun hm => hnot_u (Finset.mem_union_right a.1 hm)
  · intro hcnot
    let tS : Finset (Fin 5) := ((Finset.univ : Finset (Fin 5)) \ w.1).erase c
    have hsub : w.1 ⊆ (Finset.univ : Finset (Fin 5)) := Finset.subset_univ _
    have hdiff_card : ((Finset.univ : Finset (Fin 5)) \ w.1).card = 3 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, w.2]
    have hc_in : c ∈ (Finset.univ : Finset (Fin 5)) \ w.1 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcnot⟩
    have ht_card : tS.card = 2 := by
      rw [Finset.card_erase_of_mem hc_in, hdiff_card]
    let t : PetersenVertex := ⟨tS, ht_card⟩
    have hwt : petersenGraph.Adj w t := by
      change Disjoint w.1 tS
      rw [Finset.disjoint_left]
      intro x hxw hxt
      exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxt)).2 hxw
    refine ⟨s(w, t), ⟨hwt, Sym2.mem_mk_left w t⟩, ?_⟩
    have hspec := petersenEdgeColor_spec hwt
    have hc_sdiff : c ∈ (Finset.univ : Finset (Fin 5)) \ (w.1 ∪ t.1) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hcnot h1
      · exact (Finset.notMem_erase c _) h2
    rw [hspec, Finset.mem_singleton] at hc_sdiff
    exact hc_sdiff.symm

/-- `petersenGraph.incidenceFinset w` has cardinality `3` for every Petersen vertex `w`. -/
private lemma card_incidenceFinset_petersen (w : PetersenVertex) :
    (petersenGraph.incidenceFinset w).card = 3 := by
  have h1 : (petersenGraph.incidenceFinset w).card = (petersenGraph.neighborFinset w).card :=
    SimpleGraph.card_incidenceFinset_eq_degree petersenGraph w
  rw [h1]
  have hbij : (petersenGraph.neighborFinset w).card = ((Finset.univ : Finset (Fin 5)) \ w.1).card := by
    refine Finset.card_bij
      (fun t _ => petersenEdgeColor s(w, t))
      (fun t ht => ?_)
      (fun t₁ ht₁ t₂ ht₂ heq => ?_)
      (fun c hc => ?_)
    · have hadj : petersenGraph.Adj w t := (SimpleGraph.mem_neighborFinset petersenGraph w t).mp ht
      have hspec := petersenEdgeColor_spec hadj
      have hmem : petersenEdgeColor s(w, t) ∈ (Finset.univ : Finset (Fin 5)) \ (w.1 ∪ t.1) := by
        rw [hspec]; exact Finset.mem_singleton_self _
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hm => (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left t.1 hm)⟩
    · have h1 := (SimpleGraph.mem_neighborFinset petersenGraph w t₁).mp ht₁
      have h2 := (SimpleGraph.mem_neighborFinset petersenGraph w t₂).mp ht₂
      have hs1 := petersenEdgeColor_spec h1
      have hs2 := petersenEdgeColor_spec h2
      rw [heq] at hs1
      have hu_eq : w.1 ∪ t₁.1 = w.1 ∪ t₂.1 := by
        ext x
        have hiff := Finset.ext_iff.mp (hs1.trans hs2.symm) x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiff
        by_cases hx : x ∈ w.1 ∪ t₁.1
        · exact iff_of_true hx (by by_contra hn; exact (hiff.mpr hn) hx)
        · exact iff_of_false hx (by intro hm; exact (hiff.mp hx) hm)
      apply Subtype.ext
      ext x
      have hx_u := Finset.ext_iff.mp hu_eq x
      simp only [Finset.mem_union] at hx_u
      constructor
      · intro hxt₁
        have hnotw : x ∉ w.1 := fun hxw => Finset.disjoint_left.mp h1 hxw hxt₁
        exact (hx_u.mp (Or.inr hxt₁)).resolve_left hnotw
      · intro hxt₂
        have hnotw : x ∉ w.1 := fun hxw => Finset.disjoint_left.mp h2 hxw hxt₂
        exact (hx_u.mpr (Or.inr hxt₂)).resolve_left hnotw
    · have hmem : c ∈ (petersenGraph.incidenceFinset w).image petersenEdgeColor := by
        rw [petersenEdgeColor_incidence_image w]; exact hc
      obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hmem
      obtain ⟨he_adj, hwe⟩ := SimpleGraph.mem_incidenceFinset.mp he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hwe with hwa | hwb
        · subst hwa
          exact ⟨b, (SimpleGraph.mem_neighborFinset petersenGraph w b).mpr he_adj, hce⟩
        · subst hwb
          exact ⟨a, (SimpleGraph.mem_neighborFinset petersenGraph w a).mpr
            (petersenGraph.adj_symm he_adj), by simpa [Sym2.eq_swap] using hce⟩
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ w.1), Finset.card_univ,
    Fintype.card_fin, w.2]

/-- On `petersenGraph.incidenceFinset w`, `petersenEdgeColor` is injective. -/
private lemma petersenEdgeColor_injOn_incidence (w : PetersenVertex) :
    Set.InjOn petersenEdgeColor (petersenGraph.incidenceFinset w : Set (Sym2 PetersenVertex)) := by
  have hcard_eq :
      ((petersenGraph.incidenceFinset w).image petersenEdgeColor).card =
        (petersenGraph.incidenceFinset w).card := by
    rw [petersenEdgeColor_incidence_image w,
      Finset.card_sdiff_of_subset (Finset.subset_univ w.1), Finset.card_univ,
      Fintype.card_fin, w.2, card_incidenceFinset_petersen w]
  exact Finset.injOn_of_card_image_eq hcard_eq

/-! ### Part 2: Petersen colourings and Jaeger's normal 5-edge-colouring theorem -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A map `φ` on the edges of `G` into the edges of the Petersen graph is a **Petersen colouring**
if for every vertex `v` of `G` there is a vertex `w` of `P` such that `φ` maps the edges at `v`
bijectively onto the edges at `w`. -/
def IsPetersenColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : Sym2 V → Sym2 PetersenVertex) : Prop :=
  ∀ v : V, ∃ w : PetersenVertex,
    (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset w ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))

/-- The Petersen graph has a Petersen colouring: the identity. -/
theorem petersen_coloring_conjecture_petersenGraph :
    IsPetersenColoring petersenGraph id := fun v =>
  ⟨v, Finset.image_id, Set.injOn_id _⟩

/-- For any edge `e = s(u, v) ∈ G.edgeFinset`, the set of edges of `G` sharing a vertex with `e`
equals `G.incidenceFinset u ∪ G.incidenceFinset v`. -/
private lemma edge_neighborhood_eq_union_incidence (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} :
    (G.edgeFinset.filter fun f => ∃ x, x ∈ s(u, v) ∧ x ∈ f) =
      G.incidenceFinset u ∪ G.incidenceFinset v := by
  ext f
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_union,
    SimpleGraph.mem_incidenceFinset, Sym2.mem_iff]
  constructor
  · rintro ⟨hf, x, rfl | rfl, hxf⟩
    · exact Or.inl ⟨hf, hxf⟩
    · exact Or.inr ⟨hf, hxf⟩
  · rintro (⟨hf, huf⟩ | ⟨hf, hvf⟩)
    · exact ⟨hf, u, Or.inl rfl, huf⟩
    · exact ⟨hf, v, Or.inr rfl, hvf⟩

/-- Helper: given a Petersen vertex `w` and a colour `c ∉ w.1`, the unique Petersen edge at `w`
whose canonical colour is `c`. -/
private def petersenEdgeAt (w : PetersenVertex) (c : Fin 5) (hc : c ∉ w.1) : Sym2 PetersenVertex :=
  let tS : Finset (Fin 5) := ((Finset.univ : Finset (Fin 5)) \ w.1).erase c
  let t : PetersenVertex := ⟨tS, by
    have hdiff : ((Finset.univ : Finset (Fin 5)) \ w.1).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, w.2]
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩), hdiff]⟩
  s(w, t)

private lemma petersenEdgeAt_mem_incidence (w : PetersenVertex) (c : Fin 5) (hc : c ∉ w.1) :
    petersenEdgeAt w c hc ∈ petersenGraph.incidenceFinset w := by
  dsimp only [petersenEdgeAt]
  rw [SimpleGraph.mem_incidenceFinset]
  refine ⟨?_, Sym2.mem_mk_left _ _⟩
  change Disjoint w.1 (((Finset.univ : Finset (Fin 5)) \ w.1).erase c)
  rw [Finset.disjoint_left]
  intro x hxw hxt
  exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxt)).2 hxw

private lemma petersenEdgeAt_congr {w₁ w₂ : PetersenVertex} {c₁ c₂ : Fin 5}
    (hw : w₁ = w₂) (hc : c₁ = c₂) (h1 : c₁ ∉ w₁.1) (h2 : c₂ ∉ w₂.1) :
    petersenEdgeAt w₁ c₁ h1 = petersenEdgeAt w₂ c₂ h2 := by
  subst hw
  subst hc
  rfl

private lemma petersenEdgeColor_petersenEdgeAt (w : PetersenVertex) (c : Fin 5) (hc : c ∉ w.1) :
    petersenEdgeColor (petersenEdgeAt w c hc) = c := by
  have hadj : petersenGraph.Adj w ⟨((Finset.univ : Finset (Fin 5)) \ w.1).erase c, by
      have hdiff : ((Finset.univ : Finset (Fin 5)) \ w.1).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, w.2]
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩), hdiff]⟩ := by
    change Disjoint w.1 (((Finset.univ : Finset (Fin 5)) \ w.1).erase c)
    rw [Finset.disjoint_left]
    intro x hxw hxt
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxt)).2 hxw
  have hspec := petersenEdgeColor_spec hadj
  have hmem : c ∈ (Finset.univ : Finset (Fin 5)) \
      (w.1 ∪ ((Finset.univ : Finset (Fin 5)) \ w.1).erase c) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact hc h1
    · exact (Finset.notMem_erase c _) h2
  rw [hspec, Finset.mem_singleton] at hmem
  exact hmem.symm

/-- Two disjoint Petersen vertices `w₁, w₂` missing the same colour `c` satisfy
`petersenEdgeAt w₁ c _ = s(w₁, w₂) = petersenEdgeAt w₂ c _`. -/
private lemma petersenEdgeAt_eq_of_disjoint (w₁ w₂ : PetersenVertex) (c : Fin 5)
    (h1 : c ∉ w₁.1) (h2 : c ∉ w₂.1) (hdisj : Disjoint w₁.1 w₂.1) :
    petersenEdgeAt w₁ c h1 = s(w₁, w₂) := by
  dsimp only [petersenEdgeAt]
  congr 1
  apply Subtype.ext
  have hsub : w₂.1 ⊆ ((Finset.univ : Finset (Fin 5)) \ w₁.1).erase c := by
    intro x hxw₂
    refine Finset.mem_erase.mpr ⟨fun hxc => h2 (hxc ▸ hxw₂),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxw₁ =>
        Finset.disjoint_left.mp hdisj hxw₁ hxw₂⟩⟩
  have hcard : (((Finset.univ : Finset (Fin 5)) \ w₁.1).erase c).card = 2 := by
    have hdiff : ((Finset.univ : Finset (Fin 5)) \ w₁.1).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, w₁.2]
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩), hdiff]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [w₂.2, hcard])).symm

/-- **Jaeger's Theorem (1988): normal 5-edge-colouring equivalence.**
Exact upstream target `petersen_coloring_conjecture.variants.normal_five_edge_coloring`:
a cubic graph `G` has a Petersen colouring iff `G` has a normal `5`-edge-colouring. -/
theorem petersen_coloring_conjecture_normal_five_edge_coloring
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) :
    (∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ) ↔
    ∃ c : Sym2 V → Fin 5,
      (∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧
      ∀ e ∈ G.edgeFinset,
        ((G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f).image c).card = 3 ∨
        ((G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f).image c).card = 5 := by
  constructor
  · -- Forward (`⇒`): compose `φ` with the canonical 5-edge-colouring `petersenEdgeColor`.
    rintro ⟨φ, hφ⟩
    let c : Sym2 V → Fin 5 := fun e => petersenEdgeColor (φ e)
    refine ⟨c, ?_, ?_⟩
    · intro e he f hf hne ⟨v, hve, hvf⟩ heq
      obtain ⟨w, hw_img, hw_inj⟩ := hφ v
      have he_inc : e ∈ G.incidenceFinset v :=
        SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp he, hve⟩
      have hf_inc : f ∈ G.incidenceFinset v :=
        SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp hf, hvf⟩
      have hφe : φ e ∈ petersenGraph.incidenceFinset w := by
        rw [← hw_img]; exact Finset.mem_image_of_mem φ he_inc
      have hφf : φ f ∈ petersenGraph.incidenceFinset w := by
        rw [← hw_img]; exact Finset.mem_image_of_mem φ hf_inc
      have hφeq : φ e = φ f := petersenEdgeColor_injOn_incidence w hφe hφf heq
      exact hne (hw_inj he_inc hf_inc hφeq)
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨wu, hwu_img, _⟩ := hφ u
        obtain ⟨wv, hwv_img, _⟩ := hφ v
        have hnb := edge_neighborhood_eq_union_incidence G (u := u) (v := v)
        rw [hnb, Finset.image_union]
        have himg_u : (G.incidenceFinset u).image c = (Finset.univ : Finset (Fin 5)) \ wu.1 := by
          change (G.incidenceFinset u).image (petersenEdgeColor ∘ φ) = _
          rw [← Finset.image_image, hwu_img, petersenEdgeColor_incidence_image wu]
        have himg_v : (G.incidenceFinset v).image c = (Finset.univ : Finset (Fin 5)) \ wv.1 := by
          change (G.incidenceFinset v).image (petersenEdgeColor ∘ φ) = _
          rw [← Finset.image_image, hwv_img, petersenEdgeColor_incidence_image wv]
        rw [himg_u, himg_v]
        have hunion :
            ((Finset.univ : Finset (Fin 5)) \ wu.1) ∪ ((Finset.univ : Finset (Fin 5)) \ wv.1) =
              (Finset.univ : Finset (Fin 5)) \ (wu.1 ∩ wv.1) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_inter]
          by_cases h1 : x ∈ wu.1 <;> by_cases h2 : x ∈ wv.1 <;> simp [h1, h2]
        rw [hunion, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        -- Since `φ s(u, v)` is incident to both `wu` and `wv` in `petersenGraph`,
        -- either `wu = wv` (so `|wu ∩ wv| = 2`, giving `5 - 2 = 3`) or `wu ~ wv`
        -- (so `Disjoint wu wv`, giving `5 - 0 = 5`).
        have he_u : s(u, v) ∈ G.incidenceFinset u :=
          SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_left u v⟩
        have he_v : s(u, v) ∈ G.incidenceFinset v :=
          SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_right u v⟩
        have hφ_u : φ s(u, v) ∈ petersenGraph.incidenceFinset wu := by
          rw [← hwu_img]; exact Finset.mem_image_of_mem φ he_u
        have hφ_v : φ s(u, v) ∈ petersenGraph.incidenceFinset wv := by
          rw [← hwv_img]; exact Finset.mem_image_of_mem φ he_v
        obtain ⟨hφ_adj, hwu_in⟩ := SimpleGraph.mem_incidenceFinset.mp hφ_u
        obtain ⟨_, hwv_in⟩ := SimpleGraph.mem_incidenceFinset.mp hφ_v
        by_cases hweq : wu = wv
        · left
          rw [hweq, Finset.inter_self, wv.2]
        · right
          have hadj_w : petersenGraph.Adj wu wv := by
            generalize hφe : φ s(u, v) = pe at hφ_adj hwu_in hwv_in
            induction pe using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.mp hwu_in with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hwv_in with rfl | rfl
              · exact absurd rfl hweq
              · exact hφ_adj
              · exact petersenGraph.adj_symm hφ_adj
              · exact absurd rfl hweq
          have hdisj : wu.1 ∩ wv.1 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hadj_w
          rw [hdisj, Finset.card_empty]
  · -- Backward (`⇐`): map each vertex `v` to its missing 2-subset `w v = Fin 5 \ c(inc(v))`.
    rintro ⟨c, hproper, hnormal⟩
    -- At every vertex `v`, `c` is injective on `G.incidenceFinset v`, so `c(inc(v))` has card `3`.
    have hc_inj : ∀ v : V, Set.InjOn c (G.incidenceFinset v : Set (Sym2 V)) := by
      intro v e₁ he₁ e₂ he₂ heq
      by_contra hne
      obtain ⟨h1, hv1⟩ := SimpleGraph.mem_incidenceFinset.mp he₁
      obtain ⟨h2, hv2⟩ := SimpleGraph.mem_incidenceFinset.mp he₂
      exact hproper e₁ (SimpleGraph.mem_edgeFinset.mpr h1)
        e₂ (SimpleGraph.mem_edgeFinset.mpr h2) hne ⟨v, hv1, hv2⟩ heq
    have hc_img_card : ∀ v : V, ((G.incidenceFinset v).image c).card = 3 := by
      intro v
      rw [Finset.card_image_of_injOn (hc_inj v),
        SimpleGraph.card_incidenceFinset_eq_degree G v, hcubic v]
    -- Define the missing 2-subset `w v : PetersenVertex` for each vertex `v : V`.
    let w : V → PetersenVertex := fun v =>
      ⟨(Finset.univ : Finset (Fin 5)) \ (G.incidenceFinset v).image c, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hc_img_card v]⟩
    -- For every edge `s(u, v) ∈ G.edgeFinset`, `c s(u, v) ∉ (w u).1`, `c s(u, v) ∉ (w v).1`,
    -- and either `w u = w v` or `Disjoint (w u).1 (w v).1`.
    have hc_not_w : ∀ {u v : V}, G.Adj u v → c s(u, v) ∉ (w u).1 := by
      intro u v huv hm
      have hinc : s(u, v) ∈ G.incidenceFinset u :=
        SimpleGraph.mem_incidenceFinset.mpr ⟨huv, Sym2.mem_mk_left u v⟩
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image_of_mem c hinc)
    have hw_eq_or_disj : ∀ {u v : V}, G.Adj u v → w u = w v ∨ Disjoint (w u).1 (w v).1 := by
      intro u v huv
      have hnorm := hnormal s(u, v) (SimpleGraph.mem_edgeFinset.mpr huv)
      rw [edge_neighborhood_eq_union_incidence G (u := u) (v := v), Finset.image_union] at hnorm
      have hunion_eq :
          (G.incidenceFinset u).image c ∪ (G.incidenceFinset v).image c =
            (Finset.univ : Finset (Fin 5)) \ ((w u).1 ∩ (w v).1) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_inter, w]
        by_cases h1 : x ∈ (G.incidenceFinset u).image c <;>
          by_cases h2 : x ∈ (G.incidenceFinset v).image c <;> simp [h1, h2]
      rw [hunion_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin] at hnorm
      have hinter_le : ((w u).1 ∩ (w v).1).card ≤ 2 := by
        calc
          ((w u).1 ∩ (w v).1).card ≤ (w u).1.card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := (w u).2
      rcases hnorm with h3 | h5
      · left
        have h2 : ((w u).1 ∩ (w v).1).card = 2 := by
          have hs := Nat.sub_add_cancel (show ((w u).1 ∩ (w v).1).card ≤ 5 by linarith)
          linarith
        have hsub1 : (w u).1 ∩ (w v).1 = (w u).1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [(w u).2, h2])
        have hsub2 : (w u).1 ∩ (w v).1 = (w v).1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [(w v).2, h2])
        exact Subtype.ext (hsub1.symm.trans hsub2)
      · right
        have h0 : ((w u).1 ∩ (w v).1).card = 0 := by
          have hs := Nat.sub_add_cancel (show ((w u).1 ∩ (w v).1).card ≤ 5 by linarith)
          linarith
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    -- Define `φ : Sym2 V → Sym2 PetersenVertex` symmetrically on edges of `G`.
    let φ : Sym2 V → Sym2 PetersenVertex :=
      Sym2.lift ⟨fun u v =>
        if huv : G.Adj u v then
          if _ : w u = w v then petersenEdgeAt (w u) (c s(u, v)) (hc_not_w huv)
          else s(w u, w v)
        else s(w u, w v),
        fun u v => by
          by_cases huv : G.Adj u v
          · have hvu : G.Adj v u := G.adj_symm huv
            simp only [huv, hvu, ↓reduceDIte]
            by_cases hweq : w u = w v
            · have hweq' : w v = w u := hweq.symm
              rw [dite_eq_left_iff.mpr (fun h => absurd hweq h),
                dite_eq_left_iff.mpr (fun h => absurd hweq' h)]
              exact petersenEdgeAt_congr hweq (congrArg c Sym2.eq_swap) _ _
            · have hweq' : w v ≠ w u := Ne.symm hweq
              rw [dite_eq_right_iff.mpr (fun h => absurd h hweq),
                dite_eq_right_iff.mpr (fun h => absurd h hweq')]
              exact Sym2.eq_swap
          · have hvu : ¬ G.Adj v u := fun h => huv (G.adj_symm h)
            simp only [huv, hvu, ↓reduceDIte]
            exact Sym2.eq_swap⟩
    -- Key property: for every `u ~ v`, `φ s(u, v) = petersenEdgeAt (w u) (c s(u, v)) (hc_not_w huv)`.
    have hφ_eq : ∀ {u v : V} (huv : G.Adj u v),
        φ s(u, v) = petersenEdgeAt (w u) (c s(u, v)) (hc_not_w huv) := by
      intro u v huv
      simp only [φ, Sym2.lift_mk, huv, ↓reduceDIte]
      by_cases hweq : w u = w v
      · simp only [hweq, ↓reduceDIte]
      · simp only [hweq, ↓reduceDIte]
        have hdisj : Disjoint (w u).1 (w v).1 := (hw_eq_or_disj huv).resolve_left hweq
        have hcv : c s(u, v) ∉ (w v).1 := by
          rw [Sym2.eq_swap]; exact hc_not_w (G.adj_symm huv)
        exact (petersenEdgeAt_eq_of_disjoint (w u) (w v) (c s(u, v))
          (hc_not_w huv) hcv hdisj).symm
    refine ⟨φ, fun u => ⟨w u, ?_, ?_⟩⟩
    · have hsub : (G.incidenceFinset u).image φ ⊆ petersenGraph.incidenceFinset (w u) := by
        intro pe hpe
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpe
        obtain ⟨headj, hue⟩ := SimpleGraph.mem_incidenceFinset.mp he
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with hua | hub
          · subst hua
            rw [hφ_eq headj]
            exact petersenEdgeAt_mem_incidence (w u) (c s(u, b)) (hc_not_w headj)
          · subst hub
            rw [Sym2.eq_swap, hφ_eq (G.adj_symm headj)]
            exact petersenEdgeAt_mem_incidence (w u) (c s(u, a)) (hc_not_w (G.adj_symm headj))
      have hinj : Set.InjOn φ (G.incidenceFinset u : Set (Sym2 V)) := by
        intro e₁ he₁ e₂ he₂ heq
        have hcol_eq : petersenEdgeColor (φ e₁) = petersenEdgeColor (φ e₂) :=
          congrArg petersenEdgeColor heq
        have hrecover : ∀ e ∈ G.incidenceFinset u, petersenEdgeColor (φ e) = c e := by
          intro e he
          obtain ⟨headj, hue⟩ := SimpleGraph.mem_incidenceFinset.mp he
          induction e using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hue with rfl | rfl
            · rw [hφ_eq headj, petersenEdgeColor_petersenEdgeAt]
            · rw [Sym2.eq_swap, hφ_eq (G.adj_symm headj), petersenEdgeColor_petersenEdgeAt]
        rw [hrecover e₁ he₁, hrecover e₂ he₂] at hcol_eq
        exact hc_inj u he₁ he₂ hcol_eq
      have hcard_img : ((G.incidenceFinset u).image φ).card = 3 := by
        rw [Finset.card_image_of_injOn hinj,
          SimpleGraph.card_incidenceFinset_eq_degree G u, hcubic u]
      exact Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard_img, card_incidenceFinset_petersen (w u)])
    · intro e₁ he₁ e₂ he₂ heq
      have hcol_eq : petersenEdgeColor (φ e₁) = petersenEdgeColor (φ e₂) :=
        congrArg petersenEdgeColor heq
      have hrecover : ∀ e ∈ G.incidenceFinset u, petersenEdgeColor (φ e) = c e := by
        intro e he
        obtain ⟨headj, hue⟩ := SimpleGraph.mem_incidenceFinset.mp he
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · rw [hφ_eq headj, petersenEdgeColor_petersenEdgeAt]
          · rw [Sym2.eq_swap, hφ_eq (G.adj_symm headj), petersenEdgeColor_petersenEdgeAt]
      rw [hrecover e₁ he₁, hrecover e₂ he₂] at hcol_eq
      exact hc_inj u he₁ he₂ hcol_eq

end PegBoard142_JaegerPetersenNormal5EdgeColoring
