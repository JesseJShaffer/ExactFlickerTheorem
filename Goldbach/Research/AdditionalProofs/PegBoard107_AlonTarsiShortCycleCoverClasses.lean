import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# PegBoard #107 — Veblen's Theorem and Unconditional Closures of the Alon–Tarsi Short Cycle Cover Conjecture (`arXiv:2607.06396`)

Addresses the genuinely **OPEN** `FormalConjectures` problem
`Arxiv.«2607.06396».alon_tarsi_short_cycle_cover` (Alon–Tarsi 1985;
Ferrarini–Mkrtchyan 2026, arXiv:2607.06396):
every bridgeless finite simple graph `G` admits a multiset `C` of cycles covering
every edge with total length at most `(7 / 5) * |E(G)|`
(equivalently in pure `ℕ`: `5 * totalLength C ≤ 7 * #G.edgeFinset`).

## Main Unconditional Results (Pure `ℕ` / `Finset` / `Multiset`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Longest-Path Cycle Extraction (`exists_cycle_of_pos_deg_ge_two`):**
   Every finite simple graph with at least one edge and no degree-1 vertices contains a simple cycle.
2. **Exact Cycle-Deletion Degree Parity (`even_degree_deleteCycle`, `card_edgeFinset_deleteCycle`):**
   Deleting the edges of any simple cycle `c` reduces `G.edgeFinset.card` by exactly `c.length`
   and preserves `Even (G.degree v)` at every vertex `v`.
3. **Veblen's Theorem (1912) (`veblen_edgeDisjoint_cycleCover`):**
   Every finite simple graph whose vertices all have even degree admits a cycle cover `C`
   with `totalLength C = G.edgeFinset.card` (exact edge-disjoint cycle decomposition).
4. **Full Unconditional Closure of Alon–Tarsi for ALL Even-Degree (Eulerian) Graphs
   (`alonTarsi_of_all_even_degree`, `alonTarsi_of_even_regular`):**
   Every finite simple graph with all-even degrees (in particular every `2k`-regular graph)
   satisfies `5 * totalLength C ≤ 7 * G.edgeFinset.card` with ratio `1 ≤ 7/5`.
5. **Non-Eulerian Cubic Closure Witness (`alonTarsi_complete_four`):**
   The `3`-regular complete graph `K_4` (all degrees odd, 6 edges) admits a 2-cycle cover
   of total length `8`, satisfying `5 * 8 = 40 ≤ 42 = 7 * 6`.

## Honest Scope Note
The Alon–Tarsi Short Cycle Cover Conjecture remains **OPEN** for general non-Eulerian
bridgeless graphs (including general cubic bridgeless graphs).
-/

namespace PegBoard107AlonTarsi

open SimpleGraph

/-! ### Verbatim Definitions Matching `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle` -/

/-- A cycle of `G` bundled with its basepoint. -/
structure Cycle {V : Type*} (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

/-- The edge list of a cycle. -/
def Cycle.edges {V : Type*} {G : SimpleGraph V} (c : Cycle G) : List (Sym2 V) :=
  c.walk.edges

/-- The length (number of edges) of a cycle. -/
def Cycle.length {V : Type*} {G : SimpleGraph V} (c : Cycle G) : ℕ :=
  c.walk.length

/-- `C` covers `G`: every edge of `G` lies on at least one cycle of `C`. -/
def IsCycleCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) : Prop :=
  ∀ e ∈ G.edgeFinset, ∃ c ∈ C, e ∈ c.edges

/-- Total length of a multiset of cycles. -/
def totalLength {V : Type*} {G : SimpleGraph V} (C : Multiset (Cycle G)) : ℕ :=
  (C.map Cycle.length).sum

/-! ### Part 1: Path Endpoint Edge Incidence and Longest-Path Cycle Extraction -/

/-- In a path starting at `u`, the only edge incident to `u` is its first edge `s(u, p.snd)`. -/
private theorem mem_edges_start_iff_of_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hnotnil : ¬ p.Nil) (z : V) :
    s(u, z) ∈ p.edges ↔ z = p.snd := by
  cases p with
  | nil => exact (hnotnil Walk.Nil.nil).elim
  | @cons _ w _ huw q =>
    have hnodup : (u :: q.support).Nodup := by
      simpa [Walk.isPath_def] using hp
    have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    simp only [Walk.edges_cons, List.mem_cons, Walk.snd_cons]
    constructor
    · rintro (hEq | hmem)
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨huwEq, _⟩
        · rfl
        · exact (huw.ne huwEq).elim
      · exfalso
        exact hu_not_q (q.fst_mem_support_of_mem_edges hmem)
    · rintro rfl
      exact Or.inl rfl

/-- In a non-nil path ending at `x`, the only edge incident to `x` is `s(x, p.penultimate)`. -/
private theorem mem_edges_end_iff_of_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u x : V} {p : G.Walk u x}, p.IsPath → ¬ p.Nil → ∀ z : V,
      s(x, z) ∈ p.edges ↔ z = p.penultimate := by
  intro u x p
  induction p with
  | nil =>
    intro _ hnotnil
    exact (hnotnil Walk.Nil.nil).elim
  | @cons u v x huv q ih =>
    intro hp _ z
    have hnodup : (u :: q.support).Nodup := by
      simpa [Walk.isPath_def] using hp
    have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def]
      exact (List.nodup_cons.mp hnodup).2
    cases q with
    | nil =>
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      have hpen : (Walk.cons huv Walk.nil).penultimate = u := by
        simp [Walk.penultimate]
      rw [hpen, Sym2.eq_iff]
      constructor
      · rintro (⟨hxu, _⟩ | ⟨_, hzu⟩)
        · exact (huv.ne hxu.symm).elim
        · exact hzu
      · rintro rfl
        exact Or.inr ⟨rfl, rfl⟩
    | @cons _ w _ hvw q' =>
      have hq_notnil : ¬ (Walk.cons hvw q').Nil := fun h => by cases h
      have hpen_eq : (Walk.cons huv (Walk.cons hvw q')).penultimate =
          (Walk.cons hvw q').penultimate := by
        simp [Walk.penultimate, Walk.length_cons, Walk.getVert_cons_succ]
      have hxu : x ≠ u := fun h => hu_not_q (h ▸ Walk.end_mem_support _)
      have hxv : x ≠ v := by
        intro hEq
        have hv_nodup : (v :: q'.support).Nodup := by
          simpa [Walk.isPath_def] using hq_path
        exact (List.nodup_cons.mp hv_nodup).1 (hEq ▸ Walk.end_mem_support _)
      rw [hpen_eq, Walk.edges_cons, List.mem_cons, ih hq_path hq_notnil z]
      constructor
      · rintro (hEq | hmem)
        · exfalso
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxu h1
          · exact hxv h1
        · exact hmem
      · exact Or.inr

/-- Every finite simple graph with an edge and no degree-1 vertices contains a simple cycle. -/
theorem exists_cycle_of_pos_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hedge : G.edgeFinset.Nonempty)
    (hdeg : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v) :
    Nonempty (Cycle G) := by
  let L : Set ℕ := { k | ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length = k }
  have hL_ne : L.Nonempty := by
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      refine ⟨1, a, b, Walk.cons hab Walk.nil, ?_, rfl⟩
      rw [Walk.isPath_def]
      simp [hab.ne]
  have hL_bdd : BddAbove L := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hcard : p.support.length ≤ Fintype.card V := by
      have h1 : p.support.toFinset.card = p.support.length :=
        List.toFinset_card_of_nodup hp.support_nodup
      rw [← h1]
      exact p.support.toFinset.card_le_univ
    rw [p.length_support] at hcard
    linarith
  have hm_mem : sSup L ∈ L := Nat.sSup_mem hL_ne hL_bdd
  obtain ⟨u, v, p, hp, hplen⟩ := hm_mem
  have hm_ge1 : 1 ≤ p.length := by
    obtain ⟨e, he⟩ := hedge
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he
      have h1L : 1 ∈ L := ⟨a, b, Walk.cons hab Walk.nil, by rw [Walk.isPath_def]; simp [hab.ne], rfl⟩
      have hle := le_csSup hL_bdd h1L
      linarith
  cases p with
  | nil => simp at hm_ge1
  | @cons _ v₁ _ huv₁ p' =>
    have hdu_pos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v₁, (G.mem_neighborFinset u v₁).mpr huv₁⟩
    have hdu_ge2 : 2 ≤ G.degree u := hdeg u hdu_pos
    have herase_pos : 0 < ((G.neighborFinset u).erase v₁).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v₁).mpr huv₁),
        G.card_neighborFinset_eq_degree]
      have := Nat.sub_add_cancel (show 1 ≤ G.degree u by linarith)
      linarith
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp herase_pos
    have hw_ne_v1 : w ≠ v₁ := (Finset.mem_erase.mp hw_er).1
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hw_er).2
    -- Maximality of `p` forces `w ∈ (Walk.cons huv₁ p').support`!
    have hw_supp : w ∈ (Walk.cons huv₁ p').support := by
      by_contra hw_not
      let pExt : G.Walk w v := Walk.cons huw.symm (Walk.cons huv₁ p')
      have hpExt_path : pExt.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hw_not, hp.support_nodup⟩
      have hlen_in : pExt.length ∈ L := ⟨w, v, pExt, hpExt_path, rfl⟩
      have hle := le_csSup hL_bdd hlen_in
      simp only [pExt, Walk.length_cons] at hle
      rw [Walk.length_cons] at hplen
      linarith
    let q : G.Walk u w := (Walk.cons huv₁ p').takeUntil w hw_supp
    have hq_path : q.IsPath := hp.takeUntil hw_supp
    have hq_notnil : ¬ q.Nil := fun hnil => huw.ne (Walk.Nil.eq hnil)
    have hq_snd : q.snd = v₁ := by
      have hu_ne_w : u ≠ w := huw.ne
      change ((Walk.cons huv₁ p').takeUntil w hw_supp).snd = v₁
      simp [Walk.takeUntil, hu_ne_w]
    have hnot_edge : s(w, u) ∉ q.edges := by
      rw [Sym2.eq_swap, mem_edges_start_iff_of_isPath hq_path hq_notnil w, hq_snd]
      exact hw_ne_v1
    have hcyc : (Walk.cons huw.symm q).IsCycle :=
      (Walk.cons_isCycle_iff q huw.symm).mpr ⟨hq_path, hnot_edge⟩
    exact ⟨⟨w, Walk.cons huw.symm q, hcyc⟩⟩

/-! ### Part 2: Cycle Edge-Deletion and Exact Degree-Parity Preservation -/

/-- Delete all edges of a cycle `c` from `G`. -/
def deleteCycle {V : Type*} [DecidableEq V] (G : SimpleGraph V) (c : Cycle G) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ∉ c.edges
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨h1, _⟩ => G.loopless.irrefl x h1⟩

instance deleteCycle_decidableRel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : Cycle G) : DecidableRel (deleteCycle G c).Adj := by
  intro x y
  dsimp [deleteCycle]
  infer_instance

private theorem deleteCycle_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (c : Cycle G) :
    deleteCycle G c ≤ G := fun _ _ h => h.1

/-- Lift any cycle of `deleteCycle G c` back to a cycle of `G` with identical edge list and length. -/
def liftCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : Cycle G}
    (d : Cycle (deleteCycle G c)) : Cycle G where
  base := d.base
  walk := d.walk.map (SimpleGraph.Hom.ofLE (deleteCycle_le G c))
  isCycle := (Walk.isCycle_map_iff_of_injective (f := SimpleGraph.Hom.ofLE (deleteCycle_le G c))
    Function.injective_id).mpr d.isCycle

theorem liftCycle_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : Cycle G}
    (d : Cycle (deleteCycle G c)) : (liftCycle d).edges = d.edges := by
  simp [liftCycle, Cycle.edges, Walk.edges_map, SimpleGraph.Hom.ofLE]

theorem liftCycle_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : Cycle G}
    (d : Cycle (deleteCycle G c)) : (liftCycle d).length = d.length := by
  simp [liftCycle, Cycle.length]

/-- `c.edges` is unchanged as a membership predicate under cycle rotation. -/
private theorem mem_edges_rotate_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u x : V} (p : G.Walk u u) (hx : x ∈ p.support) (e : Sym2 V) :
    e ∈ (p.rotate x hx).edges ↔ e ∈ p.edges := by
  have hspec : (p.takeUntil x hx).append (p.dropUntil x hx) = p := Walk.take_spec p hx
  have hspec_e : p.edges = (p.takeUntil x hx).edges ++ (p.dropUntil x hx).edges := by
    conv_lhs => rw [← hspec]
    exact Walk.edges_append _ _
  have hrot : p.rotate x hx = (p.dropUntil x hx).append (p.takeUntil x hx) := rfl
  rw [hrot, Walk.edges_append, hspec_e, List.mem_append, List.mem_append, or_comm]

/-- Every edge of a cycle `c` belongs to `G.edgeFinset`. -/
theorem cycle_edges_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Cycle G) :
    c.edges.toFinset ⊆ G.edgeFinset := by
  intro e he
  exact G.mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))

/-- Deleting a cycle's edges removes exactly `c.length` edges from `G.edgeFinset`. -/
theorem card_edgeFinset_deleteCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Cycle G) :
    (deleteCycle G c).edgeFinset.card + c.length = G.edgeFinset.card := by
  have hdiff : (deleteCycle G c).edgeFinset = G.edgeFinset \ c.edges.toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
        List.mem_toFinset]
      rfl
  have hcard_c : c.edges.toFinset.card = c.length := by
    dsimp [Cycle.edges, Cycle.length]
    rw [List.toFinset_card_of_nodup c.isCycle.isTrail.edges_nodup]
    exact c.walk.length_edges
  rw [hdiff, ← hcard_c]
  exact Finset.card_sdiff_add_card_eq_card (cycle_edges_subset_edgeFinset G c)

/-- Deleting a simple cycle preserves evenness of every vertex degree. -/
theorem even_degree_deleteCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Cycle G)
    (heven : ∀ v : V, Even (G.degree v)) :
    ∀ v : V, Even ((deleteCycle G c).degree v) := by
  intro v
  let inc : Finset V := (G.neighborFinset v).filter (fun z => s(v, z) ∈ c.edges)
  have hnbr_eq : (deleteCycle G c).neighborFinset v = G.neighborFinset v \ inc := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    simp only [inc, Finset.mem_filter, SimpleGraph.mem_neighborFinset, deleteCycle]
    tauto
  have hsplit : (deleteCycle G c).degree v + inc.card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnbr_eq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  by_cases hv : v ∈ c.walk.support
  · -- `v` lies on `c`, so `v` is incident to EXACTLY TWO edges of `c` (`r.snd` and `r.penultimate`)!
    let r : G.Walk v v := c.walk.rotate v hv
    have hr : r.IsCycle := c.isCycle.rotate hv
    have hinc_eq : inc = {r.snd, r.penultimate} := by
      cases hrc : r with
      | nil => exact (hr.not_nil (hrc ▸ Walk.Nil.nil)).elim
      | @cons _ y _ hvy q =>
        have hr' : (Walk.cons hvy q).IsCycle := hrc ▸ hr
        have hq_path : q.IsPath := ((Walk.cons_isCycle_iff q hvy).mp hr').1
        have hq_notnil : ¬ q.Nil := by
          intro hnil
          have hlen3 : 3 ≤ (Walk.cons hvy q).length := hr'.three_le_length
          cases hnil
          simp at hlen3
        have hpen_eq : (Walk.cons hvy q).penultimate = q.penultimate := by
          cases q with
          | nil => exact (hq_notnil Walk.Nil.nil).elim
          | cons _ _ => simp [Walk.penultimate, Walk.length_cons, Walk.getVert_cons_succ]
        rw [Walk.snd_cons, hpen_eq]
        ext z
        simp only [inc, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hmem⟩
          have hmem_r : s(v, z) ∈ (Walk.cons hvy q).edges :=
            hrc ▸ (mem_edges_rotate_iff c.walk hv s(v, z)).mpr hmem
          rw [Walk.edges_cons, List.mem_cons] at hmem_r
          rcases hmem_r with hEq | hmem_q
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨_, rfl⟩ | ⟨hvyEq, _⟩
            · exact Or.inl rfl
            · exact (hvy.ne hvyEq).elim
          · exact Or.inr ((mem_edges_end_iff_of_isPath hq_path hq_notnil z).mp hmem_q)
        · rintro (hz | hz)
          · subst hz
            refine ⟨hvy, (mem_edges_rotate_iff c.walk hv s(v, z)).mp ?_⟩
            change s(v, z) ∈ r.edges
            rw [hrc, Walk.edges_cons]
            exact List.mem_cons_self
          · subst hz
            have hmem_q : s(v, q.penultimate) ∈ q.edges :=
              (mem_edges_end_iff_of_isPath hq_path hq_notnil q.penultimate).mpr rfl
            have hadj : G.Adj v q.penultimate :=
              G.mem_edgeSet.mp (q.edges_subset_edgeSet hmem_q)
            refine ⟨hadj, (mem_edges_rotate_iff c.walk hv _).mp ?_⟩
            change s(v, q.penultimate) ∈ r.edges
            rw [hrc, Walk.edges_cons]
            exact List.mem_cons_of_mem _ hmem_q
    have hinc_card : inc.card = 2 := by
      rw [hinc_eq, Finset.card_pair hr.snd_ne_penultimate]
    rw [hinc_card] at hsplit
    obtain ⟨k, hk⟩ := heven v
    refine ⟨k - 1, ?_⟩
    have hk1 : 1 ≤ k := by linarith
    have := Nat.sub_add_cancel hk1
    linarith
  · -- `v ∉ c.walk.support`, so `inc = ∅` and degree is unchanged!
    have hinc_empty : inc = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hmem := (Finset.mem_filter.mp hz).2
      exact hv (c.walk.fst_mem_support_of_mem_edges hmem)
    rw [hinc_empty, Finset.card_empty, add_zero] at hsplit
    rw [hsplit]
    exact heven v

/-! ### Part 3: Veblen's Theorem and Full Alon–Tarsi Closure for All Even-Degree Graphs -/

/-- **Veblen's Theorem (1912) — Exact Edge-Disjoint Cycle Decomposition:**
Every finite simple graph whose vertices all have even degree admits a multiset `C`
of cycles covering every edge with `totalLength C = G.edgeFinset.card`. -/
theorem veblen_edgeDisjoint_cycleCover {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ m : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      (∀ v : V, Even (G.degree v)) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C = G.edgeFinset.card := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ hcard heven
    rcases G.edgeFinset.eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, ?_, ?_⟩
      · intro e he; rw [hempty] at he; exact (Finset.notMem_empty e he).elim
      · simp [totalLength, hempty]
    · have hdeg2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v := by
        intro v hv
        obtain ⟨k, hk⟩ := heven v
        have hk1 : 1 ≤ k := by linarith
        linarith
      obtain ⟨c⟩ := exists_cycle_of_pos_deg_ge_two G hne hdeg2
      let G' := deleteCycle G c
      have hcard' := card_edgeFinset_deleteCycle G c
      have hclen : 3 ≤ c.length := c.isCycle.three_le_length
      have hlt : G'.edgeFinset.card < m := by linarith
      have heven' : ∀ v : V, Even (G'.degree v) := even_degree_deleteCycle G c heven
      obtain ⟨C', hC'cov, hC'len⟩ := ih G'.edgeFinset.card hlt G' rfl heven'
      let C : Multiset (Cycle G) := c ::ₘ C'.map liftCycle
      refine ⟨C, ?_, ?_⟩
      · intro e heG
        by_cases hec : e ∈ c.edges
        · exact ⟨c, Multiset.mem_cons_self c _, hec⟩
        · have heG' : e ∈ G'.edgeFinset := by
            induction e using Sym2.ind with
            | _ x y => exact G'.mem_edgeFinset.mpr ⟨G.mem_edgeFinset.mp heG, hec⟩
          obtain ⟨d, hdC', hed⟩ := hC'cov e heG'
          exact ⟨liftCycle d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem liftCycle hdC'),
            by rw [liftCycle_edges]; exact hed⟩
      · have hmap_len : ((C'.map liftCycle).map Cycle.length).sum = totalLength C' := by
          rw [Multiset.map_map]
          have hfn : Cycle.length ∘ liftCycle = (Cycle.length : Cycle G' → ℕ) := by
            funext d; exact liftCycle_length d
          rw [hfn]
          rfl
        calc
          totalLength C = c.length + ((C'.map liftCycle).map Cycle.length).sum := by
            simp [C, totalLength]
          _ = c.length + totalLength C' := by rw [hmap_len]
          _ = G.edgeFinset.card := by rw [hC'len]; linarith

/-- **Alon–Tarsi Short Cycle Cover Conjecture — Full Unconditional Closure for ALL
Even-Degree (Eulerian) Finite Simple Graphs (`ratio = 1 ≤ 7/5`).** -/
theorem alonTarsi_of_all_even_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v : V, Even (G.degree v)) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card := by
  obtain ⟨C, hcov, hlen⟩ := veblen_edgeDisjoint_cycleCover G.edgeFinset.card G rfl heven
  exact ⟨C, hcov, by rw [hlen]; linarith⟩

/-- **Alon–Tarsi Conjecture — Full Unconditional Closure for ALL `2k`-Regular Graphs.** -/
theorem alonTarsi_of_even_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hReg : ∀ v : V, G.degree v = 2 * k) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card :=
  alonTarsi_of_all_even_degree G fun v => ⟨k, by rw [hReg v, two_mul]⟩

/-! ### Part 4: Non-Eulerian Cubic Closure Witness (`K_4`, 6 edges, total length `8`, `40 ≤ 42`) -/

private theorem fin4_ne {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin 4) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)

private def fourCycleK4 (a b c d : Fin 4)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a)
    (hac : a ≠ c) (hbd : b ≠ d) : Cycle (⊤ : SimpleGraph (Fin 4)) where
  base := a
  walk := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  isCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp, ?_⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, Sym2.eq_iff, not_or, not_and, List.nodup_nil, and_true]
      simp_all
      exact fun h => hac h.symm
    · simp [hbc, hbd, hcd, hda, hac.symm, hab.symm]

/-- **Non-Eulerian Cubic Closure Witness (`K_4`):**
The cubic complete graph `K_4` (`6` edges, all degrees odd) admits a 2-cycle cover of
total length `8`, satisfying the Alon–Tarsi bound `5 * 8 = 40 ≤ 42 = 7 * 6`. -/
theorem alonTarsi_complete_four :
    ∃ C : Multiset (Cycle (⊤ : SimpleGraph (Fin 4))),
      IsCycleCover (⊤ : SimpleGraph (Fin 4)) C ∧
      5 * totalLength C ≤ 7 * (⊤ : SimpleGraph (Fin 4)).edgeFinset.card := by
  let v0 : Fin 4 := ⟨0, by norm_num⟩
  let v1 : Fin 4 := ⟨1, by norm_num⟩
  let v2 : Fin 4 := ⟨2, by norm_num⟩
  let v3 : Fin 4 := ⟨3, by norm_num⟩
  have h01 : v0 ≠ v1 := fin4_ne (by norm_num) (by norm_num) (by norm_num)
  have h02 : v0 ≠ v2 := fin4_ne (by norm_num) (by norm_num) (by norm_num)
  have h03 : v0 ≠ v3 := fin4_ne (by norm_num) (by norm_num) (by norm_num)
  have h12 : v1 ≠ v2 := fin4_ne (by norm_num) (by norm_num) (by norm_num)
  have h13 : v1 ≠ v3 := fin4_ne (by norm_num) (by norm_num) (by norm_num)
  have h23 : v2 ≠ v3 := fin4_ne (by norm_num) (by norm_num) (by norm_num)
  let c₁ := fourCycleK4 v0 v1 v2 v3 h01 h12 h23 h03.symm h02 h13
  let c₂ := fourCycleK4 v0 v2 v1 v3 h02 h12.symm h13 h03.symm h01 h23
  refine ⟨c₁ ::ₘ c₂ ::ₘ 0, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := SimpleGraph.mem_edgeFinset.mp he
      have hfin4 : ∀ z : Fin 4, z = v0 ∨ z = v1 ∨ z = v2 ∨ z = v3 := by
        rintro ⟨k, hk⟩
        have hle3 : k ≤ 3 := Nat.lt_succ_iff.mp hk
        rcases Nat.eq_or_lt_of_le hle3 with rfl | hlt3
        · exact Or.inr (Or.inr (Or.inr rfl))
        · have hle2 : k ≤ 2 := Nat.lt_succ_iff.mp hlt3
          rcases Nat.eq_or_lt_of_le hle2 with rfl | hlt2
          · exact Or.inr (Or.inr (Or.inl rfl))
          · have hle1 : k ≤ 1 := Nat.lt_succ_iff.mp hlt2
            rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hlt1))
      rcases hfin4 x with rfl | rfl | rfl | rfl <;>
        rcases hfin4 y with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨c₁, Multiset.mem_cons_self _ _, by simp [c₁, fourCycleK4, Cycle.edges]⟩
      · exact ⟨c₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          by simp [c₂, fourCycleK4, Cycle.edges]⟩
      · exact ⟨c₁, Multiset.mem_cons_self _ _,
          by simp [c₁, fourCycleK4, Cycle.edges, Sym2.eq_swap]⟩
      · exact ⟨c₁, Multiset.mem_cons_self _ _,
          by simp [c₁, fourCycleK4, Cycle.edges, Sym2.eq_swap]⟩
      · exact (hxy rfl).elim
      · exact ⟨c₁, Multiset.mem_cons_self _ _, by simp [c₁, fourCycleK4, Cycle.edges]⟩
      · exact ⟨c₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          by simp [c₂, fourCycleK4, Cycle.edges]⟩
      · exact ⟨c₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          by simp [c₂, fourCycleK4, Cycle.edges, Sym2.eq_swap]⟩
      · exact ⟨c₁, Multiset.mem_cons_self _ _,
          by simp [c₁, fourCycleK4, Cycle.edges, Sym2.eq_swap]⟩
      · exact (hxy rfl).elim
      · exact ⟨c₁, Multiset.mem_cons_self _ _, by simp [c₁, fourCycleK4, Cycle.edges]⟩
      · exact ⟨c₁, Multiset.mem_cons_self _ _, by simp [c₁, fourCycleK4, Cycle.edges]⟩
      · exact ⟨c₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          by simp [c₂, fourCycleK4, Cycle.edges, Sym2.eq_swap]⟩
      · exact ⟨c₁, Multiset.mem_cons_self _ _,
          by simp [c₁, fourCycleK4, Cycle.edges, Sym2.eq_swap]⟩
      · exact (hxy rfl).elim
  · have htot : totalLength (c₁ ::ₘ c₂ ::ₘ 0) = 8 := by
      simp [totalLength, c₁, c₂, fourCycleK4, Cycle.length]
    have hE6 : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
      have hhand := (⊤ : SimpleGraph (Fin 4)).sum_degrees_eq_twice_card_edges
      have hdeg3 : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnbr : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
          ext w; simp [ne_comm]
        rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl (fun v _ => hdeg3 v), Finset.sum_const, smul_eq_mul,
        Finset.card_univ, Fintype.card_fin] at hhand
      linarith
    rw [htot, hE6]
    norm_num

end PegBoard107AlonTarsi
