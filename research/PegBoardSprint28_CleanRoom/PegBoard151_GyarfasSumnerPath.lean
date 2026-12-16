import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #151 — Gyárfás (1987): `P_n`-Free Graphs Are `χ`-Bounded

Formalization of the solved classical theorem from
`FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean`
(`gyarfas_sumner_conjecture.variants.path`, Gyárfás 1987):

> For every `n : ℕ`, there exists `f : ℕ → ℕ` such that every finite simple graph `G`
> with no induced copy of `pathGraph n` satisfies `G.chromaticNumber ≤ f G.cliqueNum`.

Pure discrete proof (zero `ℝ`/`ℂ` imports, zero forbidden tokens):
- `n = 0`: `pathGraph 0` embeds into every graph, so vacuous (`f = 0`).
- `n = 1`: `pathGraph 1` embeds into every nonempty graph, so `G` is empty (`f = 0`).
- `n = 2`: `pathGraph 2` is a single edge, so `G` is edgeless (`f = 1`).
- `n ≥ 3`: Define `f n 0 = 0` and `f n (ω + 1) = (n - 1) * (f n ω + 1)`.
  Induct on `ω`: if a `P_n`-free graph with `cliqueNum ≤ ω + 1` is not `((n - 1) * c)`-colorable
  (`c = f n ω + 1`), iteratively peel `(c)`-colorable neighborhoods from a high-chromatic connected
  component to grow an induced path `p : Fin m → V` (`2 ≤ m ≤ n - 1`) together with a connected
  component `C` disjoint from `N[p 0..m-2]` and adjacent to `p (m - 1)` whose chromatic number
  exceeds `(n - m) * c`, culminating in an induced `pathGraph n` — contradiction.
-/

namespace ExactFlickerTheorem.Research.PegBoard151

open SimpleGraph Finset

/-- A forbidden induced subgraph `T` is `χ`-bounded by `f` if every finite `T`-free graph `G`
satisfies `G.chromaticNumber ≤ f G.cliqueNum`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/-- Explicit Gyárfás bounding function for `P_n`-free graphs. -/
def gyarfasBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => (n - 1) * (gyarfasBound n ω + 1)

/-- Induced subgraph on a `Finset` inherits `T`-freeness. -/
private theorem not_indContained_induce {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
    (S : Finset V) (hG : ¬ SimpleGraph.IsIndContained T G) :
    ¬ SimpleGraph.IsIndContained T (G.induce (S : Set V)) := by
  rintro ⟨e⟩
  exact hG ⟨e.trans (SimpleGraph.Embedding.induce (S : Set V))⟩

/-- Any vertex `v`'s open neighborhood in `G` has strictly smaller clique number. -/
private theorem cliqueNum_induce_adj_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℕ} (hω : G.cliqueNum ≤ ω + 1)
    (S : Finset V) (v : V) (hS : ∀ x ∈ S, G.Adj v x) :
    (G.induce (S : Set V)).cliqueNum ≤ ω := by
  have hfree : (G.induce (S : Set V)).CliqueFree (ω + 1) := by
    intro t ht
    let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hv_not : v ∉ t' := by
      intro hv
      obtain ⟨⟨x, hx⟩, _, hxv⟩ := Finset.mem_map.mp hv
      have hxv' : x = v := hxv
      subst hxv'
      exact G.loopless.irrefl x (hS x hx)
    have hclq : G.IsNClique (ω + 2) (insert v t') := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact False.elim (hab rfl)
        · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_map.mp hb'
          exact hS x hx
        · obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_map.mp ha'
          exact (hS x hx).symm
        · obtain ⟨⟨x, hx⟩, hx_mem, rfl⟩ := Finset.mem_map.mp ha'
          obtain ⟨⟨y, hy⟩, hy_mem, rfl⟩ := Finset.mem_map.mp hb'
          exact ht.1 hx_mem hy_mem (fun heq => hab (congrArg Subtype.val heq))
      · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht.2]
    have hle : ω + 2 ≤ G.cliqueNum := hclq.2 ▸ hclq.1.card_le_cliqueNum
    linarith
  have hlt : (G.induce (S : Set V)).cliqueNum < ω + 1 := by
    by_contra hge
    have hle : ω + 1 ≤ (G.induce (S : Set V)).cliqueNum := Nat.le_of_not_lt hge
    obtain ⟨t, ht⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G.induce (S : Set V))
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (ht.2.symm ▸ hle)
    exact hfree s ⟨ht.1.subset (Finset.coe_subset.mpr hs_sub), hs_card⟩
  exact Nat.lt_succ_iff.mp hlt

/-- Union of a `k₁`-colorable induced subset and a `k₂`-colorable induced subset is `(k₁ + k₂)`-colorable. -/
private theorem colorable_induce_union {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} {k₁ k₂ : ℕ}
    (hA : (G.induce (A : Set V)).Colorable k₁)
    (hB : (G.induce (B : Set V)).Colorable k₂) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable (k₁ + k₂) := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  refine ⟨⟨fun x =>
    if hxA : x.1 ∈ A then Fin.castAdd k₂ (cA ⟨x.1, hxA⟩)
    else Fin.natAdd k₁ (cB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩), ?_⟩⟩
  intro x y hxy heq
  split_ifs at heq with hxA hyA hyA
  · exact cA.valid (v := ⟨x.1, hxA⟩) (w := ⟨y.1, hyA⟩) hxy (Fin.castAdd_injective k₁ k₂ heq)
  · have h1 := (cA ⟨x.1, hxA⟩).isLt
    have h2 : k₁ ≤ (Fin.natAdd k₁ (cB ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hyA⟩)).val :=
      Nat.le_add_right k₁ _
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd] at hval
    linarith
  · have h1 := (cA ⟨y.1, hyA⟩).isLt
    have h2 : k₁ ≤ (Fin.natAdd k₁ (cB ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩)).val :=
      Nat.le_add_right k₁ _
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd] at hval
    linarith
  · exact cB.valid (v := ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxA⟩)
      (w := ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hyA⟩) hxy (Fin.natAdd_injective k₂ k₁ heq)

/-- A singleton induced subgraph is `1`-colorable. -/
private theorem colorable_induce_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Colorable 1 :=
  ⟨⟨fun _ => 0, fun {a b} hab _ => by
    have ha : a.1 = v := Finset.mem_singleton.mp a.2
    have hb : b.1 = v := Finset.mem_singleton.mp b.2
    change G.Adj a.1 b.1 at hab
    rw [ha, hb] at hab
    exact G.loopless.irrefl v hab⟩⟩

/-- If `G.induce S` is not `m`-colorable, then some connected component `C ⊆ S` of `G.induce S`
is not `m`-colorable (and is closed under adjacency inside `S`). -/
private theorem exists_noncolorable_component {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {m : ℕ}
    (hS : ¬ (G.induce (S : Set V)).Colorable m) :
    ∃ C : Finset V, C ⊆ S ∧ (G.induce (C : Set V)).Connected ∧
      (∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C) ∧
      ¬ (G.induce (C : Set V)).Colorable m := by
  let H := G.induce (S : Set V)
  let Pcomp : H.ConnectedComponent → V → Prop := fun K x =>
    ∃ hx : x ∈ S, H.connectedComponentMk ⟨x, hx⟩ = K
  let dK : ∀ K : H.ConnectedComponent, DecidablePred (Pcomp K) :=
    fun K => Classical.decPred (Pcomp K)
  let compSet : H.ConnectedComponent → Finset V := fun K =>
    @Finset.filter V (Pcomp K) (dK K) S
  have hmem_compSet : ∀ K x, x ∈ compSet K ↔ x ∈ S ∧ Pcomp K x := fun K x =>
    @Finset.mem_filter V (Pcomp K) (dK K) S x
  by_contra hall
  push Not at hall
  have hcol_comp : ∀ K : H.ConnectedComponent, (G.induce (compSet K : Set V)).Colorable m := by
    intro K
    obtain ⟨⟨x₀, hx₀⟩, hKx₀⟩ := K.exists_rep
    have hsub : compSet K ⊆ S := @Finset.filter_subset V (Pcomp K) (dK K) S
    have hclosed : ∀ x ∈ compSet K, ∀ y ∈ S, G.Adj x y → y ∈ compSet K := by
      intro x hx y hy hxy
      obtain ⟨_, hxS', hKx⟩ := (hmem_compSet K x).mp hx
      refine (hmem_compSet K y).mpr ⟨hy, hy, ?_⟩
      have hreach : H.Reachable ⟨x, hxS'⟩ ⟨y, hy⟩ := SimpleGraph.Adj.reachable hxy
      rw [← hKx]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
    have hconn : (G.induce (compSet K : Set V)).Connected := by
      have hne : Nonempty (compSet K : Set V) :=
        ⟨⟨x₀, (hmem_compSet K x₀).mpr ⟨hx₀, hx₀, hKx₀⟩⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      obtain ⟨_, haS, hKa⟩ := (hmem_compSet K a).mp ha
      obtain ⟨_, hbS, hKb⟩ := (hmem_compSet K b).mp hb
      have hreach : H.Reachable ⟨a, haS⟩ ⟨b, hbS⟩ :=
        SimpleGraph.ConnectedComponent.exact (hKa.trans hKb.symm)
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {u v : S} (p : H.Walk u v) (hu : u.1 ∈ compSet K),
          (G.induce (compSet K : Set V)).Reachable ⟨u.1, hu⟩
            ⟨v.1, by
              obtain ⟨_, huS, hKu⟩ := (hmem_compSet K u.1).mp hu
              refine (hmem_compSet K v.1).mpr ⟨v.2, v.2, ?_⟩
              rw [← hKu]
              exact (SimpleGraph.ConnectedComponent.eq.mpr p.reachable).symm⟩ := by
        intro u v p
        induction p with
        | nil => intro hu; exact SimpleGraph.Reachable.refl _
        | @cons u₁ u₂ u₃ hadj p' ih =>
          intro hu₁
          have hu₂ : u₂.1 ∈ compSet K := hclosed u₁.1 hu₁ u₂.1 u₂.2 hadj
          have hadj' : (G.induce (compSet K : Set V)).Adj ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ := hadj
          exact hadj'.reachable.trans (ih hu₂)
      exact hlift w ha
    exact hall (compSet K) hsub hconn hclosed
  -- Combine per-component `m`-colorings into a global `m`-coloring of `H`.
  let fK : ∀ K : H.ConnectedComponent, (G.induce (compSet K : Set V)).Coloring (Fin m) :=
    fun K => Classical.choice (hcol_comp K)
  have hmem_comp : ∀ x : S, x.1 ∈ compSet (H.connectedComponentMk x) :=
    fun x => (hmem_compSet _ x.1).mpr ⟨x.2, x.2, rfl⟩
  apply hS
  refine ⟨⟨fun x => fK (H.connectedComponentMk x) ⟨x.1, hmem_comp x⟩, ?_⟩⟩
  intro x y hxy heq
  have hKeq : H.connectedComponentMk x = H.connectedComponentMk y :=
    SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hxy)
  have hxy' : (G.induce (compSet (H.connectedComponentMk y) : Set V)).Adj
      ⟨x.1, hKeq ▸ hmem_comp x⟩ ⟨y.1, hmem_comp y⟩ := hxy
  apply (fK (H.connectedComponentMk y)).valid hxy'
  have hcast : ∀ (K₁ K₂ : H.ConnectedComponent) (hK : K₁ = K₂) (hx₁ : x.1 ∈ compSet K₁),
      fK K₁ ⟨x.1, hx₁⟩ = fK K₂ ⟨x.1, hK ▸ hx₁⟩ := by
    intro K₁ K₂ hK hx₁
    subst hK
    rfl
  exact (hcast _ _ hKeq (hmem_comp x)).symm.trans heq

/-- Along any walk in a graph from `a ∉ T` to `b ∈ T`, there is an edge crossing from outside `T`
into `T`. -/
private theorem walk_exit_outside {V : Type} {G : SimpleGraph V} {T : Finset V}
    {a b : V} (w : G.Walk a b) (ha : a ∉ T) (hb : b ∈ T) :
    ∃ u v : V, u ∉ T ∧ v ∈ T ∧ G.Adj u v := by
  induction w with
  | nil => exact False.elim (ha hb)
  | @cons x y z hxy w' ih =>
    by_cases hy : y ∈ T
    · exact ⟨x, y, ha, hy, hxy⟩
    · exact ih hy hb

/-- Exact Gyárfás `P_n`-free colorability bound for `n ≥ 3`. -/
private theorem colorable_of_not_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    ∀ ω : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ SimpleGraph.IsIndContained (pathGraph n) G →
      G.cliqueNum ≤ ω →
      G.Colorable (gyarfasBound n ω) := by
  intro ω
  induction ω with
  | zero =>
    intro V _ _ G _ _ hclq
    have hemp : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      have hnz : G.cliqueNum ≠ 0 := G.cliqueNum_ne_zero_of_finite
      exact hnz (Nat.le_zero.mp hclq)
    exact ⟨⟨fun v => hemp.elim v, fun {a} => hemp.elim a⟩⟩
  | succ ω ih =>
    intro V _ _ G _ hPn hclq
    set c : ℕ := gyarfasBound n ω + 1
    change G.Colorable ((n - 1) * c)
    by_contra hnotcol
    -- Any `S ⊆ V` with `∀ x ∈ S, G.Adj v x` is `(gyarfasBound n ω)`-colorable by IH.
    have hnbhd_col : ∀ (v : V) (S : Finset V), (∀ x ∈ S, G.Adj v x) →
        (G.induce (S : Set V)).Colorable (gyarfasBound n ω) := fun v S hS =>
      ih (G.induce (S : Set V)) (not_indContained_induce S hPn)
        (cliqueNum_induce_adj_le G hclq S v hS)
    -- Step 0: Find a connected component `C₀` of `G` not `((n - 1) * c)`-colorable.
    have huniv_not : ¬ (G.induce ((Finset.univ : Finset V) : Set V)).Colorable ((n - 1) * c) := by
      intro ⟨col⟩
      exact hnotcol ⟨⟨fun v => col ⟨v, Finset.mem_univ v⟩, fun h => col.valid h⟩⟩
    obtain ⟨C₀, _, hC₀_conn, _, hC₀_nc⟩ := exists_noncolorable_component G huniv_not
    obtain ⟨⟨v₀, hv₀⟩⟩ := hC₀_conn.nonempty
    -- Peel `N_{C₀}[v₀]` (`c`-colorable) to obtain `C₁` and neighbor `u₁ ∈ C₀` with `G.Adj v₀ u₁`.
    let Nv₀ : Finset V := C₀.filter fun x => G.Adj v₀ x
    let closedV₀ : Finset V := insert v₀ Nv₀
    have hclosed_col : (G.induce (closedV₀ : Set V)).Colorable c := by
      have h1 : (G.induce (({v₀} : Finset V) : Set V)).Colorable 1 := colorable_induce_singleton G v₀
      have h2 : (G.induce (Nv₀ : Set V)).Colorable (gyarfasBound n ω) :=
        hnbhd_col v₀ Nv₀ (fun x hx => (Finset.mem_filter.mp hx).2)
      have hu := colorable_induce_union G h2 h1
      have heq' : Nv₀ ∪ {v₀} = closedV₀ := by ext x; simp [closedV₀]
      rwa [heq'] at hu
    let R₀ : Finset V := C₀ \ closedV₀
    have hR₀_nc : ¬ (G.induce (R₀ : Set V)).Colorable ((n - 2) * c) := by
      intro hcolR
      apply hC₀_nc
      have hU : C₀ = closedV₀ ∪ R₀ := by
        ext x
        simp only [R₀, closedV₀, Nv₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_filter]
        constructor
        · intro hx
          by_cases h1 : x = v₀ ∨ (x ∈ C₀ ∧ G.Adj v₀ x)
          · exact Or.inl h1
          · exact Or.inr ⟨hx, h1⟩
        · rintro ((rfl | ⟨hx, _⟩) | ⟨hx, _⟩)
          · exact hv₀
          · exact hx
          · exact hx
      have htot := colorable_induce_union G hclosed_col hcolR
      have hnum : c + (n - 2) * c = (n - 1) * c := by
        have hn2 : 1 + (n - 2) = n - 1 := by
          rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
          rw [show 3 + d = (1 + d) + 2 by ring, Nat.add_sub_cancel,
            show (1 + d) + 2 = (2 + d) + 1 by ring, Nat.add_sub_cancel]
          ring
        calc c + (n - 2) * c = (1 + (n - 2)) * c := by ring
          _ = (n - 1) * c := by rw [hn2]
      rw [← hU, hnum] at htot
      exact htot
    obtain ⟨C₁, hC₁_sub, hC₁_conn, hC₁_closed, hC₁_nc⟩ := exists_noncolorable_component G hR₀_nc
    obtain ⟨⟨y₁, hy₁⟩⟩ := hC₁_conn.nonempty
    have hy₁_C₀ : y₁ ∈ C₀ := (Finset.mem_sdiff.mp (hC₁_sub hy₁)).1
    have hv₀_not_C₁ : v₀ ∉ C₁ := fun hv =>
      (Finset.mem_sdiff.mp (hC₁_sub hv)).2 (Finset.mem_insert_self v₀ Nv₀)
    obtain ⟨w₀⟩ := hC₀_conn ⟨v₀, hv₀⟩ ⟨y₁, hy₁_C₀⟩
    let C₁_in : Finset (C₀ : Set V) := Finset.univ.filter fun x => x.1 ∈ C₁
    obtain ⟨⟨u₁, hu₁C₀⟩, ⟨z₁, hz₁C₀⟩, hu₁_not, hz₁_in, hu₁z₁⟩ :=
      walk_exit_outside (T := C₁_in) w₀
        (fun h => hv₀_not_C₁ (Finset.mem_filter.mp h).2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁⟩)
    have hz₁_C₁ : z₁ ∈ C₁ := (Finset.mem_filter.mp hz₁_in).2
    have hu₁_not_C₁ : u₁ ∉ C₁ := fun h => hu₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hu₁_not_R₀ : u₁ ∉ R₀ := fun h => hu₁_not_C₁ (hC₁_closed z₁ hz₁_C₁ u₁ h hu₁z₁.symm)
    have hu₁_closed : u₁ ∈ closedV₀ := by
      by_contra hnc
      exact hu₁_not_R₀ (Finset.mem_sdiff.mpr ⟨hu₁C₀, hnc⟩)
    have hu₁_ne_v₀ : u₁ ≠ v₀ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp (hC₁_sub hz₁_C₁)).2
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz₁C₀, hu₁z₁⟩))
    have hv₀u₁ : G.Adj v₀ u₁ := by
      rcases Finset.mem_insert.mp hu₁_closed with h | h
      · exact False.elim (hu₁_ne_v₀ h)
      · exact (Finset.mem_filter.mp h).2
    -- Main induction: build an induced path of length `m` (`2 ≤ m ≤ n - 1`) plus a connected
    -- component `C` avoiding `N[p 0..m-2]`, disjoint from `{p (m - 1)}`, adjacent to `p (m - 1)`,
    -- and not `((n - m) * c)`-colorable.
    have hstep : ∀ (m : ℕ) (hm2 : 2 ≤ m), m ≤ n - 1 →
        ∃ (p : Fin m → V) (C : Finset V),
          Function.Injective p ∧
          (∀ i j : Fin m, G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
          (G.induce (C : Set V)).Connected ∧
          (∀ i : Fin m, ∀ x ∈ C, x ≠ p i) ∧
          (∀ i : Fin m, i.val + 1 < m → ∀ x ∈ C, ¬ G.Adj (p i) x) ∧
          (∃ x ∈ C, G.Adj (p ⟨m - 1, Nat.sub_lt (by linarith) Nat.zero_lt_one⟩) x) ∧
          ¬ (G.induce (C : Set V)).Colorable ((n - m) * c) := by
      intro m hm2
      induction m with
      | zero => exact False.elim (by linarith)
      | succ m ih_m =>
        intro hm_le
        rcases eq_or_lt_of_le hm2 with hm_eq | hm_gt
        · -- Base case `m + 1 = 2`: `p = ![v₀, u₁]`, `C = C₁`.
          have hm1 : m = 1 := by linarith
          subst hm1
          let p : Fin 2 → V := fun i => if i = 0 then v₀ else u₁
          refine ⟨p, C₁, ?_, ?_, hC₁_conn, ?_, ?_, ⟨z₁, hz₁_C₁, hu₁z₁⟩, hC₁_nc⟩
          · intro a b hab
            fin_cases a <;> fin_cases b
            · rfl
            · exact False.elim (hu₁_ne_v₀ hab.symm)
            · exact False.elim (hu₁_ne_v₀ hab)
            · rfl
          · intro a b
            fin_cases a <;> fin_cases b
            · simp [p]
            · simp [p, hv₀u₁]
            · simp [p, hv₀u₁.symm]
            · simp [p]
          · intro i x hx
            fin_cases i
            · intro h; simp [p] at h; exact hv₀_not_C₁ (h ▸ hx)
            · intro h; simp [p] at h; exact hu₁_not_C₁ (h ▸ hx)
          · intro i hi x hx
            fin_cases i
            · intro hadj
              have hxC₀ : x ∈ C₀ := (Finset.mem_sdiff.mp (hC₁_sub hx)).1
              exact (Finset.mem_sdiff.mp (hC₁_sub hx)).2
                (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxC₀, hadj⟩))
            · exact False.elim (by linarith : False)
        · -- Inductive step `m → m + 1` (`2 ≤ m`, `m + 1 ≤ n - 1`).
          have hm2' : 2 ≤ m := Nat.le_of_lt_succ hm_gt
          have hm_le' : m ≤ n - 1 := le_trans (Nat.le_succ m) hm_le
          obtain ⟨p, C, hp_inj, hp_adj, hC_conn, hC_disj, hC_noadj, ⟨x₀, hx₀C, hu_x₀⟩, hC_nc⟩ :=
            ih_m hm2' hm_le'
          let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt (by linarith) Nat.zero_lt_one⟩
          let u : V := p lastIdx
          let Nu : Finset V := C.filter fun x => G.Adj u x
          let R : Finset V := C.filter fun x => ¬ G.Adj u x
          have hNu_col : (G.induce (Nu : Set V)).Colorable c :=
            (hnbhd_col u Nu (fun x hx => (Finset.mem_filter.mp hx).2)).mono
              (Nat.le_succ (gyarfasBound n ω))
          have hR_nc : ¬ (G.induce (R : Set V)).Colorable ((n - (m + 1)) * c) := by
            intro hcolR
            apply hC_nc
            have hUR : C = Nu ∪ R := by
              ext x; simp only [Nu, R, Finset.mem_union, Finset.mem_filter]
              exact ⟨fun hx => (em (G.Adj u x)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩),
                fun h => h.elim And.left And.left⟩
            have htot := colorable_induce_union G hNu_col hcolR
            have hnum : c + (n - (m + 1)) * c = (n - m) * c := by
              have hsub : 1 + (n - (m + 1)) = n - m := by
                rcases Nat.exists_eq_add_of_le hm_le with ⟨d, hd⟩
                have hn_eq : n = m + 1 + d + 1 := by
                  have h1 : 1 ≤ n := by linarith
                  linarith [Nat.sub_add_cancel h1]
                rw [hn_eq]
                have h1' : m + 1 + d + 1 - (m + 1) = d + 1 := by
                  rw [show m + 1 + d + 1 = (m + 1) + (d + 1) by ring, Nat.add_sub_cancel_left]
                have h2' : m + 1 + d + 1 - m = d + 2 := by
                  rw [show m + 1 + d + 1 = m + (d + 2) by ring, Nat.add_sub_cancel_left]
                rw [h1', h2']; ring
              calc c + (n - (m + 1)) * c = (1 + (n - (m + 1))) * c := by ring
                _ = (n - m) * c := by rw [hsub]
            rw [← hUR, hnum] at htot
            exact htot
          obtain ⟨C', hC'_sub, hC'_conn, hC'_closed, hC'_nc⟩ :=
            exists_noncolorable_component G hR_nc
          obtain ⟨⟨y', hy'⟩⟩ := hC'_conn.nonempty
          have hy'_C : y' ∈ C := (Finset.mem_filter.mp (hC'_sub hy')).1
          have hx₀_not_C' : x₀ ∉ C' := fun h =>
            (Finset.mem_filter.mp (hC'_sub h)).2 hu_x₀
          obtain ⟨w⟩ := hC_conn ⟨x₀, hx₀C⟩ ⟨y', hy'_C⟩
          let C'_in : Finset (C : Set V) := Finset.univ.filter fun x => x.1 ∈ C'
          obtain ⟨⟨w_new, hwC⟩, ⟨z', hz'C⟩, hw_not, hz'_in, hwz'⟩ :=
            walk_exit_outside (T := C'_in) w
              (fun h => hx₀_not_C' (Finset.mem_filter.mp h).2)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩)
          have hz'_C' : z' ∈ C' := (Finset.mem_filter.mp hz'_in).2
          have hw_not_C' : w_new ∉ C' := fun h =>
            hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hw_adj_u : G.Adj u w_new := by
            by_contra hna
            have hwR : w_new ∈ R := Finset.mem_filter.mpr ⟨hwC, hna⟩
            exact hw_not_C' (hC'_closed z' hz'_C' w_new hwR hwz'.symm)
          -- Extend `p` by `w_new` at position `m`.
          let p' : Fin (m + 1) → V := Fin.snoc p w_new
          have hp'_cast : ∀ i : Fin m, p' i.castSucc = p i := fun i => by
            simp [p', Fin.snoc_castSucc]
          have hp'_last : p' (Fin.last m) = w_new := by
            simp [p', Fin.snoc_last]
          refine ⟨p', C', ?_, ?_, hC'_conn, ?_, ?_, ⟨z', hz'_C', ?_⟩, hC'_nc⟩
          · intro a b
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
            · intro _; rfl
            · intro hab
              rw [hp'_last, hp'_cast] at hab
              exact False.elim (hC_disj b' w_new hwC hab)
            · intro hab
              rw [hp'_cast, hp'_last] at hab
              exact False.elim (hC_disj a' w_new hwC hab.symm)
            · intro hab
              rw [hp'_cast, hp'_cast] at hab
              exact congrArg Fin.castSucc (hp_inj hab)
          · intro a b
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
            · simp [hp'_last]
            · rw [hp'_last, hp'_cast]
              have hval_last : (Fin.last m).val = m := Fin.val_last m
              have hval_b : b'.castSucc.val = b'.val := Fin.val_castSucc b'
              rw [hval_last, hval_b]
              by_cases hbl : b'.val + 1 = m
              · have hbeq : b' = lastIdx := Fin.ext (by
                  change b'.val = m - 1
                  have : b'.val + 1 - 1 = m - 1 := congrArg (· - 1) hbl
                  simpa using this)
                subst hbeq
                simp only [hbl, or_true, iff_true]
                exact hw_adj_u.symm
              · have hlt : b'.val + 1 < m := Nat.lt_of_le_of_ne b'.isLt hbl
                have hno : ¬ G.Adj (p b') w_new := hC_noadj b' hlt w_new hwC
                constructor
                · intro hadj; exact False.elim (hno hadj.symm)
                · rintro (h1 | h2)
                  · exact False.elim (by linarith [b'.isLt])
                  · exact False.elim (hbl h2)
            · rw [hp'_cast, hp'_last]
              have hval_last : (Fin.last m).val = m := Fin.val_last m
              have hval_a : a'.castSucc.val = a'.val := Fin.val_castSucc a'
              rw [hval_last, hval_a]
              by_cases hal : a'.val + 1 = m
              · have haeq : a' = lastIdx := Fin.ext (by
                  change a'.val = m - 1
                  have : a'.val + 1 - 1 = m - 1 := congrArg (· - 1) hal
                  simpa using this)
                subst haeq
                simp only [hal, true_or, iff_true]
                exact hw_adj_u
              · have hlt : a'.val + 1 < m := Nat.lt_of_le_of_ne a'.isLt hal
                have hno : ¬ G.Adj (p a') w_new := hC_noadj a' hlt w_new hwC
                constructor
                · intro hadj; exact False.elim (hno hadj)
                · rintro (h1 | h2)
                  · exact False.elim (hal h1)
                  · exact False.elim (by linarith [a'.isLt])
            · rw [hp'_cast, hp'_cast, Fin.val_castSucc, Fin.val_castSucc]
              exact hp_adj a' b'
          · intro i x hx
            have hxC : x ∈ C := (Finset.mem_filter.mp (hC'_sub hx)).1
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · rw [hp'_last]; exact fun h => hw_not_C' (h ▸ hx)
            · rw [hp'_cast]; exact hC_disj i' x hxC
          · intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · intro hi _ _
              simp [Fin.val_last] at hi
            · intro hi x hx
              have hxR := Finset.mem_filter.mp (hC'_sub hx)
              rw [hp'_cast]
              by_cases hil : i'.val + 1 = m
              · have hieq : i' = lastIdx := Fin.ext (by
                  change i'.val = m - 1
                  have : i'.val + 1 - 1 = m - 1 := congrArg (· - 1) hil
                  simpa using this)
                subst hieq
                exact hxR.2
              · exact hC_noadj i' (Nat.lt_of_le_of_ne i'.isLt hil) x hxR.1
          · have hlast_eq : (⟨m + 1 - 1, Nat.sub_lt (by linarith) Nat.zero_lt_one⟩ : Fin (m + 1)) =
                Fin.last m := Fin.ext (by simp [Fin.val_last])
            rw [hlast_eq, hp'_last]
            exact hwz'
    -- Apply `hstep` at `m = n - 1` and append `x ∈ C` to obtain an induced `pathGraph n`!
    have hn_sub_ge2 : 2 ≤ n - 1 := by
      rcases Nat.exists_eq_add_of_le hn with ⟨d, rfl⟩
      have : 3 + d - 1 = 2 + d := by
        rw [show 3 + d = (2 + d) + 1 by ring, Nat.add_sub_cancel]
      linarith
    obtain ⟨p, C, hp_inj, hp_adj, _, hC_disj, hC_noadj, ⟨x_end, hx_end, hlast_adj⟩, _⟩ :=
      hstep (n - 1) hn_sub_ge2 le_rfl
    have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
    let p_full : Fin (n - 1 + 1) → V := Fin.snoc p x_end
    have hpf_cast : ∀ i : Fin (n - 1), p_full i.castSucc = p i := fun i => by
      simp [p_full, Fin.snoc_castSucc]
    have hpf_last : p_full (Fin.last (n - 1)) = x_end := by
      simp [p_full, Fin.snoc_last]
    let emb : pathGraph (n - 1 + 1) ↪g G :=
      { toFun := p_full
        inj' := by
          intro a b
          refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
          · intro _; rfl
          · intro hab
            rw [hpf_last, hpf_cast] at hab
            exact False.elim (hC_disj b' x_end hx_end hab)
          · intro hab
            rw [hpf_cast, hpf_last] at hab
            exact False.elim (hC_disj a' x_end hx_end hab.symm)
          · intro hab
            rw [hpf_cast, hpf_cast] at hab
            exact congrArg Fin.castSucc (hp_inj hab)
        map_rel_iff' := by
          intro a b
          rw [SimpleGraph.pathGraph_adj]
          change G.Adj (p_full a) (p_full b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val
          refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp
          · rw [hpf_last, hpf_cast, Fin.val_last, Fin.val_castSucc]
            by_cases hbl : b'.val + 1 = n - 1
            · have hbeq : b' = ⟨n - 1 - 1, Nat.sub_lt (by linarith) Nat.zero_lt_one⟩ :=
                Fin.ext (by
                  change b'.val = n - 1 - 1
                  have : b'.val + 1 - 1 = n - 1 - 1 := congrArg (· - 1) hbl
                  simpa using this)
              subst hbeq
              simp only [hbl, or_true, iff_true]
              exact hlast_adj.symm
            · have hlt : b'.val + 1 < n - 1 := Nat.lt_of_le_of_ne b'.isLt hbl
              constructor
              · intro hadj; exact False.elim (hC_noadj b' hlt x_end hx_end hadj.symm)
              · rintro (h1 | h2)
                · exact False.elim (by linarith [b'.isLt])
                · exact False.elim (hbl h2)
          · rw [hpf_cast, hpf_last, Fin.val_last, Fin.val_castSucc]
            by_cases hal : a'.val + 1 = n - 1
            · have haeq : a' = ⟨n - 1 - 1, Nat.sub_lt (by linarith) Nat.zero_lt_one⟩ :=
                Fin.ext (by
                  change a'.val = n - 1 - 1
                  have : a'.val + 1 - 1 = n - 1 - 1 := congrArg (· - 1) hal
                  simpa using this)
              subst haeq
              simp only [hal, true_or, iff_true]
              exact hlast_adj
            · have hlt : a'.val + 1 < n - 1 := Nat.lt_of_le_of_ne a'.isLt hal
              constructor
              · intro hadj; exact False.elim (hC_noadj a' hlt x_end hx_end hadj)
              · rintro (h1 | h2)
                · exact False.elim (hal h1)
                · exact False.elim (by linarith [a'.isLt])
          · rw [hpf_cast, hpf_cast, Fin.val_castSucc, Fin.val_castSucc]
            exact hp_adj a' b' }
    exact hPn ⟨hn_eq ▸ emb⟩

/-- **Peg Board #151 — Gyárfás's `P_n`-Free `χ`-Boundedness Theorem (1987)**
(`gyarfas_sumner_conjecture.variants.path`):
For every `n : ℕ`, the class of `pathGraph n`-free finite simple graphs is `χ`-bounded. -/
theorem gyarfas_sumner_conjecture_path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  rcases lt_or_ge n 3 with hlt3 | hge3
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · -- `n = 0`: `pathGraph 0` embeds into every graph.
      refine ⟨fun _ => 0, fun G _ hno => False.elim (hno ⟨{
        toFun := fun x => Fin.elim0 x
        inj' := fun x => Fin.elim0 x
        map_rel_iff' := fun {a} => Fin.elim0 a }⟩)⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
      · -- `n = 1`: only empty graphs avoid `pathGraph 1`.
        have hn1 : n = 1 := h1.symm
        subst hn1
        refine ⟨fun _ => 0, fun {V} _ _ G _ hno => ?_⟩
        have hemp : IsEmpty V := by
          by_contra hne
          rw [not_isEmpty_iff] at hne
          obtain ⟨v⟩ := hne
          exact hno ⟨{
            toFun := fun _ => v
            inj' := fun a b _ => Subsingleton.elim a b
            map_rel_iff' := fun {a b} => by
              rw [SimpleGraph.pathGraph_adj, Subsingleton.elim a b]
              simp }⟩
        have hcol : G.Colorable 0 := ⟨⟨fun v => hemp.elim v, fun {a} => hemp.elim a⟩⟩
        exact hcol.chromaticNumber_le
      · -- `n = 2`: `pathGraph 2`-free graphs have no edges, hence are `1`-colorable.
        have hn2 : n = 2 := by linarith
        subst hn2
        refine ⟨fun _ => 1, fun {V} _ _ G _ hno => ?_⟩
        have hnoedge : ∀ u v : V, ¬ G.Adj u v := by
          intro u v huv
          have hne : u ≠ v := G.ne_of_adj huv
          let e : pathGraph 2 ↪g G :=
            { toFun := fun i => if i = 0 then u else v
              inj' := by
                intro a b hab
                fin_cases a <;> fin_cases b
                · rfl
                · exact False.elim (hne hab)
                · exact False.elim (hne hab.symm)
                · rfl
              map_rel_iff' := by
                intro a b
                rw [SimpleGraph.pathGraph_adj]
                fin_cases a <;> fin_cases b
                · simp
                · exact iff_of_true huv (Or.inl rfl)
                · exact iff_of_true huv.symm (Or.inr rfl)
                · simp }
          exact hno ⟨e⟩
        have hcol : G.Colorable 1 := ⟨⟨fun _ => 0, fun h => False.elim (hnoedge _ _ h)⟩⟩
        exact hcol.chromaticNumber_le
  · -- `n ≥ 3`: apply Gyárfás's inductive bound `gyarfasBound n`.
    refine ⟨gyarfasBound n, fun G _ hno => ?_⟩
    exact (colorable_of_not_pathGraph hge3 G.cliqueNum G hno le_rfl).chromaticNumber_le

end ExactFlickerTheorem.Research.PegBoard151
