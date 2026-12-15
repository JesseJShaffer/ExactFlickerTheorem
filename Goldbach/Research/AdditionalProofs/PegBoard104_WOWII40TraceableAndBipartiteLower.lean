import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PegBoard #104 — Universal Bipartite Forest Floor, Traceable/Tree Closures, and `K_{a,a}` Sharpness for WOWII #40

Addresses the genuinely **OPEN** `FormalConjectures` problem
`WrittenOnTheWallII.GraphConjecture40.conjecture40` (DeLaViña, *Written on the Wall II*):
for every nontrivial connected finite graph `G`,
`⌈(p(G) + b(G) + 1) / 2⌉ ≤ f(G)`,
which for integer invariants `p(G), b(G), f(G) : ℕ` is equivalent to
`p(G) + b(G) + 1 ≤ 2 * f(G)`,
where `p(G)` is the path cover number, `b(G)` is the largest induced bipartite
subgraph size, and `f(G)` is the largest induced forest size.

## Main Unconditional Results (Pure `ℕ` / `Finset`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Star-Over-Independent Acyclicity (`isAcyclic_induce_insert_of_isIndepSet`):**
   Adding any single vertex `y` to any independent set `A` yields an induced forest.
2. **Universal Bipartite Forest Floor (`two_mul_forest_ge_bipartite_add_two`):**
   Every nontrivial connected finite graph `G` (`1 < Fintype.card α`) satisfies
   `largestInducedBipartiteSubgraphSize G + 2 ≤ 2 * largestInducedForestSize G`.
3. **Universal Path-Cover Upper Bound (`pathCoverNumber_le_card_sub_one`):**
   Every nontrivial connected finite graph `G` satisfies
   `pathCoverNumber G + 1 ≤ Fintype.card α`.
4. **Full Unconditional Closure of WOWII #40 for ALL Traceable Graphs (`wowii40_of_traceable`):**
   Whenever `G` is nontrivial connected with `pathCoverNumber G ≤ 1` (in particular
   every graph admitting a Hamiltonian path or Hamiltonian cycle),
   `pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ≤ 2 * largestInducedForestSize G`.
5. **Full Unconditional Closure of WOWII #40 for ALL Trees (`wowii40_of_isAcyclic`):**
   Every nontrivial finite tree satisfies
   `pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ≤ 2 * largestInducedForestSize G`.
6. **Infinite Exact Sharpness Family (`wowii40_sharpness_completeBipartite`):**
   For every `a ≥ 1`, the complete bipartite graph `K_{a, a}` on `Fin a ⊕ Fin a` is
   connected and satisfies `b(K_{a, a}) = 2 * a`, `p(K_{a, a}) = 1`, `f(K_{a, a}) = a + 1`,
   attaining **exact equality** `p + b + 1 = 2 * f`.

## Honest Scope Note
WOWII Conjecture 40 remains **OPEN** for general non-traceable cyclic graphs with `p(G) ≥ 2`.
-/

namespace PegBoard104WOWII40

open SimpleGraph

/-! ### Verbatim Definitions Matching `FormalConjecturesForMathlib` -/

/-- Verbatim from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.PathCover`. -/
def IsPathCover {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Verbatim path cover number `p(G)`. -/
noncomputable def pathCoverNumber {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- Verbatim largest induced forest size `f(G)`. -/
noncomputable def largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n }

/-- Verbatim largest induced bipartite subgraph size `b(G)`. -/
noncomputable def largestInducedBipartiteSubgraphSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }

/-! ### Part 1: Basic Attainment and Star-Over-Independent Acyclicity -/

theorem card_le_largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {s : Finset α} (hs : (G.induce (s : Set α)).IsAcyclic) :
    s.card ≤ largestInducedForestSize G := by
  unfold largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨s, hs, rfl⟩

theorem card_le_largestInducedBipartiteSubgraphSize {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {s : Finset α} (hs : (G.induce (s : Set α)).IsBipartite) :
    s.card ≤ largestInducedBipartiteSubgraphSize G := by
  unfold largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨s, hs, rfl⟩

theorem exists_largestInducedBipartiteSubgraph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) :
    ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧
      s.card = largestInducedBipartiteSubgraphSize G := by
  let S : Set ℕ := { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }
  have hne : S.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    refine ⟨Coloring.mk (fun v => (False.elim (by simpa using v.property))) ?_⟩
    intro u; exact False.elim (by simpa using u.property)
  have hbdd : BddAbove S := ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

theorem pathCoverNumber_le_card {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {P : Finset (Finset α)} (hP : IsPathCover G P) :
    pathCoverNumber G ≤ P.card :=
  Nat.sInf_le ⟨P, rfl, hP⟩

/-- Adding any single vertex `y` to any independent set `A` produces an induced forest. -/
theorem isAcyclic_induce_insert_of_isIndepSet {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {A : Finset α} (hA : G.IsIndepSet (A : Set α)) (y : α) :
    (G.induce ((insert y A : Finset α) : Set α)).IsAcyclic := by
  intro v c hc
  let H := G.induce ((insert y A : Finset α) : Set α)
  let yv : ↥((insert y A : Finset α) : Set α) := ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y A)⟩
  have hmemA : ∀ x : ↥((insert y A : Finset α) : Set α), x ≠ yv → (x : α) ∈ A := by
    intro x hxy
    have hx : (x : α) ∈ insert y A := Finset.mem_coe.mp x.property
    rcases Finset.mem_insert.mp hx with hEq | hxA
    · exact (hxy (Subtype.ext hEq)).elim
    · exact hxA
  by_cases hyc : yv ∈ c.support
  · let r : H.Walk yv yv := c.rotate yv hyc
    have hr : r.IsCycle := hc.rotate hyc
    have hlen : 3 ≤ r.length := hr.three_le_length
    have hadj : H.Adj (r.getVert 1) (r.getVert 2) := r.adj_getVert_succ (by linarith)
    have hnodup : r.support.tail.Nodup := hr.support_nodup
    have htail_len : r.support.tail.length = r.length := by
      rw [List.length_tail, r.length_support, Nat.add_sub_cancel]
    have hget_tail : ∀ i (hi : i < r.length),
        r.support.tail[i]'(htail_len ▸ hi) = r.getVert (i + 1) := by
      intro i hi
      rw [List.getElem_tail]
      exact r.support_getElem_eq_getVert (by rw [r.length_support]; linarith)
    have hsub1 : r.length - 1 + 1 = r.length := Nat.sub_add_cancel (by linarith)
    have hne_end : ∀ i (hi : i < r.length - 1), r.getVert (i + 1) ≠ yv := by
      intro i hi hEq
      have hi1 : i < r.length := by linarith
      have hi2 : r.length - 1 < r.length := by linarith
      have hlast : r.getVert ((r.length - 1) + 1) = yv := by
        rw [hsub1]
        exact r.getVert_length
      have hsame : r.support.tail[i]'(htail_len ▸ hi1) =
          r.support.tail[r.length - 1]'(htail_len ▸ hi2) := by
        rw [hget_tail i hi1, hget_tail (r.length - 1) hi2, hEq, hlast]
      have hidx : (⟨i, htail_len ▸ hi1⟩ : Fin r.support.tail.length) =
          ⟨r.length - 1, htail_len ▸ hi2⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup hsame
      have hidxVal : i = r.length - 1 := congrArg Fin.val hidx
      linarith
    have hv1 : r.getVert 1 ≠ yv := hne_end 0 (by linarith)
    have hv2 : r.getVert 2 ≠ yv := hne_end 1 (by linarith)
    exact hA (Finset.mem_coe.mpr (hmemA _ hv1)) (Finset.mem_coe.mpr (hmemA _ hv2))
      (fun h => hadj.ne (Subtype.ext h)) hadj
  · have hv_ne : v ≠ yv := fun h => hyc (h ▸ Walk.start_mem_support c)
    have hsnd_ne : c.snd ≠ yv := fun h => hyc (h ▸ c.getVert_mem_support 1)
    have hadj : H.Adj v c.snd := c.adj_snd hc.not_nil
    exact hA (Finset.mem_coe.mpr (hmemA _ hv_ne)) (Finset.mem_coe.mpr (hmemA _ hsnd_ne))
      (fun h => hadj.ne (Subtype.ext h)) hadj

/-! ### Part 2: Universal Bipartite Forest Floor & Path-Cover Bound -/

/-- **Universal Bipartite Forest Floor:**
For every nontrivial connected finite graph `G` (`1 < |V|`),
`b(G) + 2 ≤ 2 * f(G)`. -/
theorem two_mul_forest_ge_bipartite_add_two {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α) :
    largestInducedBipartiteSubgraphSize G + 2 ≤ 2 * largestInducedForestSize G := by
  obtain ⟨S, ⟨col⟩, hScard⟩ := exists_largestInducedBipartiteSubgraph G
  let c : α → Fin 2 := fun v => if hv : v ∈ S then col ⟨v, Finset.mem_coe.mpr hv⟩ else 0
  let A := S.filter (fun v => c v = 0)
  let B := S.filter (fun v => c v = 1)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h0 := (Finset.mem_filter.mp hvA).2
    have h1 := (Finset.mem_filter.mp hvB).2
    rw [h0] at h1
    exact absurd h1 (by norm_num)
  have hAB_union : A ∪ B = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by
        rintro ⟨k, hk⟩
        have hle1 : k ≤ 1 := Nat.lt_succ_iff.mp hk
        rcases Nat.eq_or_lt_of_le hle1 with rfl | hlt1
        · exact Or.inr rfl
        · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hlt1))
      rcases hfin2 (c v) with h0 | h1
      · exact Or.inl ⟨hv, h0⟩
      · exact Or.inr ⟨hv, h1⟩
  have hAB_card : A.card + B.card = S.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hA_ind : G.IsIndepSet (A : Set α) := by
    intro u hu v hv _ hadj
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hu0⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvS, hv0⟩
    have hvalid := col.valid (v := ⟨u, Finset.mem_coe.mpr huS⟩)
      (w := ⟨v, Finset.mem_coe.mpr hvS⟩) hadj
    dsimp [c] at hu0 hv0
    simp only [huS, hvS, ↓reduceDIte] at hu0 hv0
    exact hvalid (hu0.trans hv0.symm)
  have hB_ind : G.IsIndepSet (B : Set α) := by
    intro u hu v hv _ hadj
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hu1⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvS, hv1⟩
    have hvalid := col.valid (v := ⟨u, Finset.mem_coe.mpr huS⟩)
      (w := ⟨v, Finset.mem_coe.mpr hvS⟩) hadj
    dsimp [c] at hu1 hv1
    simp only [huS, hvS, ↓reduceDIte] at hu1 hv1
    exact hvalid (hu1.trans hv1.symm)
  -- No independent set can equal `Finset.univ` in a nontrivial connected graph!
  have hnot_univ : ∀ I : Finset α, G.IsIndepSet (I : Set α) → ∃ y : α, y ∉ I := by
    intro I hI
    have hlt : 1 < (Finset.univ : Finset α).card := by simpa using h_nontriv
    obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp hlt
    obtain ⟨w⟩ := h_conn u v
    have hne : ¬ w.Nil := fun hnil => huv (Walk.Nil.eq hnil)
    have hadj : G.Adj u w.snd := w.adj_snd hne
    by_cases huI : u ∈ I
    · refine ⟨w.snd, fun hsndI => hI (Finset.mem_coe.mpr huI) (Finset.mem_coe.mpr hsndI) hadj.ne hadj⟩
    · exact ⟨u, huI⟩
  have hstep : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card + 1 ≤ largestInducedForestSize G := by
    intro I hI
    obtain ⟨y, hy⟩ := hnot_univ I hI
    have hacyc := isAcyclic_induce_insert_of_isIndepSet hI y
    have hle := card_le_largestInducedForestSize hacyc
    rw [Finset.card_insert_of_notMem hy] at hle
    exact hle
  have hA_le := hstep A hA_ind
  have hB_le := hstep B hB_ind
  rw [← hScard, ← hAB_card]
  linarith

/-- **Universal Path-Cover Upper Bound:**
Every nontrivial connected finite graph has an edge, hence `p(G) + 1 ≤ |V|`. -/
theorem pathCoverNumber_add_one_le_card {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α) :
    pathCoverNumber G + 1 ≤ Fintype.card α := by
  have hlt : 1 < (Finset.univ : Finset α).card := by simpa using h_nontriv
  obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp hlt
  obtain ⟨w⟩ := h_conn u v
  have hne : ¬ w.Nil := fun hnil => huv (Walk.Nil.eq hnil)
  let x := w.snd
  have hux : G.Adj u x := w.adj_snd hne
  let rest : Finset α := (Finset.univ.erase u).erase x
  let P : Finset (Finset α) := insert ({u, x} : Finset α) (rest.image (fun z => ({z} : Finset α)))
  have hPcover : IsPathCover G P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne_s
      rcases Finset.mem_insert.mp hs1 with rfl | hs1' <;>
        rcases Finset.mem_insert.mp hs2 with rfl | hs2'
      · exact (hne_s rfl).elim
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs2'
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_singleton.mp ht2] at ht1
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        rcases Finset.mem_insert.mp ht1 with hEq | hEq
        · exact hzu hEq
        · exact hzx (Finset.mem_singleton.mp hEq)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs1'
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_singleton.mp ht1] at ht2
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        rcases Finset.mem_insert.mp ht2 with hEq | hEq
        · exact hzu hEq
        · exact hzx (Finset.mem_singleton.mp hEq)
      · obtain ⟨z1, _, rfl⟩ := Finset.mem_image.mp hs1'
        obtain ⟨z2, _, rfl⟩ := Finset.mem_image.mp hs2'
        rw [Finset.disjoint_singleton]
        intro hEq
        exact hne_s (congrArg _ hEq)
    · intro z _
      rw [Finset.mem_biUnion]
      by_cases hzu : z = u
      · exact ⟨{u, x}, Finset.mem_insert_self _ _, by simp [hzu]⟩
      · by_cases hzx : z = x
        · exact ⟨{u, x}, Finset.mem_insert_self _ _, by simp [hzx]⟩
        · refine ⟨{z}, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_), by simp⟩
          exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · refine ⟨u, x, Walk.cons hux Walk.nil, ?_, ?_⟩
        · rw [Walk.isPath_def]
          simp [hux.ne]
        · ext z; simp
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs'
        exact ⟨z, z, Walk.nil, Walk.IsPath.nil, by simp⟩
  have hP_card : P.card ≤ Fintype.card α - 1 := by
    have hrest_card : rest.card = Fintype.card α - 2 := by
      have hx_in : x ∈ (Finset.univ : Finset α).erase u :=
        Finset.mem_erase.mpr ⟨hux.ne.symm, Finset.mem_univ x⟩
      rw [Finset.card_erase_of_mem hx_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Nat.sub_sub]
    have h1 : P.card ≤ 1 + (rest.image (fun z => ({z} : Finset α))).card := by
      have := Finset.card_insert_le ({u, x} : Finset α) (rest.image (fun z => ({z} : Finset α)))
      linarith
    have h2 : (rest.image (fun z => ({z} : Finset α))).card ≤ rest.card := Finset.card_image_le
    have h2le : 2 ≤ Fintype.card α := h_nontriv
    have hsub1 := Nat.sub_add_cancel (show 1 ≤ Fintype.card α by linarith)
    have hsub2 := Nat.sub_add_cancel h2le
    linarith
  have hle := pathCoverNumber_le_card hPcover
  have hsub1 := Nat.sub_add_cancel (show 1 ≤ Fintype.card α by linarith)
  linarith

/-! ### Part 3: Full Unconditional Closures of WOWII #40 for Traceable Graphs and Trees -/

/-- **WOWII #40 — Full Unconditional Closure for ALL Traceable Graphs (`p(G) ≤ 1`):**
In particular this closes WOWII #40 for every nontrivial graph admitting a Hamiltonian path
or Hamiltonian cycle. -/
theorem wowii40_of_traceable {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    (h_trace : pathCoverNumber G ≤ 1) :
    pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ≤
      2 * largestInducedForestSize G := by
  have hfloor := two_mul_forest_ge_bipartite_add_two h_conn h_nontriv
  linarith

/-- **WOWII #40 — Full Unconditional Closure for ALL Nontrivial Trees (`G.IsAcyclic`).** -/
theorem wowii40_of_isAcyclic {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    (h_acyc : G.IsAcyclic) :
    pathCoverNumber G + largestInducedBipartiteSubgraphSize G + 1 ≤
      2 * largestInducedForestSize G := by
  have hp := pathCoverNumber_add_one_le_card h_conn h_nontriv
  have hf : Fintype.card α ≤ largestInducedForestSize G := by
    have hacyc_univ : (G.induce ((Finset.univ : Finset α) : Set α)).IsAcyclic := by
      intro v c hc
      let e : G.induce ((Finset.univ : Finset α) : Set α) ↪g G := SimpleGraph.Embedding.induce _
      exact h_acyc (c.map e.toHom) ((Walk.isCycle_map_iff_of_injective e.injective).mpr hc)
    simpa using card_le_largestInducedForestSize hacyc_univ
  have hb : largestInducedBipartiteSubgraphSize G ≤ Fintype.card α := by
    obtain ⟨S, _, hScard⟩ := exists_largestInducedBipartiteSubgraph G
    rw [← hScard]
    exact S.card_le_univ
  linarith

/-! ### Part 4: Infinite Exact Sharpness Family `K_{a, a}` (`p + b + 1 = 2 * f`) -/

/-- Balanced complete bipartite graph `K_{a, a}` on `Fin a ⊕ Fin a`. -/
def completeBipartite (a : ℕ) : SimpleGraph (Fin a ⊕ Fin a) where
  Adj u v := (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  symm := ⟨by
    rintro (i | i) (j | j) h <;> simp_all⟩
  loopless := ⟨by
    rintro (i | i) h <;> simp at h⟩

theorem completeBipartite_connected {a : ℕ} (ha : 1 ≤ a) :
    (completeBipartite a).Connected := by
  have : Nonempty (Fin a ⊕ Fin a) := ⟨Sum.inl ⟨0, ha⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · let r : Fin a ⊕ Fin a := Sum.inr ⟨0, ha⟩
    have h1 : (completeBipartite a).Adj (Sum.inl i) r := Or.inl ⟨rfl, rfl⟩
    have h2 : (completeBipartite a).Adj r (Sum.inl j) := Or.inr ⟨rfl, rfl⟩
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩
  · exact ⟨Walk.cons (Or.inl ⟨rfl, rfl⟩) Walk.nil⟩
  · exact ⟨Walk.cons (Or.inr ⟨rfl, rfl⟩) Walk.nil⟩
  · let l : Fin a ⊕ Fin a := Sum.inl ⟨0, ha⟩
    have h1 : (completeBipartite a).Adj (Sum.inr i) l := Or.inr ⟨rfl, rfl⟩
    have h2 : (completeBipartite a).Adj l (Sum.inr j) := Or.inl ⟨rfl, rfl⟩
    exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩

theorem completeBipartite_bipartiteSize {a : ℕ} :
    largestInducedBipartiteSubgraphSize (completeBipartite a) = 2 * a := by
  apply le_antisymm
  · obtain ⟨S, _, hS⟩ := exists_largestInducedBipartiteSubgraph (completeBipartite a)
    rw [← hS]
    have hcard : Fintype.card (Fin a ⊕ Fin a) = 2 * a := by
      simp [Fintype.card_sum]; ring
    exact hcard ▸ S.card_le_univ
  · have hb : ((completeBipartite a).induce ((Finset.univ : Finset (Fin a ⊕ Fin a)) : Set _)).IsBipartite := by
      refine ⟨Coloring.mk (fun v => match v.1 with | Sum.inl _ => 0 | Sum.inr _ => 1) ?_⟩
      rintro ⟨u, _⟩ ⟨v, _⟩ huv
      rcases u with i | i <;> rcases v with j | j <;> simp [completeBipartite] at huv ⊢
    have hle := card_le_largestInducedBipartiteSubgraphSize hb
    have hcard : (Finset.univ : Finset (Fin a ⊕ Fin a)).card = 2 * a := by
      simp [Fintype.card_sum]; ring
    linarith

/-- Any induced forest of `K_{a, a}` contains at most `a + 1` vertices (no induced `C_4`). -/
theorem completeBipartite_forestSize {a : ℕ} (ha : 1 ≤ a) :
    largestInducedForestSize (completeBipartite a) = a + 1 := by
  apply le_antisymm
  · unfold largestInducedForestSize
    apply csSup_le
    · exact ⟨0, ∅, fun v _ _ => False.elim (by simpa using v.property), rfl⟩
    · rintro n ⟨S, hSacyc, rfl⟩
      let SL := S.filter (fun v => v.isLeft)
      let SR := S.filter (fun v => v.isRight)
      have hdisj : Disjoint SL SR := by
        rw [Finset.disjoint_left]
        intro v hvL hvR
        have h1 := (Finset.mem_filter.mp hvL).2
        have h2 := (Finset.mem_filter.mp hvR).2
        rcases v with i | i <;> simp at h1 h2
      have hunion : SL ∪ SR = S := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, SL, SR]
        rcases v with i | i <;> simp
      have hcardS : SL.card + SR.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hSL_le : SL.card ≤ a := by
        have hsub : SL ⊆ Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin a) := by
          intro v hv
          rcases v with i | i
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          · simp [SL] at hv
        calc
          SL.card ≤ (Finset.univ.image (Sum.inl : Fin a → Fin a ⊕ Fin a)).card :=
            Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
          _ = a := by simp
      have hSR_le : SR.card ≤ a := by
        have hsub : SR ⊆ Finset.univ.image (Sum.inr : Fin a → Fin a ⊕ Fin a) := by
          intro v hv
          rcases v with i | i
          · simp [SR] at hv
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        calc
          SR.card ≤ (Finset.univ.image (Sum.inr : Fin a → Fin a ⊕ Fin a)).card :=
            Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_image_le
          _ = a := by simp
      -- Cannot have BOTH `SL.card ≥ 2` and `SR.card ≥ 2`, else `S` contains a 4-cycle!
      by_cases hL : SL.card ≤ 1
      · linarith
      · by_cases hR : SR.card ≤ 1
        · linarith
        · exfalso
          push Not at hL hR
          obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hL
          obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp hR
          have hu₁L : u₁.isLeft := (Finset.mem_filter.mp hu₁).2
          have hu₂L : u₂.isLeft := (Finset.mem_filter.mp hu₂).2
          have hv₁R : v₁.isRight := (Finset.mem_filter.mp hv₁).2
          have hv₂R : v₂.isRight := (Finset.mem_filter.mp hv₂).2
          let H := (completeBipartite a).induce (S : Set _)
          let x₁ : ↥(S : Set _) := ⟨u₁, Finset.mem_coe.mpr (Finset.mem_filter.mp hu₁).1⟩
          let x₂ : ↥(S : Set _) := ⟨u₂, Finset.mem_coe.mpr (Finset.mem_filter.mp hu₂).1⟩
          let y₁ : ↥(S : Set _) := ⟨v₁, Finset.mem_coe.mpr (Finset.mem_filter.mp hv₁).1⟩
          let y₂ : ↥(S : Set _) := ⟨v₂, Finset.mem_coe.mpr (Finset.mem_filter.mp hv₂).1⟩
          have e1 : H.Adj x₁ y₁ := Or.inl ⟨hu₁L, hv₁R⟩
          have e2 : H.Adj y₁ x₂ := Or.inr ⟨hv₁R, hu₂L⟩
          have e3 : H.Adj x₂ y₂ := Or.inl ⟨hu₂L, hv₂R⟩
          have e4 : H.Adj y₂ x₁ := Or.inr ⟨hv₂R, hu₁L⟩
          let cyc : H.Walk x₁ x₁ := Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 Walk.nil)))
          have hne_xy : ∀ u v : Fin a ⊕ Fin a, u.isLeft → v.isRight → u ≠ v := by
            rintro (i | i) (j | j) h1 h2 <;> simp at h1 h2 ⊢
          have hcyc : cyc.IsCycle := by
            have h12 : x₁ ≠ x₂ := fun h => hu12 (congrArg Subtype.val h)
            have h34 : y₁ ≠ y₂ := fun h => hv12 (congrArg Subtype.val h)
            have hx1y1 : x₁ ≠ y₁ := fun h => hne_xy u₁ v₁ hu₁L hv₁R (congrArg Subtype.val h)
            have hx1y2 : x₁ ≠ y₂ := fun h => hne_xy u₁ v₂ hu₁L hv₂R (congrArg Subtype.val h)
            have hx2y1 : x₂ ≠ y₁ := fun h => hne_xy u₂ v₁ hu₂L hv₁R (congrArg Subtype.val h)
            have hx2y2 : x₂ ≠ y₂ := fun h => hne_xy u₂ v₂ hu₂L hv₂R (congrArg Subtype.val h)
            rw [Walk.isCycle_def]
            refine ⟨⟨?_⟩, by simp [cyc], ?_⟩
            · simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
                List.not_mem_nil, or_false, Sym2.eq_iff, not_or, not_and, List.nodup_nil, and_true]
              simp_all
              exact fun h => h12 h.symm
            · simp [cyc, h12.symm, h34, hx1y1.symm, hx1y2.symm, hx2y1.symm, hx2y2]
          exact hSacyc cyc hcyc
  · -- Lower bound: `insert (Sum.inr ⟨0, ha⟩) (univ.image Sum.inl)` is an induced star of size `a + 1`!
    let A : Finset (Fin a ⊕ Fin a) := Finset.univ.image Sum.inl
    have hA_ind : (completeBipartite a).IsIndepSet (A : Set _) := by
      intro u hu v hv _ hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      simp [completeBipartite] at hadj
    have hnot : (Sum.inr ⟨0, ha⟩ : Fin a ⊕ Fin a) ∉ A := by
      intro hmem
      obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hmem
      exact Sum.inl_ne_inr hEq
    have hacyc := isAcyclic_induce_insert_of_isIndepSet hA_ind (Sum.inr ⟨0, ha⟩)
    have hle := card_le_largestInducedForestSize hacyc
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin] at hle
    exact hle

private theorem completeBipartite_adj_lr {a : ℕ} (i j : Fin a) :
    (completeBipartite a).Adj (Sum.inl i) (Sum.inr j) := Or.inl ⟨rfl, rfl⟩

private theorem completeBipartite_adj_rl {a : ℕ} (i j : Fin a) :
    (completeBipartite a).Adj (Sum.inr i) (Sum.inl j) := Or.inr ⟨rfl, rfl⟩

/-- Constructive zigzag Hamiltonian path in `K_{a, a}` covering the first `k + 1` pairs. -/
private def zigzagWalk (a : ℕ) : ∀ (k : ℕ) (hk : k < a),
    (completeBipartite a).Walk (Sum.inl ⟨0, lt_of_le_of_lt (Nat.zero_le k) hk⟩) (Sum.inr ⟨k, hk⟩)
  | 0, hk => Walk.cons (completeBipartite_adj_lr ⟨0, hk⟩ ⟨0, hk⟩) Walk.nil
  | k + 1, hk =>
    let hk0 : k < a := lt_trans (Nat.lt_succ_self k) hk
    (zigzagWalk a k hk0).append
      (Walk.cons (completeBipartite_adj_rl ⟨k, hk0⟩ ⟨k + 1, hk⟩)
        (Walk.cons (completeBipartite_adj_lr ⟨k + 1, hk⟩ ⟨k + 1, hk⟩) Walk.nil))

private theorem zigzagWalk_support_zero (a : ℕ) (hk : 0 < a) :
    (zigzagWalk a 0 hk).support = [Sum.inl ⟨0, hk⟩, Sum.inr ⟨0, hk⟩] := by
  change (Walk.cons (completeBipartite_adj_lr ⟨0, hk⟩ ⟨0, hk⟩) Walk.nil).support = _
  rw [Walk.support_cons, Walk.support_nil]

private theorem zigzagWalk_support_succ (a k : ℕ) (hk : k + 1 < a) :
    (zigzagWalk a (k + 1) hk).support =
      (zigzagWalk a k (lt_trans (Nat.lt_succ_self k) hk)).support ++
        [Sum.inl ⟨k + 1, hk⟩, Sum.inr ⟨k + 1, hk⟩] := by
  let hk0 : k < a := lt_trans (Nat.lt_succ_self k) hk
  change ((zigzagWalk a k hk0).append
      (Walk.cons (completeBipartite_adj_rl ⟨k, hk0⟩ ⟨k + 1, hk⟩)
        (Walk.cons (completeBipartite_adj_lr ⟨k + 1, hk⟩ ⟨k + 1, hk⟩) Walk.nil))).support = _
  rw [Walk.support_append, Walk.support_cons, Walk.support_cons, Walk.support_nil, List.tail_cons]

private theorem zigzagWalk_support (a : ℕ) : ∀ (k : ℕ) (hk : k < a),
    ∀ x : Fin a ⊕ Fin a,
      x ∈ (zigzagWalk a k hk).support ↔
        (∃ i : Fin a, i.val ≤ k ∧ (x = Sum.inl i ∨ x = Sum.inr i)) := by
  intro k
  induction k with
  | zero =>
    intro hk x
    rw [zigzagWalk_support_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨0, hk⟩, le_refl _, Or.inl rfl⟩
      · exact ⟨⟨0, hk⟩, le_refl _, Or.inr rfl⟩
    · rintro ⟨i, hi, rfl | rfl⟩
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hi)
        exact Or.inl (congrArg Sum.inl hi0)
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hi)
        exact Or.inr (congrArg Sum.inr hi0)
  | succ k ih =>
    intro hk x
    have hk0 : k < a := lt_trans (Nat.lt_succ_self k) hk
    rw [zigzagWalk_support_succ, List.mem_append, ih hk0 x]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨i, hi, hxi⟩ | rfl | rfl)
      · exact ⟨i, Nat.le_succ_of_le hi, hxi⟩
      · exact ⟨⟨k + 1, hk⟩, le_refl _, Or.inl rfl⟩
      · exact ⟨⟨k + 1, hk⟩, le_refl _, Or.inr rfl⟩
    · rintro ⟨i, hi, rfl | rfl⟩
      · rcases Nat.eq_or_lt_of_le hi with hEq | hlt
        · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext hEq)))
        · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, Or.inl rfl⟩
      · rcases Nat.eq_or_lt_of_le hi with hEq | hlt
        · exact Or.inr (Or.inr (congrArg Sum.inr (Fin.ext hEq)))
        · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, Or.inr rfl⟩

private theorem zigzagWalk_isPath (a : ℕ) : ∀ (k : ℕ) (hk : k < a),
    (zigzagWalk a k hk).IsPath := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Walk.isPath_def, zigzagWalk_support_zero]
    simp
  | succ k ih =>
    intro hk
    have hk0 : k < a := lt_trans (Nat.lt_succ_self k) hk
    have hp := ih hk0
    rw [Walk.isPath_def] at hp ⊢
    rw [zigzagWalk_support_succ]
    have hnotL : (Sum.inl ⟨k + 1, hk⟩ : Fin a ⊕ Fin a) ∉ (zigzagWalk a k hk0).support := by
      rw [zigzagWalk_support]
      rintro ⟨i, hi, hEq | hEq⟩
      · have hval : k + 1 = i.val := congrArg Fin.val (Sum.inl.inj hEq)
        linarith
      · exact Sum.inl_ne_inr hEq
    have hnotR : (Sum.inr ⟨k + 1, hk⟩ : Fin a ⊕ Fin a) ∉ (zigzagWalk a k hk0).support := by
      rw [zigzagWalk_support]
      rintro ⟨i, hi, hEq | hEq⟩
      · exact Sum.inr_ne_inl hEq
      · have hval : k + 1 = i.val := congrArg Fin.val (Sum.inr.inj hEq)
        linarith
    rw [List.nodup_append]
    refine ⟨hp, ?_, ?_⟩
    · simp
    · intro x hx y hy hEq
      subst hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hnotL hx
      · exact hnotR hx

theorem completeBipartite_pathCoverNumber {a : ℕ} (ha : 1 ≤ a) :
    pathCoverNumber (completeBipartite a) = 1 := by
  apply le_antisymm
  · have ha1 : a - 1 < a := Nat.sub_lt ha (by norm_num)
    let p := zigzagWalk a (a - 1) ha1
    have hsupp_univ : p.support.toFinset = Finset.univ := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      rw [zigzagWalk_support]
      rcases x with i | i
      · refine ⟨i, ?_, Or.inl rfl⟩
        have h1 := Nat.sub_add_cancel ha
        have hi := i.isLt
        linarith
      · refine ⟨i, ?_, Or.inr rfl⟩
        have h1 := Nat.sub_add_cancel ha
        have hi := i.isLt
        linarith
    have hcov : IsPathCover (completeBipartite a) {Finset.univ} := by
      refine ⟨by simp, by simp, ?_⟩
      intro s hs
      rw [Finset.mem_singleton.mp hs]
      exact ⟨_, _, p, zigzagWalk_isPath a (a - 1) ha1, hsupp_univ.symm⟩
    have hle := pathCoverNumber_le_card hcov
    simpa using hle
  · apply le_csInf
    · have ha1 : a - 1 < a := Nat.sub_lt ha (by norm_num)
      let p := zigzagWalk a (a - 1) ha1
      have hsupp_univ : p.support.toFinset = Finset.univ := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
        rw [zigzagWalk_support]
        rcases x with i | i
        · exact ⟨i, by have := Nat.sub_add_cancel ha; have := i.isLt; linarith, Or.inl rfl⟩
        · exact ⟨i, by have := Nat.sub_add_cancel ha; have := i.isLt; linarith, Or.inr rfl⟩
      exact ⟨1, {Finset.univ}, rfl, by simp, by simp, fun s hs => by
        rw [Finset.mem_singleton.mp hs]
        exact ⟨_, _, p, zigzagWalk_isPath a (a - 1) ha1, hsupp_univ.symm⟩⟩
    · rintro k ⟨P, rfl, _, hcov, _⟩
      have hne : P.Nonempty := by
        have hmem := hcov (Finset.mem_univ (Sum.inl ⟨0, ha⟩))
        obtain ⟨s, hsP, _⟩ := Finset.mem_biUnion.mp hmem
        exact ⟨s, hsP⟩
      exact Finset.card_pos.mpr hne

/-- **Infinite Exact Sharpness Family for WOWII #40:**
For every `a ≥ 1`, `K_{a, a}` achieves exact equality `p(K_{a, a}) + b(K_{a, a}) + 1 = 2 * f(K_{a, a})`. -/
theorem wowii40_sharpness_completeBipartite {a : ℕ} (ha : 1 ≤ a) :
    pathCoverNumber (completeBipartite a) +
      largestInducedBipartiteSubgraphSize (completeBipartite a) + 1 =
      2 * largestInducedForestSize (completeBipartite a) := by
  rw [completeBipartite_pathCoverNumber ha, completeBipartite_bipartiteSize,
    completeBipartite_forestSize ha]
  ring

end PegBoard104WOWII40
