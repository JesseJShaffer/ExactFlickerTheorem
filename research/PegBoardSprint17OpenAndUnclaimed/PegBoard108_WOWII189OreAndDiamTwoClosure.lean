import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# PegBoard #108 — Ore's Hamiltonian Path Theorem and Unconditional Closures of WOWII Conjecture 189

Addresses the genuinely **OPEN** `FormalConjectures` problem
`WrittenOnTheWallII.GraphConjecture189.conjecture189` (DeLaViña, *Written on the Wall II*):
for a simple connected finite graph `G` (`n > 1`), if
`max_v distEven(G, v) ≤ 1 + secondSmallestDegree(G)`,
then `G` admits a Hamiltonian path.

## Main Unconditional Results (Pure `ℕ` / `Finset` / `SimpleGraph`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Ore's Hamiltonian Path Theorem (1960) (`ore_hamiltonian_path`):**
   Every connected finite simple graph `G` with `1 < Fintype.card α` satisfying
   `∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card α ≤ G.degree u + G.degree v + 1`
   has a Hamiltonian path (`p.IsPath ∧ ∀ v, v ∈ p.support`).
2. **Exact Second-Smallest-Degree Pair Bound (`minDegree_add_secondSmallestDegree_le`):**
   Using the verbatim `FormalConjecturesForMathlib` definition of `secondSmallestDegree`,
   every pair of distinct vertices `u ≠ v` satisfies
   `G.minDegree + secondSmallestDegree G ≤ G.degree u + G.degree v`.
3. **Exact `distEven` Law & Full Closure of WOWII #189 for Diameter `≤ 2`
   (`distEven_add_degree_eq_card_of_diam_le_two`, `wowii189_diam_le_two`):**
   Every connected graph of diameter `≤ 2` satisfies `distEven G v + G.degree v = |V|`,
   which forces Ore's condition and unconditionally yields a Hamiltonian path.
4. **Bipartite Exact `distEven` Law, Balance Bound, and Unbalanced-by-1 Closure
   (`bipartite_distEven_eq`, `wowii189_bipartite_balance`, `wowii189_bipartite_unbalanced_closure`):**
   Every connected bipartite graph `G` with parts `A, B` satisfies `distEven G v = |A|` (`v ∈ A`)
   and `|B|` (`v ∈ B`). Under WOWII #189's hypothesis, `|A| ≤ |B| + 1 ∧ |B| ≤ |A| + 1`,
   and whenever `|A| = |B| + 1`, `G` admits an explicit Hamiltonian path.

## Honest Scope Note
WOWII Conjecture 189 remains **OPEN** for general graphs of diameter `≥ 3` (including
balanced bipartite graphs with `|A| = |B|` and non-bipartite graphs of diameter `≥ 3`).
-/

namespace PegBoard108WOWII189

open SimpleGraph

/-! ### Verbatim Definitions Matching `FormalConjecturesForMathlib` -/

/-- A simple path visiting every vertex of `α`. -/
def IsHamiltonianPath {α : Type*} {G : SimpleGraph α} {a b : α} (p : G.Walk a b) : Prop :=
  p.IsPath ∧ ∀ v : α, v ∈ p.support

/-- Verbatim `degreeSequence` from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees`. -/
noncomputable def degreeSequence {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- Verbatim `secondSmallestDegree` (`σ(G)`) from `FormalConjecturesForMathlib`. -/
noncomputable def secondSmallestDegree {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- Verbatim `distEven` from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance`. -/
noncomputable def distEven {α : Type*} [Fintype α] (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-! ### Part 1: Walk Support-Split Helpers and Ore's Hamiltonian Path Theorem (1960) -/

private theorem support_drop_eq {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) (n : ℕ), n ≤ p.length →
      (p.drop n).support = p.support.drop n := by
  intro u v p
  induction p with
  | nil =>
    intro n hn
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    rfl
  | @cons u w v huw q ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ k =>
      have hk : k ≤ q.length := Nat.succ_le_succ_iff.mp hn
      change (q.drop k).support = (u :: q.support).drop (k + 1)
      rw [List.drop_succ_cons, ih k hk]

private theorem drop_length_eq {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (n : ℕ) (hn : n ≤ p.length) :
    (p.drop n).length = p.length - n := by
  have h1 := (p.drop n).length_support
  rw [support_drop_eq p n hn, List.length_drop, p.length_support] at h1
  have h2 := Nat.sub_add_cancel hn
  have h3 := Nat.sub_add_cancel (show n ≤ p.length + 1 by linarith)
  linarith

private theorem take_length_eq {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) (n : ℕ) (hn : n ≤ p.length) :
    (p.take n).length = n := by
  have h1 := (p.take n).length_support
  rw [Walk.support_take, List.length_take, p.length_support,
    Nat.min_eq_left (Nat.succ_le_succ hn)] at h1
  linarith

/-- Given a path `q : G.Walk a b` whose endpoints are adjacent (`G.Adj b a`) and a
connected graph `G`, if `q` does not cover all of `α` then `G` contains a strictly
longer path (length `q.length + 1`). -/
private theorem exists_longer_path_of_cycle_closed {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h_conn : G.Connected) {a b : α} (q : G.Walk a b)
    (hq : q.IsPath) (hba : G.Adj b a) (hnot_all : ∃ z : α, z ∉ q.support) :
    ∃ x y : α, ∃ r : G.Walk x y, r.IsPath ∧ r.length = q.length + 1 := by
  -- Find an edge `(x, y)` crossing out of `q.support`.
  obtain ⟨z, hz⟩ := hnot_all
  obtain ⟨w⟩ := h_conn a z
  obtain ⟨d, _, hd_in, hd_out⟩ :=
    w.exists_boundary_dart {v : α | v ∈ q.support} (Walk.start_mem_support q) hz
  let x := d.fst
  let y := d.snd
  have hx_mem : x ∈ q.support := hd_in
  have hy_not : y ∉ q.support := hd_out
  have hyx : G.Adj y x := d.adj.symm
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx_mem
  have hk_le : k ≤ q.length := by
    have := q.length_support
    linarith
  have hgetk : q.getVert k = x := by
    rw [q.getVert_eq_support_getElem hk_le]
    exact hk_eq
  cases k with
  | zero =>
    have hxa : x = a := by
      rw [← hgetk]
      exact Walk.getVert_zero q
    have hya : G.Adj y a := hxa ▸ hyx
    refine ⟨y, b, Walk.cons hya q, ?_, by simp⟩
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨hy_not, hq.support_nodup⟩
  | succ j =>
    let q₁ : G.Walk a (q.getVert j) := q.take j
    let q₂ : G.Walk (q.getVert (j + 1)) b := q.drop (j + 1)
    let q₂' : G.Walk x b := hgetk ▸ q₂
    have hcopy_supp : ∀ {u₁ u₂ : α} (h : u₁ = u₂) (w : G.Walk u₁ b),
        (h ▸ w : G.Walk u₂ b).support = w.support := by
      rintro u₁ _ rfl w; rfl
    have hq2'_supp : q₂'.support = q₂.support := hcopy_supp hgetk q₂
    let r : G.Walk y (q.getVert j) := Walk.cons hyx (q₂'.append (Walk.cons hba q₁))
    have hsplit : q.support = List.take (j + 1) q.support ++ List.drop (j + 1) q.support :=
      (List.take_append_drop (j + 1) q.support).symm
    have hnodup_split := List.nodup_append.mp (hsplit ▸ hq.support_nodup)
    have hr_supp : r.support = y :: (List.drop (j + 1) q.support ++ List.take (j + 1) q.support) := by
      simp only [r, Walk.support_cons, Walk.support_append, List.tail_cons, hq2'_supp]
      rw [support_drop_eq q (j + 1) hk_le, Walk.support_take]
    have hr_path : r.IsPath := by
      rw [Walk.isPath_def, hr_supp, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        apply hy_not
        rw [hsplit, List.mem_append]
        exact (List.mem_append.mp hmem).symm
      · rw [List.nodup_append]
        refine ⟨hnodup_split.2.1, hnodup_split.1, fun u hu v hv => ?_⟩
        exact (hnodup_split.2.2 v hv u hu).symm
    have hr_len : r.length = q.length + 1 := by
      have hlen_split :
          (List.drop (j + 1) q.support ++ List.take (j + 1) q.support).length = q.support.length := by
        rw [List.length_append, add_comm, ← List.length_append, ← hsplit]
      have hlen_supp := r.length_support
      rw [hr_supp, List.length_cons, hlen_split, q.length_support] at hlen_supp
      linarith
    exact ⟨y, q.getVert j, r, hr_path, hr_len⟩

/-- **Ore's Hamiltonian Path Theorem (1960):**
Every connected finite simple graph `G` with `1 < |V|` satisfying
`∀ u ≠ v, ¬ G.Adj u v → |V| ≤ deg(u) + deg(v) + 1` has a Hamiltonian path. -/
theorem ore_hamiltonian_path {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    (hOre : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α ≤ G.degree u + G.degree v + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, IsHamiltonianPath p := by
  let L : Set ℕ := { k | ∃ u v : α, ∃ p : G.Walk u v, p.IsPath ∧ p.length = k }
  have hL_ne : L.Nonempty := by
    obtain ⟨u, _, v, _, huv⟩ := Finset.one_lt_card.mp (by simpa using h_nontriv : 1 < (Finset.univ : Finset α).card)
    obtain ⟨w⟩ := h_conn u v
    have hne : ¬ w.Nil := fun hnil => huv (Walk.Nil.eq hnil)
    have hadj : G.Adj u w.snd := w.adj_snd hne
    exact ⟨1, u, w.snd, Walk.cons hadj Walk.nil, by rw [Walk.isPath_def]; simp [hadj.ne], rfl⟩
  have hL_bdd : BddAbove L := by
    refine ⟨Fintype.card α, ?_⟩
    rintro k ⟨u, v, p, hp, rfl⟩
    have hcard : p.support.length ≤ Fintype.card α := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      exact p.support.toFinset.card_le_univ
    rw [p.length_support] at hcard
    linarith
  obtain ⟨u, v, p, hp, hplen⟩ := Nat.sSup_mem hL_ne hL_bdd
  have hmax : ∀ x y : α, ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length := by
    intro x y q hq
    rw [hplen]
    exact le_csSup hL_bdd ⟨x, y, q, hq, rfl⟩
  have hplen_ge1 : 1 ≤ p.length := by
    obtain ⟨u₀, _, v₀, _, huv₀⟩ := Finset.one_lt_card.mp
      (by simpa using h_nontriv : 1 < (Finset.univ : Finset α).card)
    obtain ⟨w⟩ := h_conn u₀ v₀
    have hadj : G.Adj u₀ w.snd := w.adj_snd (fun hnil => huv₀ (Walk.Nil.eq hnil))
    exact hmax u₀ w.snd (Walk.cons hadj Walk.nil) (by rw [Walk.isPath_def]; simp [hadj.ne])
  by_cases hall : ∀ z : α, z ∈ p.support
  · exact ⟨u, v, p, hp, hall⟩
  · exfalso
    push Not at hall
    -- If `G.Adj v u`, we immediately get a longer path contradicting maximality!
    by_cases huv_adj : G.Adj v u
    · obtain ⟨x, y, r, hr, hrlen⟩ := exists_longer_path_of_cycle_closed h_conn p hp huv_adj hall
      have hle := hmax x y r hr
      linarith
    · -- Otherwise `u ≠ v` and `¬ G.Adj u v`, so Ore gives `deg u + deg v ≥ |V| - 1 ≥ p.length + 1`!
      have huv_ne : u ≠ v := by
        intro hEq
        subst hEq
        cases p with
        | nil => simp at hplen_ge1
        | cons huv q =>
          have hnodup := hp.support_nodup
          rw [Walk.support_cons] at hnodup
          exact (List.nodup_cons.mp hnodup).1 (Walk.end_mem_support q)
      have hnot_adj : ¬ G.Adj u v := fun h => huv_adj h.symm
      have hore_uv := hOre u v huv_ne hnot_adj
      -- Since `p.support` misses at least one vertex, `p.length + 2 ≤ Fintype.card α`.
      have hlen_lt_card : p.length + 2 ≤ Fintype.card α := by
        obtain ⟨z, hz⟩ := hall
        have hsub : p.support.toFinset ⊆ Finset.univ.erase z := by
          intro w hw
          refine Finset.mem_erase.mpr ⟨fun h => hz (h ▸ List.mem_toFinset.mp hw), Finset.mem_univ w⟩
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support,
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hle
        have h1 := Nat.sub_add_cancel (show 1 ≤ Fintype.card α by linarith)
        linarith
      -- Every neighbor of `u` and every neighbor of `v` must lie in `p.support` (by maximality).
      have hu_nbr_in : ∀ w ∈ G.neighborFinset u, w ∈ p.support := by
        intro w hw
        by_contra hnot
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        let q : G.Walk w v := Walk.cons huw.symm p
        have hq : q.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          exact ⟨hnot, hp.support_nodup⟩
        have hle := hmax w v q hq
        simp only [q, Walk.length_cons] at hle
        linarith
      have hv_nbr_in : ∀ w ∈ G.neighborFinset v, w ∈ p.support := by
        intro w hw
        by_contra hnot
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        let q : G.Walk w u := Walk.cons hvw.symm p.reverse
        have hq : q.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons, Walk.support_reverse, List.mem_reverse]
          exact ⟨hnot, List.nodup_reverse.mpr hp.support_nodup⟩
        have hle := hmax w u q hq
        simp only [q, Walk.length_cons, Walk.length_reverse] at hle
        linarith
      -- Pigeonhole on `Fin p.length`: `A = {i | u ~ p.getVert (i+1)}`, `B = {i | v ~ p.getVert i}`.
      let m := p.length
      let A : Finset (Fin m) := Finset.univ.filter (fun i => G.Adj u (p.getVert (i.val + 1)))
      let B : Finset (Fin m) := Finset.univ.filter (fun i => G.Adj v (p.getVert i.val))
      have hget_inj : ∀ i j : ℕ, i ≤ m → j ≤ m → p.getVert i = p.getVert j → i = j := by
        intro i j hi hj hEq
        have hi' : i < p.support.length := by rw [p.length_support]; linarith
        have hj' : j < p.support.length := by rw [p.length_support]; linarith
        rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at hEq
        exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hp.support_nodup (a₁ := ⟨i, hi'⟩)
          (a₂ := ⟨j, hj'⟩) hEq)
      have hA_card : G.degree u ≤ A.card := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset u ⊆ A.image (fun i => p.getVert (i.val + 1)) := by
          intro w hw
          have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
          obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp (hu_nbr_in w hw)
          have hk_le : k ≤ m := by rw [p.length_support] at hk_lt; linarith
          have hgetk : p.getVert k = w := by rw [p.getVert_eq_support_getElem hk_le]; exact hk_eq
          cases k with
          | zero =>
            have : u = w := by simpa using hgetk
            exact (huw.ne this).elim
          | succ i =>
            have hi_lt : i < m := hk_le
            refine Finset.mem_image.mpr ⟨⟨i, hi_lt⟩, ?_, hgetk⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgetk.symm ▸ huw⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hB_card : G.degree v ≤ B.card := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset v ⊆ B.image (fun i => p.getVert i.val) := by
          intro w hw
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp (hv_nbr_in w hw)
          have hk_le : k ≤ m := by rw [p.length_support] at hk_lt; linarith
          have hgetk : p.getVert k = w := by rw [p.getVert_eq_support_getElem hk_le]; exact hk_eq
          have hk_lt_m : k < m := by
            rcases Nat.eq_or_lt_of_le hk_le with rfl | hlt
            · exfalso
              have hvm : p.getVert m = v := p.getVert_length
              rw [hvm] at hgetk
              exact hvw.ne hgetk
            · exact hlt
          refine Finset.mem_image.mpr ⟨⟨k, hk_lt_m⟩, ?_, hgetk⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgetk.symm ▸ hvw⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hAB_pos : 0 < (A ∩ B).card := by
        have hsum := Finset.card_union_add_card_inter A B
        have hunion_le : (A ∪ B).card ≤ m := by
          simpa using (A ∪ B).card_le_univ
        linarith
      obtain ⟨⟨i, hi_lt⟩, hiAB⟩ := Finset.card_pos.mp hAB_pos
      have hiA : G.Adj u (p.getVert (i + 1)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).1).2
      have hiB : G.Adj v (p.getVert i) := (Finset.mem_filter.mp (Finset.mem_inter.mp hiAB).2).2
      -- Ore crossover path `q₀`: `u -(take i)-> p.getVert i -(edge)-> v -(drop (i+1)).reverse-> p.getVert (i+1)`.
      let q₀ : G.Walk u (p.getVert (i + 1)) :=
        (p.take i).append (Walk.cons hiB.symm (p.drop (i + 1)).reverse)
      have hsplit : p.support = List.take (i + 1) p.support ++ List.drop (i + 1) p.support :=
        (List.take_append_drop (i + 1) p.support).symm
      have hnodup_split := List.nodup_append.mp (hsplit ▸ hp.support_nodup)
      have hq0_supp : q₀.support = List.take (i + 1) p.support ++ (List.drop (i + 1) p.support).reverse := by
        simp only [q₀, Walk.support_append, Walk.support_cons, Walk.support_reverse, List.tail_cons]
        rw [Walk.support_take, support_drop_eq p (i + 1) hi_lt]
      have hq0_path : q₀.IsPath := by
        rw [Walk.isPath_def, hq0_supp, List.nodup_append]
        refine ⟨hnodup_split.1, List.nodup_reverse.mpr hnodup_split.2.1, fun x hx y hy => ?_⟩
        exact hnodup_split.2.2 x hx y (List.mem_reverse.mp hy)
      have hq0_len : q₀.length = p.length := by
        have h1 := q₀.length_support
        rw [hq0_supp, List.length_append, List.length_reverse, ← List.length_append, ← hsplit,
          p.length_support] at h1
        linarith
      have hq0_not_all : ∃ z : α, z ∉ q₀.support := by
        obtain ⟨z, hz⟩ := hall
        refine ⟨z, fun hmem => hz ?_⟩
        rw [hq0_supp, List.mem_append, List.mem_reverse] at hmem
        rw [hsplit, List.mem_append]
        exact hmem
      -- Now `q₀` is cycle-closed via `hiA.symm : G.Adj (p.getVert (i + 1)) u`!
      obtain ⟨x, y, r, hr, hrlen⟩ :=
        exists_longer_path_of_cycle_closed h_conn q₀ hq0_path hiA.symm hq0_not_all
      have hle := hmax x y r hr
      linarith

/-! ### Part 2: Exact Second-Smallest-Degree Pair Bound -/

/-- For any two distinct vertices `u ≠ v` in a finite graph,
`minDegree G + secondSmallestDegree G ≤ G.degree u + G.degree v`. -/
theorem minDegree_add_secondSmallestDegree_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {u v : α} (huv : u ≠ v) :
    G.minDegree + secondSmallestDegree G ≤ G.degree u + G.degree v := by
  let ds := degreeSequence G
  have hcard : 2 ≤ Fintype.card α := by
    have hpair : ({u, v} : Finset α).card = 2 := Finset.card_pair huv
    rw [← hpair]
    exact ({u, v} : Finset α).card_le_univ
  have hds_len : ds.length = Fintype.card α := by
    simp [ds, degreeSequence]
  have hsorted : ds.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hperm : (ds : Multiset ℕ) = Finset.univ.val.map (fun w : α => G.degree w) :=
    Multiset.sort_eq _ _
  -- Decompose `ds = a :: b :: tail` with `a ≤ b` and `b = secondSmallestDegree G`.
  obtain ⟨a, b, tail, hds_eq⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases h1 : ds with
    | nil => rw [h1] at hds_len; simp at hds_len; linarith
    | cons a rest =>
      cases h2 : rest with
      | nil => rw [h1, h2] at hds_len; simp at hds_len; linarith
      | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb_eq : b = secondSmallestDegree G := by
    change b = ds.getD 1 0
    rw [hds_eq]
    rfl
  have ha_le_b : a ≤ b := by
    rw [hds_eq, List.pairwise_cons] at hsorted
    exact hsorted.1 b List.mem_cons_self
  have hb_le_tail : ∀ x ∈ tail, b ≤ x := by
    rw [hds_eq, List.pairwise_cons, List.pairwise_cons] at hsorted
    exact hsorted.2.1
  -- `{G.degree u, G.degree v}` is a sub-multiset of `ds = a ::ₘ b ::ₘ tail`.
  have hsub_ms : ({G.degree u, G.degree v} : Multiset ℕ) ≤ (ds : Multiset ℕ) := by
    rw [hperm]
    have hsub_fs : ({u, v} : Finset α).val ≤ (Finset.univ : Finset α).val :=
      Finset.val_le_iff.mpr (Finset.subset_univ _)
    have hmap := Multiset.map_le_map (f := fun w : α => G.degree w) hsub_fs
    have hpair_val : ({u, v} : Finset α).val = u ::ₘ {v} := by
      have : ({u, v} : Finset α) = insert u {v} := rfl
      rw [this, Finset.insert_val_of_notMem (by simp [huv])]
      rfl
    simpa [hpair_val] using hmap
  -- Therefore `a + b ≤ G.degree u + G.degree v`!
  have hab_le_uv : a + b ≤ G.degree u + G.degree v := by
    rw [hds_eq] at hsub_ms
    have hdu_mem : G.degree u ∈ a :: b :: tail :=
      Multiset.mem_coe.mp (Multiset.subset_of_le hsub_ms (by simp))
    have hdv_mem : G.degree v ∈ a :: b :: tail :=
      Multiset.mem_coe.mp (Multiset.subset_of_le hsub_ms (by simp))
    have hall_ge_a : ∀ x ∈ a :: b :: tail, a ≤ x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact le_refl x
      · rcases List.mem_cons.mp hx2 with rfl | hx3
        · exact ha_le_b
        · exact le_trans ha_le_b (hb_le_tail x hx3)
    have hdu_ge_a : a ≤ G.degree u := hall_ge_a _ hdu_mem
    have hdv_ge_a : a ≤ G.degree v := hall_ge_a _ hdv_mem
    by_cases hdu_b : b ≤ G.degree u
    · linarith
    · by_cases hdv_b : b ≤ G.degree v
      · linarith
      · exfalso
        push Not at hdu_b hdv_b
        have hdu_eq_a : G.degree u = a := by
          rcases List.mem_cons.mp hdu_mem with hEq | h2
          · exact hEq
          · rcases List.mem_cons.mp h2 with hEq | h3
            · linarith
            · have := hb_le_tail _ h3; linarith
        have hdv_eq_a : G.degree v = a := by
          rcases List.mem_cons.mp hdv_mem with hEq | h2
          · exact hEq
          · rcases List.mem_cons.mp h2 with hEq | h3
            · linarith
            · have := hb_le_tail _ h3; linarith
        -- Count of `a` in `{deg u, deg v}` is 2, so `a` must appear in `b :: tail`, forcing `b ≤ a`!
        have hcnt_le := Multiset.count_le_of_le a hsub_ms
        rw [hdu_eq_a, hdv_eq_a] at hcnt_le
        have hcnt_l : Multiset.count a ({a, a} : Multiset ℕ) = 2 := by simp
        have hcnt_r : Multiset.count a ((a :: b :: tail : List ℕ) : Multiset ℕ) =
            1 + Multiset.count a ((b :: tail : List ℕ) : Multiset ℕ) := by
          simp [add_comm]
        rw [hcnt_l, hcnt_r] at hcnt_le
        have hpos : 0 < Multiset.count a ((b :: tail : List ℕ) : Multiset ℕ) := by linarith
        have ha_in_bt : a ∈ b :: tail :=
          Multiset.mem_coe.mp (Multiset.count_pos.mp hpos)
        rcases List.mem_cons.mp ha_in_bt with hEq | ha_tail
        · linarith
        · have := hb_le_tail a ha_tail; linarith
  -- Also `G.minDegree ≤ a` since `a` is the degree of some vertex `w : α`!
  have hmin_le_a : G.minDegree ≤ a := by
    have ha_in : a ∈ (Finset.univ.val.map fun w : α => G.degree w) := by
      rw [← hperm, hds_eq]
      exact Multiset.mem_coe.mpr List.mem_cons_self
    obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp ha_in
    rw [← hw]
    exact G.minDegree_le_degree w
  rw [← hb_eq]
  linarith

/-- If two distinct vertices both have degree `≤ k`, then `secondSmallestDegree G ≤ k`. -/
theorem secondSmallestDegree_le_of_two_distinct_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {u v : α} (huv : u ≠ v) {k : ℕ}
    (hu : G.degree u ≤ k) (hv : G.degree v ≤ k) :
    secondSmallestDegree G ≤ k := by
  let ds := degreeSequence G
  have hcard2 : 2 ≤ Fintype.card α := by
    rw [← Finset.card_pair huv]; exact ({u, v} : Finset α).card_le_univ
  have hds_len : ds.length = Fintype.card α := by simp [ds, degreeSequence]
  have hsorted : ds.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hperm : (ds : Multiset ℕ) = Finset.univ.val.map (fun w : α => G.degree w) :=
    Multiset.sort_eq _ _
  obtain ⟨d0, d1, tail, hds_eq⟩ : ∃ d0 d1 tail, ds = d0 :: d1 :: tail := by
    cases h1 : ds with
    | nil => rw [h1] at hds_len; simp at hds_len; linarith
    | cons d0 rest =>
      cases h2 : rest with
      | nil => rw [h1, h2] at hds_len; simp at hds_len; linarith
      | cons d1 tail => exact ⟨d0, d1, tail, rfl⟩
  have hd1_eq : d1 = secondSmallestDegree G := by
    change d1 = ds.getD 1 0; rw [hds_eq]; rfl
  rw [← hd1_eq]
  by_contra hlt
  push Not at hlt
  have hgt_tail : ∀ x ∈ d1 :: tail, k < x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hlt
    · rw [hds_eq, List.pairwise_cons, List.pairwise_cons] at hsorted
      exact lt_of_lt_of_le hlt (hsorted.2.1 x hx')
  have hsub_ms : ({G.degree u, G.degree v} : Multiset ℕ) ≤ (ds : Multiset ℕ) := by
    rw [hperm]
    have hmap := Multiset.map_le_map (f := fun w : α => G.degree w)
      (Finset.val_le_iff.mpr (Finset.subset_univ ({u, v} : Finset α)))
    have hpair_val : ({u, v} : Finset α).val = u ::ₘ {v} := by
      have : ({u, v} : Finset α) = insert u {v} := rfl
      rw [this, Finset.insert_val_of_notMem (by simp [huv])]; rfl
    simpa [hpair_val] using hmap
  have hfilt_le := Multiset.card_le_card (Multiset.filter_le_filter (· ≤ k) hsub_ms)
  have hL : (Multiset.filter (· ≤ k) ({G.degree u, G.degree v} : Multiset ℕ)).card = 2 := by
    change (Multiset.filter (fun x => x ≤ k) (G.degree u ::ₘ G.degree v ::ₘ 0)).card = 2
    rw [Multiset.filter_cons_of_pos (p := fun x => x ≤ k) _ hu,
      Multiset.filter_cons_of_pos (p := fun x => x ≤ k) _ hv, Multiset.filter_zero]
    rfl
  have hR : (Multiset.filter (· ≤ k) (ds : Multiset ℕ)).card ≤ 1 := by
    rw [hds_eq]
    have hempty : Multiset.filter (· ≤ k) ((d1 :: tail : List ℕ) : Multiset ℕ) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      have := hgt_tail x (Multiset.mem_coe.mp hx)
      linarith
    change (Multiset.filter (· ≤ k) (d0 ::ₘ ((d1 :: tail : List ℕ) : Multiset ℕ))).card ≤ 1
    rw [Multiset.filter_cons, hempty]
    split_ifs <;> simp
  linarith

/-! ### Part 3: Full Unconditional Closure of WOWII #189 for Diameter `≤ 2` -/

/-- In any graph where every pair has `G.dist u w ≤ 2`, every vertex `v` satisfies
`distEven G v + G.degree v = Fintype.card α`. -/
theorem distEven_add_degree_eq_card_of_diam_le_two {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hdiam : ∀ u w : α, G.dist u w ≤ 2) (v : α) :
    distEven G v + G.degree v = Fintype.card α := by
  let E := Finset.univ.filter (fun w => Even (G.dist v w))
  have hdisj : Disjoint E (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwE hwN
    have hdist1 : G.dist v w = 1 :=
      (G.dist_eq_one_iff_adj (u := v) (v := w)).mpr ((G.mem_neighborFinset v w).mp hwN)
    have hev : Even 1 := hdist1 ▸ (Finset.mem_filter.mp hwE).2
    rcases hev with ⟨k, hk⟩
    rcases k with _ | k <;> linarith
  have hunion : E ∪ G.neighborFinset v = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset, iff_true, E]
    have hle2 := hdiam v w
    rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt2
    · exact Or.inl ⟨1, by rw [h2]⟩
    · have hle1 : G.dist v w ≤ 1 := Nat.lt_succ_iff.mp hlt2
      rcases Nat.eq_or_lt_of_le hle1 with h1 | hlt1
      · exact Or.inr ((G.dist_eq_one_iff_adj (u := v) (v := w)).mp h1)
      · have h0 : G.dist v w = 0 := Nat.lt_one_iff.mp hlt1
        exact Or.inl ⟨0, by rw [h0]⟩
  have hsum : E.card + (G.neighborFinset v).card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [G.card_neighborFinset_eq_degree] at hsum
  exact hsum

/-- **WOWII Conjecture 189 — Full Unconditional Closure for ALL Connected Graphs of Diameter `≤ 2`:**
If `G` is connected, `1 < |V|`, `∀ u w, G.dist u w ≤ 2`, and
`∀ v, distEven G v ≤ 1 + secondSmallestDegree G`, then `G` has a Hamiltonian path. -/
theorem wowii189_diam_le_two {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h_conn : G.Connected) (h_nontriv : 1 < Fintype.card α)
    (hdiam : ∀ u w : α, G.dist u w ≤ 2)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G) :
    ∃ a b : α, ∃ p : G.Walk a b, IsHamiltonianPath p := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by linarith)
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hcard_le : Fintype.card α ≤ 1 + secondSmallestDegree G + G.minDegree := by
    have hde := distEven_add_degree_eq_card_of_diam_le_two G hdiam v₀
    have hle := hσ v₀
    rw [← hv₀] at hde
    linarith
  apply ore_hamiltonian_path G h_conn h_nontriv
  intro u v huv _
  have hpair := minDegree_add_secondSmallestDegree_le G huv
  linarith

/-! ### Part 4: Bipartite `distEven` Law, Exact Balance Bound, and Unbalanced-by-1 Closure -/

/-- Walk length parity flips on every step of a bipartition `c : α → Bool`. -/
private theorem walk_length_parity_bipartite {α : Type*} {G : SimpleGraph α}
    (c : α → Bool) (hc : ∀ u v : α, G.Adj u v → c u ≠ c v) :
    ∀ {u v : α} (w : G.Walk u v), Even w.length ↔ c u = c v := by
  intro u v w
  induction w with
  | nil => simp
  | @cons u x v hux q ih =>
    have hne : c u ≠ c x := hc u x hux
    rw [Walk.length_cons, Nat.even_add_one, ih]
    cases hu : c u <;> cases hx : c x <;> cases hv : c v <;> simp_all

/-- In any connected bipartite graph with 2-coloring `c : α → Bool`,
`distEven G v` equals the size of `v`'s color class. -/
theorem bipartite_distEven_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h_conn : G.Connected)
    (c : α → Bool) (hc : ∀ u v : α, G.Adj u v → c u ≠ c v) (v : α) :
    distEven G v = (Finset.univ.filter (fun w => c w = c v)).card := by
  unfold distEven
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨p, _, hp⟩ := h_conn.exists_path_of_dist v w
  rw [← hp, walk_length_parity_bipartite c hc p, eq_comm]

/-- **WOWII #189 Bipartite Balance Theorem:**
In any connected bipartite graph satisfying `∀ v, distEven G v ≤ 1 + σ(G)`,
the two color classes differ in size by at most `1`. -/
theorem wowii189_bipartite_balance {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected)
    (c : α → Bool) (hc : ∀ u v : α, G.Adj u v → c u ≠ c v)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G) :
    let A := Finset.univ.filter (fun v => c v = false)
    let B := Finset.univ.filter (fun v => c v = true)
    A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by
  intro A B
  have hside : ∀ (b : Bool),
      let S := Finset.univ.filter (fun v => c v = b)
      let T := Finset.univ.filter (fun v => c v = !b)
      S.card ≤ T.card + 1 := by
    intro b S T
    by_contra hgt
    push Not at hgt
    have hS2 : 2 ≤ S.card := by linarith
    obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp (by linarith : 1 < S.card)
    have hdeg_le : ∀ w ∈ S, G.degree w ≤ T.card := by
      intro w hwS
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun z hz => ?_
      have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hz
      have hne : c w ≠ c z := hc w z hwz
      have hwb : c w = b := (Finset.mem_filter.mp hwS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      cases hb : b <;> cases hz' : c z <;> simp_all
    -- Every vertex of `S` has degree ≤ `T.card`, and `|S| ≥ 2`, so `σ(G) ≤ T.card`!
    have hσ_le : secondSmallestDegree G ≤ T.card :=
      secondSmallestDegree_le_of_two_distinct_le G huv (hdeg_le u huS) (hdeg_le v hvS)
    have hde_u : distEven G u = S.card := by
      rw [bipartite_distEven_eq G h_conn c hc u, (Finset.mem_filter.mp huS).2]
    have hσ_u := hσ u
    rw [hde_u] at hσ_u
    linarith
  exact ⟨hside false, hside true⟩

/-- Helper alternating path covering `k + 1` vertices `a 0, ..., a k` and `k` vertices
`b 0, ..., b (k-1)` whenever every `a i` is adjacent to every `b j`. -/
private def altPath {α : Type*} {G : SimpleGraph α} {m : ℕ}
    (a : Fin m → α) (b : Fin m → α)
    (hadj : ∀ i j : Fin m, G.Adj (a i) (b j)) :
    ∀ (k : ℕ) (hk : k < m), G.Walk (b ⟨0, lt_of_le_of_lt (Nat.zero_le k) hk⟩) (a ⟨k, hk⟩)
  | 0, hk => Walk.cons (hadj ⟨0, hk⟩ ⟨0, hk⟩).symm Walk.nil
  | k + 1, hk =>
    let hk0 : k < m := lt_trans (Nat.lt_succ_self k) hk
    (altPath a b hadj k hk0).append
      (Walk.cons (hadj ⟨k, hk0⟩ ⟨k + 1, hk⟩)
        (Walk.cons (hadj ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).symm Walk.nil))

private theorem altPath_support {α : Type*} {G : SimpleGraph α} {m : ℕ}
    (a : Fin m → α) (b : Fin m → α)
    (hadj : ∀ i j : Fin m, G.Adj (a i) (b j)) :
    ∀ (k : ℕ) (hk : k < m) (v : α),
      v ∈ (altPath a b hadj k hk).support ↔
        ∃ i : Fin m, i.val ≤ k ∧ (v = a i ∨ v = b i) := by
  intro k
  induction k with
  | zero =>
    intro hk v
    have hsupp : (altPath a b hadj 0 hk).support = [b ⟨0, hk⟩, a ⟨0, hk⟩] := by
      change (Walk.cons (hadj ⟨0, hk⟩ ⟨0, hk⟩).symm Walk.nil).support = _
      rw [Walk.support_cons, Walk.support_nil]
    rw [hsupp]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨0, hk⟩, le_refl _, Or.inr rfl⟩
      · exact ⟨⟨0, hk⟩, le_refl _, Or.inl rfl⟩
    · rintro ⟨i, hi, rfl | rfl⟩
      · exact Or.inr (congrArg a (Fin.ext (Nat.le_zero.mp hi)))
      · exact Or.inl (congrArg b (Fin.ext (Nat.le_zero.mp hi)))
  | succ k ih =>
    intro hk v
    have hk0 : k < m := lt_trans (Nat.lt_succ_self k) hk
    have hsupp : (altPath a b hadj (k + 1) hk).support =
        (altPath a b hadj k hk0).support ++ [b ⟨k + 1, hk⟩, a ⟨k + 1, hk⟩] := by
      change ((altPath a b hadj k hk0).append
          (Walk.cons (hadj ⟨k, hk0⟩ ⟨k + 1, hk⟩)
            (Walk.cons (hadj ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).symm Walk.nil))).support = _
      rw [Walk.support_append, Walk.support_cons, Walk.support_cons, Walk.support_nil, List.tail_cons]
    rw [hsupp, List.mem_append, ih hk0 v]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨i, hi, hv⟩ | rfl | rfl)
      · exact ⟨i, Nat.le_succ_of_le hi, hv⟩
      · exact ⟨⟨k + 1, hk⟩, le_refl _, Or.inr rfl⟩
      · exact ⟨⟨k + 1, hk⟩, le_refl _, Or.inl rfl⟩
    · rintro ⟨i, hi, rfl | rfl⟩
      · rcases Nat.eq_or_lt_of_le hi with hEq | hlt
        · exact Or.inr (Or.inr (congrArg a (Fin.ext hEq)))
        · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, Or.inl rfl⟩
      · rcases Nat.eq_or_lt_of_le hi with hEq | hlt
        · exact Or.inr (Or.inl (congrArg b (Fin.ext hEq)))
        · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, Or.inr rfl⟩

private theorem altPath_isPath {α : Type*} {G : SimpleGraph α} {m : ℕ}
    (a : Fin m → α) (b : Fin m → α)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ i j : Fin m, a i ≠ b j)
    (hadj : ∀ i j : Fin m, G.Adj (a i) (b j)) :
    ∀ (k : ℕ) (hk : k < m), (altPath a b hadj k hk).IsPath := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Walk.isPath_def]
    have hsupp : (altPath a b hadj 0 hk).support = [b ⟨0, hk⟩, a ⟨0, hk⟩] := by
      change (Walk.cons (hadj ⟨0, hk⟩ ⟨0, hk⟩).symm Walk.nil).support = _
      rw [Walk.support_cons, Walk.support_nil]
    rw [hsupp]
    simp [(hdisj ⟨0, hk⟩ ⟨0, hk⟩).symm]
  | succ k ih =>
    intro hk
    have hk0 : k < m := lt_trans (Nat.lt_succ_self k) hk
    have hp := ih hk0
    rw [Walk.isPath_def] at hp ⊢
    have hsupp : (altPath a b hadj (k + 1) hk).support =
        (altPath a b hadj k hk0).support ++ [b ⟨k + 1, hk⟩, a ⟨k + 1, hk⟩] := by
      change ((altPath a b hadj k hk0).append
          (Walk.cons (hadj ⟨k, hk0⟩ ⟨k + 1, hk⟩)
            (Walk.cons (hadj ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).symm Walk.nil))).support = _
      rw [Walk.support_append, Walk.support_cons, Walk.support_cons, Walk.support_nil, List.tail_cons]
    rw [hsupp, List.nodup_append]
    have hnot_b : b ⟨k + 1, hk⟩ ∉ (altPath a b hadj k hk0).support := by
      rw [altPath_support]
      rintro ⟨i, hi, hEq | hEq⟩
      · exact hdisj i ⟨k + 1, hk⟩ hEq.symm
      · have := congrArg Fin.val (hb_inj hEq); linarith
    have hnot_a : a ⟨k + 1, hk⟩ ∉ (altPath a b hadj k hk0).support := by
      rw [altPath_support]
      rintro ⟨i, hi, hEq | hEq⟩
      · have := congrArg Fin.val (ha_inj hEq); linarith
      · exact hdisj ⟨k + 1, hk⟩ i hEq
    refine ⟨hp, by simp [(hdisj ⟨k + 1, hk⟩ ⟨k + 1, hk⟩).symm], ?_⟩
    intro x hx y hy hEq
    subst hEq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hnot_b hx
    · exact hnot_a hx

/-- **WOWII #189 — Full Unconditional Closure for ALL Unbalanced Connected Bipartite Graphs:**
If `G` is connected, bipartite with parts `A, B` (`|A| = |B| + 1`, `1 ≤ |B|`), and satisfies
`∀ v, distEven G v ≤ 1 + σ(G)`, then `G` admits an explicit Hamiltonian path. -/
theorem wowii189_bipartite_unbalanced_closure {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h_conn : G.Connected)
    (c : α → Bool) (hc : ∀ u v : α, G.Adj u v → c u ≠ c v)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    (hunbal : (Finset.univ.filter (fun v => c v = false)).card =
      (Finset.univ.filter (fun v => c v = true)).card + 1)
    (hBpos : 1 ≤ (Finset.univ.filter (fun v => c v = true)).card) :
    ∃ a b : α, ∃ p : G.Walk a b, IsHamiltonianPath p := by
  let A := Finset.univ.filter (fun v => c v = false)
  let B := Finset.univ.filter (fun v => c v = true)
  set m := B.card
  have hAcard : A.card = m + 1 := hunbal
  have hAne : A.Nonempty := Finset.card_pos.mp (by linarith)
  have hBne : B.Nonempty := Finset.card_pos.mp hBpos
  obtain ⟨uA, huA⟩ := hAne
  have hσ_ge_m : m ≤ secondSmallestDegree G := by
    have hde := bipartite_distEven_eq G h_conn c hc uA
    have huA_c : c uA = false := (Finset.mem_filter.mp huA).2
    rw [huA_c] at hde
    have hle := hσ uA
    rw [hde] at hle
    change A.card ≤ 1 + secondSmallestDegree G at hle
    linarith
  -- Pick `x ∈ A` attaining minimum degree on `A`; then every other `v ∈ A \ {x}` has `deg v ≥ σ(G) ≥ m`!
  obtain ⟨x, hxA, hxmin⟩ := Finset.exists_min_image A (fun v => G.degree v) ⟨uA, huA⟩
  have hother_adj : ∀ a ∈ A.erase x, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    have haA : a ∈ A := (Finset.mem_erase.mp ha).2
    have hax : a ≠ x := (Finset.mem_erase.mp ha).1
    have hdeg_ge_m : m ≤ G.degree a := by
      have hxmin_le : G.degree x ≤ G.degree a := hxmin a haA
      by_contra hlt
      push Not at hlt
      have hσ_le : secondSmallestDegree G ≤ G.degree a :=
        secondSmallestDegree_le_of_two_distinct_le G hax (le_refl _) hxmin_le
      linarith
    have hsubB : G.neighborFinset a ⊆ B := by
      intro z hz
      have haz : G.Adj a z := (G.mem_neighborFinset a z).mp hz
      have hne := hc a z haz
      have ha_c : c a = false := (Finset.mem_filter.mp haA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      cases hz' : c z <;> simp_all
    have heqB : G.neighborFinset a = B :=
      Finset.eq_of_subset_of_card_le hsubB (by rw [G.card_neighborFinset_eq_degree]; exact hdeg_ge_m)
    exact (G.mem_neighborFinset a b).mp (heqB ▸ hb)
  -- Since `G` is connected and `B` is nonempty, `x` has at least one neighbor `y ∈ B`!
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨wx⟩ := h_conn x b₀
  have hxb0 : x ≠ b₀ := by
    intro hEq
    have h1 : c x = false := (Finset.mem_filter.mp hxA).2
    have h2 : c b₀ = true := (Finset.mem_filter.mp hb₀).2
    rw [hEq, h2] at h1
    exact Bool.noConfusion h1
  let y := wx.snd
  have hxy : G.Adj x y := wx.adj_snd (fun hnil => hxb0 (Walk.Nil.eq hnil))
  have hyB : y ∈ B := by
    have hne := hc x y hxy
    have hx_c : c x = false := (Finset.mem_filter.mp hxA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    cases hy' : c y <;> simp_all
  -- Index `A \ {x}` (`m` elements) and `B` (`m` elements, with index `0 ↦ y`)!
  have hA'_card : Fintype.card {v : α // v ∈ A.erase x} = m := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hxA, hAcard]; rfl
  let φA : Fin m ≃ {v : α // v ∈ A.erase x} := (Fintype.equivFinOfCardEq hA'_card).symm
  have hB'_card : Fintype.card {v : α // v ∈ B.erase y} = m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hyB]
  let φB' : Fin (m - 1) ≃ {v : α // v ∈ B.erase y} := (Fintype.equivFinOfCardEq hB'_card).symm
  let aFn : Fin m → α := fun i => (φA i).1
  let bFn : Fin m → α := fun i =>
    if hi0 : i.val = 0 then y
    else (φB' ⟨i.val - 1, by
      have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have h1 := Nat.sub_add_cancel hi1
      have h2 := Nat.sub_add_cancel hBpos
      have hilt := i.isLt
      linarith⟩).1
  have hbFn_mem : ∀ i : Fin m, bFn i ∈ B := by
    intro i; dsimp [bFn]; split_ifs
    · exact hyB
    · exact (Finset.mem_erase.mp (φB' _).2).2
  have ha_inj : Function.Injective aFn := fun i j h => φA.injective (Subtype.ext h)
  have hb_inj : Function.Injective bFn := by
    intro i j hEq
    dsimp [bFn] at hEq
    split_ifs at hEq with hi0 hj0 hj0'
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso; exact (Finset.mem_erase.mp (φB' _).2).1 hEq.symm
    · exfalso; exact (Finset.mem_erase.mp (φB' _).2).1 hEq
    · have hsub := congrArg Fin.val (φB'.injective (Subtype.ext hEq))
      dsimp at hsub
      have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
      have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0'
      have := Nat.sub_add_cancel hi1
      have := Nat.sub_add_cancel hj1
      exact Fin.ext (by linarith)
  have hdisj_ab : ∀ i j : Fin m, aFn i ≠ bFn j := by
    intro i j hEq
    have h1 : c (aFn i) = false := (Finset.mem_filter.mp (Finset.mem_erase.mp (φA i).2).2).2
    have h2 : c (bFn j) = true := (Finset.mem_filter.mp (hbFn_mem j)).2
    rw [hEq, h2] at h1
    exact Bool.noConfusion h1
  have hadj_ab : ∀ i j : Fin m, G.Adj (aFn i) (bFn j) := fun i j =>
    hother_adj (aFn i) (φA i).2 (bFn j) (hbFn_mem j)
  have hm1 : m - 1 < m := Nat.sub_lt hBpos (by norm_num)
  let pCore := altPath aFn bFn hadj_ab (m - 1) hm1
  have hb0_eq : bFn ⟨0, lt_of_le_of_lt (Nat.zero_le (m - 1)) hm1⟩ = y := by simp [bFn]
  have hxy' : G.Adj x (bFn ⟨0, lt_of_le_of_lt (Nat.zero_le (m - 1)) hm1⟩) := hb0_eq.symm ▸ hxy
  let pFull : G.Walk x (aFn ⟨m - 1, hm1⟩) := Walk.cons hxy' pCore
  refine ⟨x, aFn ⟨m - 1, hm1⟩, pFull, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    refine ⟨?_, (altPath_isPath aFn bFn ha_inj hb_inj hdisj_ab hadj_ab (m - 1) hm1).support_nodup⟩
    rw [altPath_support]
    rintro ⟨i, _, hEq | hEq⟩
    · exact (Finset.mem_erase.mp (φA i).2).1 hEq.symm
    · have h1 : c x = false := (Finset.mem_filter.mp hxA).2
      have h2 : c (bFn i) = true := (Finset.mem_filter.mp (hbFn_mem i)).2
      rw [hEq, h2] at h1
      exact Bool.noConfusion h1
  · intro v
    rw [Walk.support_cons, List.mem_cons, altPath_support]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · right
      cases hcv : c v
      · have hvA' : v ∈ A.erase x :=
          Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩⟩
        let i := φA.symm ⟨v, hvA'⟩
        refine ⟨i, ?_, Or.inl ?_⟩
        · have := Nat.sub_add_cancel hBpos; have := i.isLt; linarith
        · change v = (φA (φA.symm ⟨v, hvA'⟩)).1
          rw [Equiv.apply_symm_apply]
      · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩
        by_cases hvy : v = y
        · refine ⟨⟨0, hBpos⟩, Nat.zero_le _, Or.inr ?_⟩
          simp [bFn, hvy]
        · have hvB' : v ∈ B.erase y := Finset.mem_erase.mpr ⟨hvy, hvB⟩
          let j := φB'.symm ⟨v, hvB'⟩
          have hj_lt : j.val + 1 < m := by
            have := Nat.sub_add_cancel hBpos; have := j.isLt; linarith
          refine ⟨⟨j.val + 1, hj_lt⟩, ?_, Or.inr ?_⟩
          · have := Nat.sub_add_cancel hBpos; linarith
          · dsimp [bFn]
            change v = (φB' (φB'.symm ⟨v, hvB'⟩)).1
            rw [Equiv.apply_symm_apply]

end PegBoard108WOWII189
