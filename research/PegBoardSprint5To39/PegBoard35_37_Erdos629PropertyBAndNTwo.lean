import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Peg Board Points #35 & #37 — Erdős Problem 629 (Property B Equivalence & `n(2) = 6`)

Unconditional pure-discrete Lean 4.36 proofs matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean`
  - `SimpleGraph.IsKChoosable`, `SimpleGraph.listChromaticNumber`
- `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`
  - `Finset.IsUniform`, `Finset.IsProperHypergraphColoring`, `Finset.HypergraphColorable`,
    `Finset.HasHypergraphChromaticNumber`, `Hypergraph.minChromaticEdges`
- `FormalConjectures/ErdosProblems/629.lean`
  - `Erdos629.n`, `Erdos629.n_le`
  - `Erdos629.erdos_629.variants.property_b` (Peg Board Point #35)
  - `Erdos629.erdos_629.variants.n_two` (Peg Board Point #37)
-/

namespace SimpleGraph

/--
A graph $G$ is $k$-choosable if for any assignment of a list of $k$ colours to each vertex of $G$
(perhaps different lists for different vertices) a colouring of each vertex by a colour on its list
can be chosen such that adjacent vertices receive distinct colours.
-/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
The list chromatic number $\chi_L(G)$, defined to be the minimal $k$ such that $G$ is
$k$-choosable. It is `0` if $G$ is not $k$-choosable for any $k$, which can only happen for an
infinite graph.
-/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

namespace Finset

/-- Every edge has exactly `r` vertices. -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring {V : Type*} (H : Finset (Finset V)) {C : Type*} (c : V → C) :
    Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The edge family has a weak proper coloring with `k` colors. -/
def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- The weak chromatic number is exactly `k`. -/
def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

/-- Minimum edge count for chromatic number `k`, with infinity when no such graph exists. -/
noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

namespace Erdos629

open SimpleGraph

/-- $n(k)$: the least number of vertices of a bipartite graph $G$ with $\chi_L(G) > k$.
Bipartite means `Colorable 2`, as in [ERT80], which asks for the least number of nodes of a
$2$-colorable graph that is not $k$-choosable. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

/-- Any bipartite graph $G$ on $m$ vertices with $\chi_L(G) > k$ gives $n(k) \leq m$. -/
theorem n_le {k m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Colorable 2)
    (hk : k < G.listChromaticNumber) : n k ≤ m :=
  Nat.sInf_le ⟨G, hG, hk⟩

/-! ### Helper lemmas on choosability -/

private lemma exists_inj_mem_lists :
    ∀ (m k : ℕ), m ≤ k → ∀ (L : Fin m → Finset ℕ), (∀ v, (L v).card = k) →
      ∃ f : Fin m → ℕ, Function.Injective f ∧ ∀ v, f v ∈ L v
  | 0, _, _, _, _ => ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | m + 1, k, hmk, L, hL => by
    have hm_le : m ≤ k := Nat.le_of_succ_le hmk
    rcases exists_inj_mem_lists m k hm_le (fun i => L i.castSucc) (fun i => hL i.castSucc) with
      ⟨g, hg_inj, hg_mem⟩
    let used : Finset ℕ := Finset.univ.image g
    have hused_lt : used.card < (L (Fin.last m)).card := by
      rw [hL (Fin.last m)]
      calc
        used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
        _ < m + 1 := Nat.lt_succ_self m
        _ ≤ k := hmk
    have hsdiff_ne : (L (Fin.last m) \ used).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hused_lt
    rcases hsdiff_ne with ⟨c, hc⟩
    rw [Finset.mem_sdiff] at hc
    let f : Fin (m + 1) → ℕ := fun v =>
      if hv : v.val < m then g ⟨v.val, hv⟩ else c
    refine ⟨f, ?_, ?_⟩
    · intro u v huv
      by_cases hu : u.val < m <;> by_cases hv : v.val < m
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        have hEq : (⟨u.val, hu⟩ : Fin m) = ⟨v.val, hv⟩ := hg_inj huv
        exact Fin.ext (congrArg (Fin.val (n := m)) hEq)
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact absurd (Finset.mem_image.mpr ⟨⟨u.val, hu⟩, Finset.mem_univ _, huv⟩) hc.2
      · simp only [f, hu, hv, ↓reduceDIte] at huv
        exact absurd (Finset.mem_image.mpr ⟨⟨v.val, hv⟩, Finset.mem_univ _, huv.symm⟩) hc.2
      · have hu_eq : u.val = m := Nat.le_antisymm (Nat.lt_succ_iff.mp u.isLt) (Nat.not_lt.mp hu)
        have hv_eq : v.val = m := Nat.le_antisymm (Nat.lt_succ_iff.mp v.isLt) (Nat.not_lt.mp hv)
        exact Fin.ext (hu_eq.trans hv_eq.symm)
    · intro v
      by_cases hv : v.val < m
      · simp only [f, hv, ↓reduceDIte]
        exact hg_mem ⟨v.val, hv⟩
      · simp only [f, hv, ↓reduceDIte]
        have hv_eq : v = Fin.last m :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp v.isLt) (Nat.not_lt.mp hv))
        rw [hv_eq]
        exact hc.1

/-- Every graph on `Fin m` is `k`-choosable whenever `m ≤ k`. -/
theorem isKChoosable_of_card_le {m k : ℕ} (G : SimpleGraph (Fin m)) (h : m ≤ k) :
    G.IsKChoosable k := by
  intro L hL
  rcases exists_inj_mem_lists m k h L hL with ⟨f, hf_inj, hf_mem⟩
  exact ⟨Coloring.mk f (fun huv hEq => G.ne_of_adj huv (hf_inj hEq)), hf_mem⟩

private lemma isKChoosable_mono {V : Type*} {G : SimpleGraph V} {j k : ℕ}
    (hjk : j ≤ k) (hG : G.IsKChoosable j) : G.IsKChoosable k := by
  intro L hL
  have hex : ∀ v : V, ∃ S : Finset ℕ, S ⊆ L v ∧ S.card = j := by
    intro v
    exact Finset.exists_subset_card_eq (hjk.trans_eq (hL v).symm)
  let L' : V → Finset ℕ := fun v => Classical.choose (hex v)
  have hL'_sub : ∀ v, L' v ⊆ L v := fun v => (Classical.choose_spec (hex v)).1
  have hL'_card : ∀ v, (L' v).card = j := fun v => (Classical.choose_spec (hex v)).2
  rcases hG L' hL'_card with ⟨C, hC⟩
  exact ⟨C, fun v => hL'_sub v (hC v)⟩

/-- On a finite vertex type `Fin m`, not being `k`-choosable implies `k < χ_L(G)`. -/
theorem lt_listChromaticNumber_of_not_isKChoosable {m k : ℕ} {G : SimpleGraph (Fin m)}
    (h : ¬ G.IsKChoosable k) : k < G.listChromaticNumber := by
  have hne : {j : ℕ | G.IsKChoosable j}.Nonempty :=
    ⟨m, isKChoosable_of_card_le G le_rfl⟩
  have hmem : G.listChromaticNumber ∈ {j : ℕ | G.IsKChoosable j} := Nat.sInf_mem hne
  by_contra hle
  exact h (isKChoosable_mono (Nat.not_lt.mp hle) hmem)

/-- If `k < χ_L(G)` then `G` is not `k`-choosable. -/
theorem not_isKChoosable_of_lt_listChromaticNumber {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : k < G.listChromaticNumber) : ¬ G.IsKChoosable k := by
  intro hk
  exact Nat.not_lt_of_ge (Nat.sInf_le hk) h

/-! ### Minimal non-2-colorable `k`-uniform hypergraphs and `minChromaticEdges k 3` -/

private def NonTwoColorable (k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (N : ℕ) (H : Finset (Finset (Fin N))),
    H.IsUniform k ∧ ¬ H.HypergraphColorable 2 ∧ H.card = m}

private lemma hypergraphColorable_mono {V : Type*} {H : Finset (Finset V)} {j j' : ℕ}
    (hjj' : j ≤ j') (h : H.HypergraphColorable j) : H.HypergraphColorable j' := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun v => Fin.castLE hjj' (c v), fun e he => ?_⟩
  rcases hc e he with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, hx, y, hy, fun hEq => hxy (Fin.ext (congrArg (Fin.val (n := j')) hEq))⟩

private lemma fin2_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 := by
  rcases t with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | v + 2 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 2 v))

private lemma complete_hypergraph_not_two_colorable (k : ℕ) (hk : 1 ≤ k) :
    ¬ ((Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k).HypergraphColorable 2 := by
  rintro ⟨c, hc⟩
  let S₀ : Finset (Fin (2 * k - 1)) := Finset.univ.filter (fun v => c v = 0)
  let S₁ : Finset (Fin (2 * k - 1)) := Finset.univ.filter (fun v => c v = 1)
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext v
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (c v)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    rw [Finset.mem_filter] at hv0 hv1
    have h01 : (0 : Fin 2) = 1 := hv0.2.symm.trans hv1.2
    cases congrArg Fin.val h01
  have hsum : S₀.card + S₁.card = 2 * k - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hge : k ≤ S₀.card ∨ k ≤ S₁.card := by
    by_contra hlt
    rw [not_or, not_le, not_le] at hlt
    have h0 : S₀.card ≤ k - 1 := Nat.le_sub_one_of_lt hlt.1
    have h1 : S₁.card ≤ k - 1 := Nat.le_sub_one_of_lt hlt.2
    have hadd : S₀.card + S₁.card ≤ (k - 1) + (k - 1) := Nat.add_le_add h0 h1
    rw [hsum] at hadd
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have h2k : 2 * k - 1 = (k - 1) + (k - 1) + 1 := by
      have h1' : 2 * k = ((k - 1) + (k - 1) + 1) + 1 := by
        calc
          2 * k = k + k := Nat.two_mul k
          _ = ((k - 1) + 1) + ((k - 1) + 1) := by rw [hk_eq]
          _ = ((k - 1) + (k - 1) + 1) + 1 := by
                rw [Nat.add_assoc, Nat.add_comm 1 ((k - 1) + 1), ← Nat.add_assoc, ← Nat.add_assoc]
      rw [h1', Nat.add_sub_cancel]
    rw [h2k] at hadd
    exact Nat.not_succ_le_self ((k - 1) + (k - 1)) hadd
  rcases hge with h0 | h1
  · rcases Finset.exists_subset_card_eq h0 with ⟨e, hesub, hecard⟩
    have hemem : e ∈ (Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
    rcases hc e hemem with ⟨x, hx, y, hy, hxy⟩
    have hcx : c x = 0 := (Finset.mem_filter.mp (hesub hx)).2
    have hcy : c y = 0 := (Finset.mem_filter.mp (hesub hy)).2
    exact hxy (hcx.trans hcy.symm)
  · rcases Finset.exists_subset_card_eq h1 with ⟨e, hesub, hecard⟩
    have hemem : e ∈ (Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hecard⟩
    rcases hc e hemem with ⟨x, hx, y, hy, hxy⟩
    have hcx : c x = 1 := (Finset.mem_filter.mp (hesub hx)).2
    have hcy : c y = 1 := (Finset.mem_filter.mp (hesub hy)).2
    exact hxy (hcx.trans hcy.symm)

private lemma nonTwoColorable_nonempty (k : ℕ) (hk : 1 ≤ k) : (NonTwoColorable k).Nonempty := by
  let H : Finset (Finset (Fin (2 * k - 1))) :=
    (Finset.univ : Finset (Fin (2 * k - 1))).powersetCard k
  refine ⟨H.card, 2 * k - 1, H, ?_, complete_hypergraph_not_two_colorable k hk, rfl⟩
  intro e he
  exact (Finset.mem_powersetCard.mp he).2

private lemma minChromaticEdges_three_eq_sInf (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.minChromaticEdges k 3 = ((sInf (NonTwoColorable k) : ℕ) : ℕ∞) := by
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_succ 1) hk
  have hne : (NonTwoColorable k).Nonempty := nonTwoColorable_nonempty k hk1
  rcases Nat.sInf_mem hne with ⟨N₀, H₀, hu₀, hnc₀, hcard₀⟩
  have hchrom₀ : H₀.HasHypergraphChromaticNumber 3 := by
    refine ⟨?_, ?_⟩
    · have hH₀_ne : H₀.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hnc₀
        refine ⟨fun _ => 0, fun e he => ?_⟩
        rw [hempty] at he
        exact absurd he (Finset.notMem_empty e)
      rcases hH₀_ne with ⟨e₀, he₀⟩
      let H' : Finset (Finset (Fin N₀)) := H₀.erase e₀
      have hu' : H'.IsUniform k := fun e he => hu₀ e (Finset.mem_of_mem_erase he)
      have hcard'_lt : H'.card < sInf (NonTwoColorable k) := by
        rw [← hcard₀]
        exact Finset.card_erase_lt_of_mem he₀
      have hcol' : H'.HypergraphColorable 2 := by
        by_contra hnc'
        have hmem' : H'.card ∈ NonTwoColorable k := ⟨N₀, H', hu', hnc', rfl⟩
        exact Nat.not_lt_of_ge (Nat.sInf_le hmem') hcard'_lt
      rcases hcol' with ⟨c, hc⟩
      have he₀_card : e₀.card = k := hu₀ e₀ he₀
      have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by rw [he₀_card]; exact hk1)
      rcases he₀_ne with ⟨v₀, hv₀⟩
      let c' : Fin N₀ → Fin 3 := fun v =>
        if v = v₀ then ⟨2, Nat.lt_succ_self 2⟩ else (c v).castSucc
      refine ⟨c', fun e he => ?_⟩
      by_cases hv₀e : v₀ ∈ e
      · have he_card : e.card = k := hu₀ e he
        have herase_pos : 0 < (e.erase v₀).card := by
          rw [Finset.card_erase_of_mem hv₀e, he_card]
          exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hk)
        rcases Finset.card_pos.mp herase_pos with ⟨w, hw⟩
        have hw_ne : w ≠ v₀ := (Finset.mem_erase.mp hw).1
        have hw_mem : w ∈ e := (Finset.mem_erase.mp hw).2
        refine ⟨v₀, hv₀e, w, hw_mem, ?_⟩
        intro hEq
        simp only [c', ↓reduceIte, hw_ne] at hEq
        have hval : 2 = (c w).val := congrArg Fin.val hEq
        exact Nat.ne_of_gt (c w).isLt hval
      · have he_ne : e ≠ e₀ := fun hEq => hv₀e (hEq ▸ hv₀)
        have he' : e ∈ H' := Finset.mem_erase.mpr ⟨he_ne, he⟩
        rcases hc e he' with ⟨x, hx, y, hy, hxy⟩
        have hx_ne : x ≠ v₀ := fun hEq => hv₀e (hEq ▸ hx)
        have hy_ne : y ≠ v₀ := fun hEq => hv₀e (hEq ▸ hy)
        refine ⟨x, hx, y, hy, ?_⟩
        intro hEq
        simp only [c', hx_ne, hy_ne, ↓reduceIte] at hEq
        exact hxy (Fin.ext (congrArg (Fin.val (n := 3)) hEq))
    · intro j hj hcolj
      exact hnc₀ (hypergraphColorable_mono (Nat.lt_succ_iff.mp hj) hcolj)
  apply le_antisymm
  · rw [Hypergraph.minChromaticEdges, ← hcard₀]
    exact iInf_le_of_le N₀ (iInf_le_of_le H₀ (iInf_le_of_le hu₀ (iInf_le_of_le hchrom₀ le_rfl)))
  · rw [Hypergraph.minChromaticEdges]
    refine le_iInf fun N => le_iInf fun H => le_iInf fun hu => le_iInf fun hchrom => ?_
    have hnc : ¬ H.HypergraphColorable 2 := hchrom.2 2 (Nat.lt_succ_self 2)
    have hle : sInf (NonTwoColorable k) ≤ H.card := Nat.sInf_le ⟨N, H, hu, hnc, rfl⟩
    exact Nat.cast_le.mpr hle

/-- Every `k`-uniform non-2-colorable hypergraph on `Fin N` has at least `minChromaticEdges k 3`
edges (for `k ≥ 2`). -/
theorem minChromaticEdges_three_toNat_le {k N : ℕ} (hk : 2 ≤ k)
    (H : Finset (Finset (Fin N))) (hu : H.IsUniform k) (hnc : ¬ H.HypergraphColorable 2) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ H.card := by
  rw [minChromaticEdges_three_eq_sInf k hk, ENat.toNat_natCast]
  exact Nat.sInf_le ⟨N, H, hu, hnc, rfl⟩

/-- For `k ≥ 2`, there exists a `k`-uniform non-2-colorable hypergraph attaining
`(Hypergraph.minChromaticEdges k 3).toNat` edges. -/
theorem exists_nonTwoColorable_minChromaticEdges {k : ℕ} (hk : 2 ≤ k) :
    ∃ (N : ℕ) (H : Finset (Finset (Fin N))),
      H.IsUniform k ∧ ¬ H.HypergraphColorable 2 ∧
        H.card = (Hypergraph.minChromaticEdges k 3).toNat := by
  rw [minChromaticEdges_three_eq_sInf k hk, ENat.toNat_natCast]
  exact Nat.sInf_mem (nonTwoColorable_nonempty k (Nat.le_trans (Nat.le_succ 1) hk))

/-! ### Peg Board Point #35: `Erdos629.erdos_629.variants.property_b` -/

private def balancedBipartite (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := (u.val < m ∧ m ≤ v.val) ∨ (m ≤ u.val ∧ v.val < m)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => Nat.not_lt_of_ge h.2 h.1)
    (fun h => Nat.not_lt_of_ge h.1 h.2)⟩

private lemma balancedBipartite_colorable (m : ℕ) : (balancedBipartite m).Colorable 2 := by
  refine ⟨Coloring.mk (fun u => if u.val < m then 0 else 1) ?_⟩
  intro u v huv hEq
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hv' : ¬ v.val < m := Nat.not_lt.mpr hv
    simp only [hu, hv', ↓reduceIte] at hEq
    cases congrArg Fin.val hEq
  · have hu' : ¬ u.val < m := Nat.not_lt.mpr hu
    simp only [hu', hv, ↓reduceIte] at hEq
    cases congrArg Fin.val hEq

private lemma upper_bound_witness {k N m : ℕ} (H : Finset (Finset (Fin N)))
    (hu : H.IsUniform k) (hnc : ¬ H.HypergraphColorable 2) (hcard : H.card = m) :
    ∃ G : SimpleGraph (Fin (2 * m)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  refine ⟨balancedBipartite m, balancedBipartite_colorable m, ?_⟩
  apply lt_listChromaticNumber_of_not_isKChoosable
  intro hchoos
  let eH : Fin m ≃ {e // e ∈ H} := (finCongr hcard.symm).trans (Finset.equivFin H).symm
  let idx : Fin (2 * m) → Fin m := fun u =>
    if h : u.val < m then ⟨u.val, h⟩
    else ⟨u.val - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp h) (by rw [← Nat.two_mul]; exact u.isLt)⟩
  let L : Fin (2 * m) → Finset ℕ := fun u => (eH (idx u)).1.image Fin.val
  have hL : ∀ u, (L u).card = k := by
    intro u
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    exact hu (eH (idx u)).1 (eH (idx u)).2
  rcases hchoos L hL with ⟨C, hC⟩
  have hlt2m : ∀ i : Fin m, i.val < 2 * m := fun i =>
    Nat.lt_of_lt_of_le i.isLt (by rw [Nat.two_mul]; exact Nat.le_add_right m m)
  have hrlt2m : ∀ i : Fin m, m + i.val < 2 * m := fun i => by
    rw [Nat.two_mul]
    exact Nat.add_lt_add_left i.isLt m
  let : DecidablePred (fun x : Fin N => ∃ i : Fin m, C ⟨i.val, hlt2m i⟩ = x.val) :=
    Classical.decPred _
  let col : Fin N → Fin 2 := fun x =>
    if ∃ i : Fin m, C ⟨i.val, hlt2m i⟩ = x.val then 0 else 1
  apply hnc
  refine ⟨col, fun e he => ?_⟩
  let i : Fin m := eH.symm ⟨e, he⟩
  have hei : (eH i).1 = e := congrArg Subtype.val (eH.apply_symm_apply ⟨e, he⟩)
  let uL : Fin (2 * m) := ⟨i.val, hlt2m i⟩
  let uR : Fin (2 * m) := ⟨m + i.val, hrlt2m i⟩
  have hidxL : idx uL = i := by
    simp only [idx, uL, i.isLt, ↓reduceDIte]
  have hidxR : idx uR = i := by
    have hnot : ¬ m + i.val < m := Nat.not_lt.mpr (Nat.le_add_right m i.val)
    simp only [idx, uR, hnot, ↓reduceDIte]
    exact Fin.ext (Nat.add_sub_cancel_left m i.val)
  have hCL : C uL ∈ e.image Fin.val := by
    have h1 := hC uL
    simpa only [L, hidxL, hei] using h1
  have hCR : C uR ∈ e.image Fin.val := by
    have h1 := hC uR
    simpa only [L, hidxR, hei] using h1
  rcases Finset.mem_image.mp hCL with ⟨x, hxe, hxval⟩
  rcases Finset.mem_image.mp hCR with ⟨y, hye, hyval⟩
  have hcolx : col x = 0 := by
    have hex : ∃ j : Fin m, C ⟨j.val, hlt2m j⟩ = x.val := ⟨i, hxval.symm⟩
    simp only [col, hex, ↓reduceIte]
  have hcoly : col y = 1 := by
    have hnex : ¬ ∃ j : Fin m, C ⟨j.val, hlt2m j⟩ = y.val := by
      rintro ⟨j, hj⟩
      let uJ : Fin (2 * m) := ⟨j.val, hlt2m j⟩
      have hadj : (balancedBipartite m).Adj uJ uR :=
        Or.inl ⟨j.isLt, Nat.le_add_right m i.val⟩
      exact C.valid hadj (hj.trans hyval)
    simp only [col, hnex, ↓reduceIte]
  refine ⟨x, hxe, y, hye, ?_⟩
  rw [hcolx, hcoly]
  intro h01
  cases congrArg Fin.val h01

private lemma lower_bound_hypergraph {k m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.Colorable 2) (hk : k < G.listChromaticNumber) :
    ∃ (N : ℕ) (H : Finset (Finset (Fin N))),
      H.IsUniform k ∧ ¬ H.HypergraphColorable 2 ∧ H.card ≤ m := by
  rcases hG with ⟨χ⟩
  have hncG : ¬ G.IsKChoosable k := not_isKChoosable_of_lt_listChromaticNumber hk
  simp only [SimpleGraph.IsKChoosable, not_forall] at hncG
  rcases hncG with ⟨L, hL, hnoC⟩
  let U : Finset ℕ := Finset.univ.biUnion L
  let N : ℕ := U.card
  let eU : {x // x ∈ U} ≃ Fin N := Finset.equivFin U
  let edge : Fin m → Finset (Fin N) := fun v =>
    (L v).attach.image (fun x => eU ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩)
  let H : Finset (Finset (Fin N)) := Finset.univ.image edge
  refine ⟨N, H, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨v, -, rfl⟩
    have hinj : Function.Injective
        (fun x : {a // a ∈ L v} =>
          eU ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩) := by
      intro x y hxy
      have h1 : (⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩ : {a // a ∈ U}) =
          ⟨y.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, y.2⟩⟩ := eU.injective hxy
      exact Subtype.ext (congrArg (Subtype.val (p := fun a => a ∈ U)) h1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hL v]
  · rintro ⟨c, hc⟩
    have hpick : ∀ v : Fin m, ∃ x : ℕ, ∃ hx : x ∈ L v,
        c (eU ⟨x, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩⟩) = χ v := by
      intro v
      have hvmem : edge v ∈ H := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      rcases hc (edge v) hvmem with ⟨a, ha, b, hb, hab⟩
      rcases Finset.mem_image.mp ha with ⟨xa, -, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨xb, -, rfl⟩
      have hcov : ∀ t : Fin 2,
          c (eU ⟨xa.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, xa.2⟩⟩) = t ∨
          c (eU ⟨xb.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, xb.2⟩⟩) = t := by
        intro t
        rcases fin2_eq_zero_or_one
            (c (eU ⟨xa.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, xa.2⟩⟩)) with hca | hca <;>
        rcases fin2_eq_zero_or_one
            (c (eU ⟨xb.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, xb.2⟩⟩)) with hcb | hcb <;>
        rcases fin2_eq_zero_or_one t with ht | ht
        · exact absurd (hca.trans hcb.symm) hab
        · exact absurd (hca.trans hcb.symm) hab
        · exact Or.inl (hca.trans ht.symm)
        · exact Or.inr (hcb.trans ht.symm)
        · exact Or.inr (hcb.trans ht.symm)
        · exact Or.inl (hca.trans ht.symm)
        · exact absurd (hca.trans hcb.symm) hab
        · exact absurd (hca.trans hcb.symm) hab
      rcases hcov (χ v) with hca | hcb
      · exact ⟨xa.1, xa.2, hca⟩
      · exact ⟨xb.1, xb.2, hcb⟩
    let colFun : Fin m → ℕ := fun v => Classical.choose (hpick v)
    have hcol_mem : ∀ v, colFun v ∈ L v := fun v => (Classical.choose_spec (hpick v)).1
    have hcol_c : ∀ v,
        c (eU ⟨colFun v, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hcol_mem v⟩⟩) = χ v :=
      fun v => (Classical.choose_spec (hpick v)).2
    apply hnoC
    refine ⟨Coloring.mk colFun ?_, hcol_mem⟩
    intro u v huv hEq
    have hsub : (⟨colFun u, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hcol_mem u⟩⟩ :
        {x // x ∈ U}) =
        ⟨colFun v, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hcol_mem v⟩⟩ :=
      Subtype.ext hEq
    have hχeq : χ u = χ v := by
      rw [← hcol_c u, ← hcol_c v, hsub]
    exact χ.valid huv hχeq
  · calc
      H.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp

/--
Erdős, Rubin, and Taylor [ERT80, p. 129]: for every `k ≥ 2`,
`m(k) ≤ n(k) ≤ 2 * m(k)`, where `m(k) = (Hypergraph.minChromaticEdges k 3).toNat`.
-/
theorem erdos_629.variants.property_b (k : ℕ) (hk : 2 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat ≤ n k ∧
      n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := by
  rcases exists_nonTwoColorable_minChromaticEdges hk with ⟨N, H, hu, hnc, hcard⟩
  rcases upper_bound_witness H hu hnc hcard with ⟨G₀, hG₀col, hG₀list⟩
  have hupper : n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := n_le G₀ hG₀col hG₀list
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}.Nonempty :=
    ⟨2 * (Hypergraph.minChromaticEdges k 3).toNat, G₀, hG₀col, hG₀list⟩
  rcases Nat.sInf_mem hne with ⟨G, hGcol, hGlist⟩
  rcases lower_bound_hypergraph G hGcol hGlist with ⟨N', H', hu', hnc', hcard'⟩
  have hlower : (Hypergraph.minChromaticEdges k 3).toNat ≤ n k :=
    Nat.le_trans (minChromaticEdges_three_toNat_le hk H' hu' hnc') hcard'
  exact ⟨hlower, hupper⟩

/-! ### Peg Board Point #37: `Erdos629.erdos_629.variants.n_two` -/

private def graphK24 : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => Nat.not_lt_of_ge h.2 h.1)
    (fun h => Nat.not_lt_of_ge h.1 h.2)⟩

private lemma graphK24_colorable : graphK24.Colorable 2 := by
  refine ⟨Coloring.mk (fun u => if u.val < 2 then 0 else 1) ?_⟩
  intro u v huv hEq
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hv' : ¬ v.val < 2 := Nat.not_lt.mpr hv
    simp only [hu, hv', ↓reduceIte] at hEq
    cases congrArg Fin.val hEq
  · have hu' : ¬ u.val < 2 := Nat.not_lt.mpr hu
    simp only [hu', hv, ↓reduceIte] at hEq
    cases congrArg Fin.val hEq

private lemma graphK24_not_two_choosable : ¬ graphK24.IsKChoosable 2 := by
  intro hch
  let L : Fin 6 → Finset ℕ := fun v =>
    match v.val with
    | 0 => {0, 1}
    | 1 => {2, 3}
    | 2 => {0, 2}
    | 3 => {0, 3}
    | 4 => {1, 2}
    | _ => {1, 3}
  have hL : ∀ v : Fin 6, (L v).card = 2 := by
    intro ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [L]
    | v + 6 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 6 v))
  rcases hch L hL with ⟨C, hC⟩
  have h0 : C 0 = 0 ∨ C 0 = 1 := by
    have h := hC 0
    simpa [L] using h
  have h1 : C 1 = 2 ∨ C 1 = 3 := by
    have h := hC 1
    simpa [L] using h
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · have h2 : C 2 = 0 ∨ C 2 = 2 := by simpa [L] using hC 2
    rcases h2 with h2 | h2
    · exact C.valid (Or.inl ⟨Nat.zero_lt_succ 1, le_rfl⟩ : graphK24.Adj 0 2) (h0.trans h2.symm)
    · exact C.valid (Or.inl ⟨Nat.lt_succ_self 1, le_rfl⟩ : graphK24.Adj 1 2) (h1.trans h2.symm)
  · have h3 : C 3 = 0 ∨ C 3 = 3 := by simpa [L] using hC 3
    rcases h3 with h3 | h3
    · exact C.valid (Or.inl ⟨Nat.zero_lt_succ 1, Nat.le_succ 2⟩ : graphK24.Adj 0 3) (h0.trans h3.symm)
    · exact C.valid (Or.inl ⟨Nat.lt_succ_self 1, Nat.le_succ 2⟩ : graphK24.Adj 1 3) (h1.trans h3.symm)
  · have h4 : C 4 = 1 ∨ C 4 = 2 := by simpa [L] using hC 4
    rcases h4 with h4 | h4
    · exact C.valid (Or.inl ⟨Nat.zero_lt_succ 1, Nat.le_add_right 2 2⟩ : graphK24.Adj 0 4)
        (h0.trans h4.symm)
    · exact C.valid (Or.inl ⟨Nat.lt_succ_self 1, Nat.le_add_right 2 2⟩ : graphK24.Adj 1 4)
        (h1.trans h4.symm)
  · have h5 : C 5 = 1 ∨ C 5 = 3 := by simpa [L] using hC 5
    rcases h5 with h5 | h5
    · exact C.valid (Or.inl ⟨Nat.zero_lt_succ 1, Nat.le_add_right 2 3⟩ : graphK24.Adj 0 5)
        (h0.trans h5.symm)
    · exact C.valid (Or.inl ⟨Nat.lt_succ_self 1, Nat.le_add_right 2 3⟩ : graphK24.Adj 1 5)
        (h1.trans h5.symm)

private lemma two_choosable_of_side_le_two {m : ℕ} (G : SimpleGraph (Fin m))
    (χ : G.Coloring (Fin 2)) (hm : m ≤ 5)
    (hA0 : (Finset.univ.filter (fun v : Fin m => χ v = 0)).card ≤ 2) :
    G.IsKChoosable 2 := by
  intro L hL
  let A₀ : Finset (Fin m) := Finset.univ.filter (fun v => χ v = 0)
  let A₁ : Finset (Fin m) := Finset.univ.filter (fun v => χ v = 1)
  have hA_disj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    rw [Finset.mem_filter] at hv0 hv1
    cases congrArg Fin.val (hv0.2.symm.trans hv1.2)
  have hA_union : A₀ ∪ A₁ = Finset.univ := by
    ext v
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (χ v)
  have hA_sum : A₀.card + A₁.card = m := by
    rw [← Finset.card_union_of_disjoint hA_disj, hA_union, Finset.card_univ, Fintype.card_fin]
  have hex_mem : ∀ v : Fin m, (L v).Nonempty := fun v =>
    Finset.card_pos.mp (by rw [hL v]; exact Nat.zero_lt_succ 1)
  have hex_erase : ∀ (v : Fin m) (c : ℕ), ((L v).erase c).Nonempty := by
    intro v c
    apply Finset.card_pos.mp
    have hge : 1 ≤ ((L v).erase c).card := by
      have h1 : (L v).card - 1 ≤ ((L v).erase c).card := Finset.pred_card_le_card_erase
      rw [hL v] at h1
      exact h1
    exact hge
  have hcardA0 : A₀.card = 0 ∨ A₀.card = 1 ∨ A₀.card = 2 := by
    cases h : A₀.card with
    | zero => exact Or.inl rfl
    | succ a =>
      cases a with
      | zero => exact Or.inr (Or.inl rfl)
      | succ b =>
        cases b with
        | zero => exact Or.inr (Or.inr rfl)
        | succ c =>
          rw [h] at hA0
          exact absurd hA0 (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ c))))
  rcases hcardA0 with hc0 | hc1 | hc2
  · have hno_adj : ∀ {u v : Fin m}, ¬ G.Adj u v := by
      intro u v huv
      have hu1 : χ u = 1 := by
        rcases fin2_eq_zero_or_one (χ u) with h0 | h1
        · have huA0 : u ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩
          rw [Finset.card_eq_zero.mp hc0] at huA0
          exact absurd huA0 (Finset.notMem_empty u)
        · exact h1
      have hv1 : χ v = 1 := by
        rcases fin2_eq_zero_or_one (χ v) with h0 | h1
        · have hvA0 : v ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h0⟩
          rw [Finset.card_eq_zero.mp hc0] at hvA0
          exact absurd hvA0 (Finset.notMem_empty v)
        · exact h1
      exact χ.valid huv (hu1.trans hv1.symm)
    exact ⟨Coloring.mk (fun v => Classical.choose (hex_mem v)) (fun huv => absurd huv hno_adj),
      fun v => Classical.choose_spec (hex_mem v)⟩
  · rcases Finset.card_eq_one.mp hc1 with ⟨a, ha_eq⟩
    rcases hex_mem a with ⟨c₀, hc₀⟩
    let f : Fin m → ℕ := fun v =>
      if χ v = 0 then c₀ else Classical.choose (hex_erase v c₀)
    refine ⟨Coloring.mk f ?_, ?_⟩
    · intro u v huv
      rcases fin2_eq_zero_or_one (χ u) with hu | hu <;>
      rcases fin2_eq_zero_or_one (χ v) with hv | hv
      · exact absurd (hu.trans hv.symm) (χ.valid huv)
      · have hv_ne : χ v ≠ 0 := by rw [hv]; intro h; cases congrArg Fin.val h
        simp only [f, hu, hv_ne, ↓reduceIte]
        exact (Finset.mem_erase.mp (Classical.choose_spec (hex_erase v c₀))).1.symm
      · have hu_ne : χ u ≠ 0 := by rw [hu]; intro h; cases congrArg Fin.val h
        simp only [f, hu_ne, hv, ↓reduceIte]
        exact (Finset.mem_erase.mp (Classical.choose_spec (hex_erase u c₀))).1
      · exact absurd (hu.trans hv.symm) (χ.valid huv)
    · intro v
      change f v ∈ L v
      by_cases hv : χ v = 0
      · simp only [f, hv, ↓reduceIte]
        have hvA0 : v ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [ha_eq, Finset.mem_singleton] at hvA0
        rw [hvA0]
        exact hc₀
      · simp only [f, hv, ↓reduceIte]
        exact Finset.mem_of_mem_erase (Classical.choose_spec (hex_erase v c₀))
  · rcases Finset.card_eq_two.mp hc2 with ⟨a₁, a₂, ha_ne, ha_eq⟩
    by_cases hinter : (L a₁ ∩ L a₂).Nonempty
    · rcases hinter with ⟨c₀, hc₀⟩
      rw [Finset.mem_inter] at hc₀
      let f : Fin m → ℕ := fun v =>
        if χ v = 0 then c₀ else Classical.choose (hex_erase v c₀)
      refine ⟨Coloring.mk f ?_, ?_⟩
      · intro u v huv
        rcases fin2_eq_zero_or_one (χ u) with hu | hu <;>
        rcases fin2_eq_zero_or_one (χ v) with hv | hv
        · exact absurd (hu.trans hv.symm) (χ.valid huv)
        · have hv_ne : χ v ≠ 0 := by rw [hv]; intro h; cases congrArg Fin.val h
          simp only [f, hu, hv_ne, ↓reduceIte]
          exact (Finset.mem_erase.mp (Classical.choose_spec (hex_erase v c₀))).1.symm
        · have hu_ne : χ u ≠ 0 := by rw [hu]; intro h; cases congrArg Fin.val h
          simp only [f, hu_ne, hv, ↓reduceIte]
          exact (Finset.mem_erase.mp (Classical.choose_spec (hex_erase u c₀))).1
        · exact absurd (hu.trans hv.symm) (χ.valid huv)
      · intro v
        change f v ∈ L v
        by_cases hv : χ v = 0
        · simp only [f, hv, ↓reduceIte]
          have hvA0 : v ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          rw [ha_eq, Finset.mem_insert, Finset.mem_singleton] at hvA0
          rcases hvA0 with rfl | rfl
          · exact hc₀.1
          · exact hc₀.2
        · simp only [f, hv, ↓reduceIte]
          exact Finset.mem_of_mem_erase (Classical.choose_spec (hex_erase v c₀))
    · have hdisjL : Disjoint (L a₁) (L a₂) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      let P : Finset (ℕ × ℕ) := L a₁ ×ˢ L a₂
      have hP_card : P.card = 4 := by
        rw [Finset.card_product, hL a₁, hL a₂]
      let bad : Fin m → Finset (ℕ × ℕ) := fun b =>
        P.filter (fun p => L b ⊆ {p.1, p.2})
      have hbad_le_one : ∀ b : Fin m, (bad b).card ≤ 1 := by
        intro b
        refine Finset.card_le_one.mpr ?_
        intro p hp q hq
        rw [Finset.mem_filter] at hp hq
        have hp_pair_le : ({p.1, p.2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have hq_pair_le : ({q.1, q.2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
        have hp_eq : L b = {p.1, p.2} :=
          Finset.eq_of_subset_of_card_le hp.2 (by rw [hL b]; exact hp_pair_le)
        have hq_eq : L b = {q.1, q.2} :=
          Finset.eq_of_subset_of_card_le hq.2 (by rw [hL b]; exact hq_pair_le)
        have hpq_set : ({p.1, p.2} : Finset ℕ) = {q.1, q.2} := hp_eq.symm.trans hq_eq
        have hp1_in : p.1 ∈ ({q.1, q.2} : Finset ℕ) := by
          rw [← hpq_set]; exact Finset.mem_insert_self p.1 {p.2}
        have hp2_in : p.2 ∈ ({q.1, q.2} : Finset ℕ) := by
          rw [← hpq_set]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
        have hp1L1 : p.1 ∈ L a₁ := (Finset.mem_product.mp hp.1).1
        have hp2L2 : p.2 ∈ L a₂ := (Finset.mem_product.mp hp.1).2
        have hq1L1 : q.1 ∈ L a₁ := (Finset.mem_product.mp hq.1).1
        have hq2L2 : q.2 ∈ L a₂ := (Finset.mem_product.mp hq.1).2
        have h1 : p.1 = q.1 := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hp1_in
          rcases hp1_in with h | h
          · exact h
          · exact absurd (h ▸ hq2L2) (Finset.disjoint_left.mp hdisjL hp1L1)
        have h2 : p.2 = q.2 := by
          rw [Finset.mem_insert, Finset.mem_singleton] at hp2_in
          rcases hp2_in with h | h
          · exact absurd (h ▸ hp2L2) (Finset.disjoint_left.mp hdisjL hq1L1)
          · exact h
        exact Prod.ext h1 h2
      have hA1_le : A₁.card ≤ 3 := by
        rw [hc2] at hA_sum
        have hle5 : 2 + A₁.card ≤ 2 + 3 := by rw [hA_sum]; exact hm
        exact Nat.le_of_add_le_add_left hle5
      have hbiUnion_lt : (A₁.biUnion bad).card < P.card := by
        rw [hP_card]
        calc
          (A₁.biUnion bad).card ≤ ∑ b ∈ A₁, (bad b).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ A₁, 1 := Finset.sum_le_sum fun b _ => hbad_le_one b
          _ = A₁.card := by simp
          _ ≤ 3 := hA1_le
          _ < 4 := Nat.lt_succ_self 3
      have hgood_ne : (P \ A₁.biUnion bad).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hbiUnion_lt
      rcases hgood_ne with ⟨⟨c₁, c₂⟩, hgood⟩
      rw [Finset.mem_sdiff] at hgood
      have hc1_mem : c₁ ∈ L a₁ := (Finset.mem_product.mp hgood.1).1
      have hc2_mem : c₂ ∈ L a₂ := (Finset.mem_product.mp hgood.1).2
      have hpick_b : ∀ b : Fin m, χ b = 1 → ∃ cb ∈ L b, cb ≠ c₁ ∧ cb ≠ c₂ := by
        intro b hb
        have hbA1 : b ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
        have hnotbad : (c₁, c₂) ∉ bad b := fun hmem =>
          hgood.2 (Finset.mem_biUnion.mpr ⟨b, hbA1, hmem⟩)
        have hnsub : ¬ (L b ⊆ {c₁, c₂}) := fun hsub =>
          hnotbad (Finset.mem_filter.mpr ⟨hgood.1, hsub⟩)
        rw [Finset.not_subset] at hnsub
        rcases hnsub with ⟨cb, hcb_mem, hcb_not⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcb_not
        exact ⟨cb, hcb_mem, hcb_not.1, hcb_not.2⟩
      let f : Fin m → ℕ := fun v =>
        if v = a₁ then c₁
        else if v = a₂ then c₂
        else if hv : χ v = 1 then Classical.choose (hpick_b v hv)
        else 0
      have hv_in_A0 : ∀ v : Fin m, χ v = 0 → v = a₁ ∨ v = a₂ := by
        intro v hv
        have hvA0 : v ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [ha_eq, Finset.mem_insert, Finset.mem_singleton] at hvA0
        exact hvA0
      have ha1_col : χ a₁ = 0 := by
        have h : a₁ ∈ A₀ := by rw [ha_eq]; exact Finset.mem_insert_self a₁ {a₂}
        exact (Finset.mem_filter.mp h).2
      have ha2_col : χ a₂ = 0 := by
        have h : a₂ ∈ A₀ := by rw [ha_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
        exact (Finset.mem_filter.mp h).2
      have hf_on_1 : ∀ v : Fin m, ∀ hv : χ v = 1, f v = Classical.choose (hpick_b v hv) := by
        intro v hv
        have hne1 : v ≠ a₁ := fun hEq => by
          have h01 : (1 : Fin 2) = 0 := hv.symm.trans (hEq ▸ ha1_col)
          cases congrArg Fin.val h01
        have hne2 : v ≠ a₂ := fun hEq => by
          have h01 : (1 : Fin 2) = 0 := hv.symm.trans (hEq ▸ ha2_col)
          cases congrArg Fin.val h01
        simp only [f, hne1, hne2, hv, ↓reduceIte, ↓reduceDIte]
      refine ⟨Coloring.mk f ?_, ?_⟩
      · intro u v huv
        rcases fin2_eq_zero_or_one (χ u) with hu | hu <;>
        rcases fin2_eq_zero_or_one (χ v) with hv | hv
        · exact absurd (hu.trans hv.symm) (χ.valid huv)
        · rw [hf_on_1 v hv]
          have hspec := Classical.choose_spec (hpick_b v hv)
          rcases hv_in_A0 u hu with rfl | rfl
          · simp only [f, ↓reduceIte]
            exact hspec.2.1.symm
          · simp only [f, ha_ne.symm, ↓reduceIte]
            exact hspec.2.2.symm
        · rw [hf_on_1 u hu]
          have hspec := Classical.choose_spec (hpick_b u hu)
          rcases hv_in_A0 v hv with rfl | rfl
          · simp only [f, ↓reduceIte]
            exact hspec.2.1
          · simp only [f, ha_ne.symm, ↓reduceIte]
            exact hspec.2.2
        · exact absurd (hu.trans hv.symm) (χ.valid huv)
      · intro v
        change f v ∈ L v
        rcases fin2_eq_zero_or_one (χ v) with hv | hv
        · rcases hv_in_A0 v hv with rfl | rfl
          · simp only [f, ↓reduceIte]; exact hc1_mem
          · simp only [f, ha_ne.symm, ↓reduceIte]; exact hc2_mem
        · rw [hf_on_1 v hv]
          exact (Classical.choose_spec (hpick_b v hv)).1

private lemma two_choosable_of_card_le_five {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.Colorable 2) (hm : m ≤ 5) : G.IsKChoosable 2 := by
  rcases hG with ⟨χ⟩
  let A₀ : Finset (Fin m) := Finset.univ.filter (fun v => χ v = 0)
  let A₁ : Finset (Fin m) := Finset.univ.filter (fun v => χ v = 1)
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    rw [Finset.mem_filter] at hv0 hv1
    cases congrArg Fin.val (hv0.2.symm.trans hv1.2)
  have hunion : A₀ ∪ A₁ = Finset.univ := by
    ext v
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fin2_eq_zero_or_one (χ v)
  have hsum : A₀.card + A₁.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases h0 : A₀.card ≤ 2
  · exact two_choosable_of_side_le_two G χ hm h0
  · have h1 : A₁.card ≤ 2 := by
      have hgt : 3 ≤ A₀.card := Nat.not_le.mp h0
      by_contra h1gt
      have h31 : 3 ≤ A₁.card := Nat.not_le.mp h1gt
      have h6 : 6 ≤ m := by
        rw [← hsum]
        exact Nat.add_le_add hgt h31
      exact Nat.not_le.mpr (Nat.lt_succ_self 5) (Nat.le_trans h6 hm)
    let χ' : G.Coloring (Fin 2) :=
      Coloring.mk (fun v => if χ v = 0 then 1 else 0) (by
        intro u v huv hEq
        rcases fin2_eq_zero_or_one (χ u) with hu | hu <;>
        rcases fin2_eq_zero_or_one (χ v) with hv | hv
        · exact χ.valid huv (hu.trans hv.symm)
        · have hv_ne : χ v ≠ 0 := by rw [hv]; intro h; cases congrArg Fin.val h
          simp only [hu, hv_ne, ↓reduceIte] at hEq
          cases congrArg Fin.val hEq
        · have hu_ne : χ u ≠ 0 := by rw [hu]; intro h; cases congrArg Fin.val h
          simp only [hu_ne, hv, ↓reduceIte] at hEq
          cases congrArg Fin.val hEq
        · exact χ.valid huv (hu.trans hv.symm))
    have hA0' : (Finset.univ.filter (fun v : Fin m => χ' v = 0)).card ≤ 2 := by
      have heq : Finset.univ.filter (fun v : Fin m => χ' v = 0) = A₁ := by
        ext v
        simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, χ', Coloring.mk]
        rcases fin2_eq_zero_or_one (χ v) with h | h <;> simp [h]
      rw [heq]
      exact h1
    exact two_choosable_of_side_le_two G χ' hm hA0'

/--
Erdős, Rubin, and Taylor [ERT80] proved `n 2 = 6`.
-/
theorem erdos_629.variants.n_two : n 2 = 6 := by
  have hK24 : 2 < graphK24.listChromaticNumber :=
    lt_listChromaticNumber_of_not_isKChoosable graphK24_not_two_choosable
  have hupper : n 2 ≤ 6 := n_le graphK24 graphK24_colorable hK24
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ 2 < G.listChromaticNumber}.Nonempty :=
    ⟨6, graphK24, graphK24_colorable, hK24⟩
  rcases Nat.sInf_mem hne with ⟨G, hGcol, hGlist⟩
  have hlower : 6 ≤ n 2 := by
    by_contra hlt
    have hle5 : n 2 ≤ 5 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    exact not_isKChoosable_of_lt_listChromaticNumber hGlist
      (two_choosable_of_card_le_five G hGcol hle5)
  exact Nat.le_antisymm hupper hlower

end Erdos629
