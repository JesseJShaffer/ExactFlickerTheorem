import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# PegBoard #103 — Universal Matching Floor and Exact `r ∈ {1, 2}` Closure of TxGraffiti Conjecture 3

Addresses the genuinely **OPEN** `FormalConjectures` problem
`Arxiv.«2507.17780».tx_graffiti_conjecture_3` (Davila–Brimkov–Pepper,
*In Reverie Together*, arXiv:2507.17780):
for every finite `r`-regular graph `G` (`r ≥ 1`),
`i(G) ≤ μ*(G)`,
where `i(G)` is the independent domination number and `μ*(G)` is the saturation
number (minimum cardinality of a maximal matching).

## Main Unconditional Results (Pure `ℕ` / `Finset`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Universal `r`-Regular Saturation Floor (`regular_saturationNumber_floor`):**
   For every `r`-regular finite graph `G` (`r ≥ 1`),
   `r * Fintype.card V ≤ (4 * r - 2) * saturationNumber G`.
2. **Bipartite Regular Saturation Floor (`bipartite_regular_saturationNumber_floor`):**
   For any balanced bipartition (`2 * A.card = Fintype.card V`) of an `r`-regular graph,
   `r * A.card ≤ (2 * r - 1) * saturationNumber G`.
3. **Subcubic-No-Isolates Half-Bound (`exists_indepDom_le_half_of_deg_one_two`):**
   Every vertex subset `W` whose induced subgraph has `1 ≤ deg_W(w) ≤ 2` for all `w ∈ W`
   admits an independent dominating set `I ⊆ W` with `2 * I.card ≤ W.card`.
4. **Full Unconditional Closure for ALL `1`-Regular and `2`-Regular Finite Graphs
   (`tx_graffiti_3_one_regular`, `tx_graffiti_3_two_regular`, `tx_graffiti_3_deg_le_two`):**
   For every finite `r`-regular graph `G` with `1 ≤ r ≤ 2`,
   `indepDominationNumber G ≤ saturationNumber G`.

## Honest Scope Note
TxGraffiti Conjecture 3 remains **OPEN** for regular degrees `r ≥ 3`.
-/

namespace PegBoard103TxGraffiti3

open SimpleGraph

/-! ### Verbatim Definitions Matching `FormalConjecturesForMathlib` -/

def IsDominating {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

structure IsNIndepDominatingSet {V : Type*} (G : SimpleGraph V) (n : ℕ) (D : Finset V) : Prop where
  isIndep : G.IsIndepSet (D : Set V)
  isDominating : IsDominating G (D : Set V)
  card_eq : D.card = n

noncomputable def indepDominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Finset V, IsNIndepDominatingSet G n D}

def IsEdgeMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

def IsMaximalEdgeMatching {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    Prop :=
  IsEdgeMatching G M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsEdgeMatching G (insert e M)

noncomputable def saturationNumber {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = n}

def matchedVerts {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

def unmatchedVerts {V : Type*} [Fintype V] [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ \ matchedVerts M

/-! ### Part 1: Matching Basics and Universal `r`-Regular / Bipartite Floors -/

theorem exists_maximalEdgeMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M := by
  have hex : ∀ k : ℕ, ∀ M : Finset (Sym2 V), IsEdgeMatching G M →
      G.edgeFinset.card - M.card ≤ k →
      ∃ M' : Finset (Sym2 V), IsMaximalEdgeMatching G M' := by
    intro k
    induction k with
    | zero =>
      intro M hM hle
      refine ⟨M, hM, ?_⟩
      intro e he hnotM hIns
      have hsub : insert e M ⊆ G.edgeFinset := fun f hf => G.mem_edgeFinset.mpr (hIns.1 f hf)
      have hcard_ins : (insert e M).card ≤ G.edgeFinset.card := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotM] at hcard_ins
      have hMle : M.card ≤ G.edgeFinset.card :=
        Finset.card_le_card (fun f hf => G.mem_edgeFinset.mpr (hM.1 f hf))
      have hdiff0 : G.edgeFinset.card - M.card = 0 := Nat.le_zero.mp hle
      have := Nat.sub_add_cancel hMle
      linarith
    | succ k ih =>
      intro M hM hle
      by_cases hmax : ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsEdgeMatching G (insert e M)
      · exact ⟨M, hM, hmax⟩
      · push Not at hmax
        rcases hmax with ⟨e, _, hnotM, hIns⟩
        have hsub : insert e M ⊆ G.edgeFinset := fun f hf => G.mem_edgeFinset.mpr (hIns.1 f hf)
        have hcard_ins : (insert e M).card ≤ G.edgeFinset.card := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotM] at hcard_ins
        have hdrop : G.edgeFinset.card - (insert e M).card ≤ k := by
          rw [Finset.card_insert_of_notMem hnotM]
          have h1 := Nat.sub_add_cancel hcard_ins
          have h2 := Nat.sub_add_cancel (show M.card ≤ G.edgeFinset.card by linarith)
          linarith
        exact ih (insert e M) hIns hdrop
  exact hex G.edgeFinset.card ∅ ⟨by simp, by simp⟩ (Nat.sub_le _ _)

theorem exists_min_maximalEdgeMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = saturationNumber G := by
  obtain ⟨M₀, hM₀⟩ := exists_maximalEdgeMatching G
  have hne : {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = n}.Nonempty :=
    ⟨M₀.card, M₀, hM₀, rfl⟩
  exact Nat.sInf_mem hne

theorem indepDominationNumber_le_card {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (hInd : G.IsIndepSet (D : Set V)) (hDom : IsDominating G (D : Set V)) :
    indepDominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hInd, hDom, rfl⟩

theorem mem_matchedVerts_iff {V : Type*} [DecidableEq V] {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchedVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchedVerts, Sym2.mem_toFinset]

theorem card_matchedVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (matchedVerts M).card = 2 * M.card := by
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    rcases hM.2 e₁ he₁ e₂ he₂ with rfl | hno
    · exact hne rfl
    · exact hno v ⟨hv₁, hv₂⟩
  have hcard2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he =>
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 e he))
  calc
    (matchedVerts M).card = ∑ e ∈ M, e.toFinset.card := Finset.card_biUnion hdisj
    _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl hcard2
    _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem exists_matching_partner {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) {w : V} (hw : w ∈ matchedVerts M) :
    ∃ w' : V, w' ∈ matchedVerts M ∧ G.Adj w w' ∧ s(w, w') ∈ M ∧
      ∀ e ∈ M, w ∈ e → e = s(w, w') := by
  obtain ⟨e, heM, hwe⟩ := mem_matchedVerts_iff.mp hw
  obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hwe
  have hadj : G.Adj w w' := G.mem_edgeSet.mp (hM.1 s(w, w') heM)
  have hw' : w' ∈ matchedVerts M :=
    mem_matchedVerts_iff.mpr ⟨s(w, w'), heM, Sym2.mem_mk_right w w'⟩
  refine ⟨w', hw', hadj, heM, ?_⟩
  intro f hf hwf
  rcases hM.2 f hf s(w, w') heM with rfl | hno
  · rfl
  · exact (hno w ⟨hwf, Sym2.mem_mk_left w w'⟩).elim

theorem unmatchedVerts_isIndep {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMaximalEdgeMatching G M) :
    G.IsIndepSet (unmatchedVerts M : Set V) := by
  intro u hu v hv _ hadj
  have huU : u ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).2
  have hvU : v ∉ matchedVerts M := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).2
  have heG : s(u, v) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  have heNotM : s(u, v) ∉ M := fun hmem =>
    huU (mem_matchedVerts_iff.mpr ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩)
  apply hM.2 s(u, v) heG heNotM
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heM
    · exact heG
    · exact hM.1.1 e heM
  · intro e₁ he₁ e₂ he₂
    rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂M
    · exact Or.inl rfl
    · refine Or.inr fun x ⟨hx1, hx2⟩ => ?_
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl
      · exact huU (mem_matchedVerts_iff.mpr ⟨e₂, he₂M, hx2⟩)
      · exact hvU (mem_matchedVerts_iff.mpr ⟨e₂, he₂M, hx2⟩)
    · refine Or.inr fun x ⟨hx1, hx2⟩ => ?_
      rcases Sym2.mem_iff.mp hx2 with rfl | rfl
      · exact huU (mem_matchedVerts_iff.mpr ⟨e₁, he₁M, hx1⟩)
      · exact hvU (mem_matchedVerts_iff.mpr ⟨e₁, he₁M, hx1⟩)
    · exact hM.1.2 e₁ he₁M e₂ he₂M

private theorem sum_adj_filter_comm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card =
      ∑ w ∈ B, (A.filter (fun u => G.Adj w u)).card := by
  have hL : ∑ u ∈ A, (B.filter (fun w => G.Adj u w)).card =
      ∑ u ∈ A, ∑ w ∈ B, if G.Adj u w then 1 else 0 :=
    Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
  have hR : ∑ w ∈ B, (A.filter (fun u => G.Adj w u)).card =
      ∑ w ∈ B, ∑ u ∈ A, if G.Adj w u then 1 else 0 :=
    Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj u w
  · simp [h, h.symm]
  · have h' : ¬ G.Adj w u := fun hwu => h hwu.symm
    simp [h, h']

/-- **Universal `r`-Regular Saturation Floor:**
For every `r`-regular finite graph `G` (`r ≥ 1`),
`r * |V| ≤ (4 * r - 2) * μ*(G)`. -/
theorem regular_saturationNumber_floor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r) :
    r * Fintype.card V ≤ (4 * r - 2) * saturationNumber G := by
  obtain ⟨M, hM, hMcard⟩ := exists_min_maximalEdgeMatching G
  have hU_ind : G.IsIndepSet (unmatchedVerts M : Set V) := unmatchedVerts_isIndep hM
  have hcardV : (matchedVerts M).card + (unmatchedVerts M).card = Fintype.card V := by
    rw [unmatchedVerts, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ]
  have hcardM : (matchedVerts M).card = 2 * M.card := card_matchedVerts hM.1
  have hLHS : ∑ u ∈ unmatchedVerts M, ((matchedVerts M).filter (fun w => G.Adj u w)).card =
      r * (unmatchedVerts M).card := by
    have hpt : ∀ u ∈ unmatchedVerts M,
        ((matchedVerts M).filter (fun w => G.Adj u w)).card = r := by
      intro u hu
      have heq : (matchedVerts M).filter (fun w => G.Adj u w) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
        intro huw
        by_contra hnotM
        exact hU_ind (Finset.mem_coe.mpr hu)
          (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnotM⟩)) huw.ne huw
      rw [heq, G.card_neighborFinset_eq_degree, hReg u]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hRHS : ∑ w ∈ matchedVerts M, ((unmatchedVerts M).filter (fun u => G.Adj w u)).card ≤
      (r - 1) * (matchedVerts M).card := by
    have hpt : ∀ w ∈ matchedVerts M,
        ((unmatchedVerts M).filter (fun u => G.Adj w u)).card ≤ r - 1 := by
      intro w hw
      obtain ⟨w', hw'M, hww', _, _⟩ := exists_matching_partner hM.1 hw
      have hsub : (unmatchedVerts M).filter (fun u => G.Adj w u) ⊆
          (G.neighborFinset w).erase w' := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huU, hwu⟩
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hw'M), (G.mem_neighborFinset w u).mpr hwu⟩
      calc
        ((unmatchedVerts M).filter (fun u => G.Adj w u)).card
            ≤ ((G.neighborFinset w).erase w').card := Finset.card_le_card hsub
        _ = (G.neighborFinset w).card - 1 :=
          Finset.card_erase_of_mem ((G.mem_neighborFinset w w').mpr hww')
        _ = r - 1 := by rw [G.card_neighborFinset_eq_degree, hReg w]
    calc
      ∑ w ∈ matchedVerts M, ((unmatchedVerts M).filter (fun u => G.Adj w u)).card
          ≤ ∑ _w ∈ matchedVerts M, (r - 1) := Finset.sum_le_sum hpt
      _ = (r - 1) * (matchedVerts M).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomm := sum_adj_filter_comm G (unmatchedVerts M) (matchedVerts M)
  rw [hLHS] at hcomm
  have hineq : r * (unmatchedVerts M).card ≤ (r - 1) * (2 * M.card) := by
    rw [hcomm, ← hcardM]; exact hRHS
  have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have h4r : (4 * r - 2) + 2 = 4 * r := Nat.sub_add_cancel (by linarith)
  have hmul : (4 * r - 2) * M.card = 2 * r * M.card + (r - 1) * (2 * M.card) := by
    have h1 : (4 * r - 2) * M.card + 2 * M.card = 4 * r * M.card := by
      rw [← add_mul, h4r]
    have h2 : (r - 1) * (2 * M.card) + 2 * M.card = 2 * r * M.card := by
      have : (r - 1) * (2 * M.card) + 1 * (2 * M.card) = ((r - 1) + 1) * (2 * M.card) :=
        (add_mul (r - 1) 1 (2 * M.card)).symm
      rw [one_mul, hr1] at this
      linarith
    linarith
  rw [← hMcard, hmul, ← hcardV, hcardM, mul_add]
  linarith

/-- **Bipartite Regular Saturation Floor:**
For any balanced bipartition (`2 * A.card = |V|`) of an `r`-regular graph (`r ≥ 1`),
`r * |A| ≤ (2 * r - 1) * μ*(G)`. -/
theorem bipartite_regular_saturationNumber_floor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : ∀ v : V, G.degree v = r) (hr : 1 ≤ r)
    {A : Finset V} (hBal : 2 * A.card = Fintype.card V) :
    r * A.card ≤ (2 * r - 1) * saturationNumber G := by
  have h := regular_saturationNumber_floor (G := G) hReg hr
  rw [← hBal] at h
  have h2r : 4 * r - 2 = 2 * (2 * r - 1) := by
    have h1 : (2 * r - 1) + 1 = 2 * r := Nat.sub_add_cancel (by linarith)
    have h2 : (4 * r - 2) + 2 = 4 * r := Nat.sub_add_cancel (by linarith)
    linarith
  rw [h2r] at h
  linarith

/-! ### Part 2: Pure-Finset Half-Bound for Induced Subgraphs with `1 ≤ deg_W ≤ 2` -/

private def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (u : V) :
    Finset V :=
  W.filter (fun w => G.Adj u w)

private theorem mem_degIn {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Finset V} {u w : V} :
    w ∈ degIn G W u ↔ w ∈ W ∧ G.Adj u w := by
  simp [degIn]

private theorem degIn_mono {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {W' W : Finset V} (hsub : W' ⊆ W) (u : V) :
    degIn G W' u ⊆ degIn G W u := fun _ hw =>
  mem_degIn.mpr ⟨hsub (mem_degIn.mp hw).1, (mem_degIn.mp hw).2⟩

private theorem degIn_sdiff_eq_of_no_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W R : Finset V} {w : V}
    (hno : ∀ r ∈ R, ¬ G.Adj r w) :
    degIn G (W \ R) w = degIn G W w := by
  ext z
  simp only [mem_degIn, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨hzW, _⟩, hadj⟩ => ⟨hzW, hadj⟩,
    fun ⟨hzW, hadj⟩ => ⟨⟨hzW, fun hzR => hno z hzR hadj.symm⟩, hadj⟩⟩

private theorem not_adj_of_two_other_nbrs {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {x a b w : V}
    (hdeg : (degIn G W x).card ≤ 2)
    (haW : a ∈ W) (hbW : b ∈ W) (hwW : w ∈ W)
    (hxa : G.Adj x a) (hxb : G.Adj x b)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    ¬ G.Adj x w := by
  intro hxw
  have hsub : ({a, b, w} : Finset V) ⊆ degIn G W x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact mem_degIn.mpr ⟨haW, hxa⟩
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · exact mem_degIn.mpr ⟨hbW, hxb⟩
      · rw [Finset.mem_singleton.mp hz3]
        exact mem_degIn.mpr ⟨hwW, hxw⟩
  have hcard : ({a, b, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hwb.symm]
    · simp [hab, hwa.symm]
  have hle := Finset.card_le_card hsub
  linarith

private theorem isIndepSet_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u y : V} (hno : ¬ G.Adj u y) :
    G.IsIndepSet (({u, y} : Finset V) : Set V) := by
  intro p hp q hq hpq hadj
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hp) with rfl | hpy <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hqy
  · exact hpq rfl
  · rw [Finset.mem_singleton.mp hqy] at hadj; exact hno hadj
  · rw [Finset.mem_singleton.mp hpy] at hadj; exact hno hadj.symm
  · rw [Finset.mem_singleton.mp hpy, Finset.mem_singleton.mp hqy] at hpq; exact hpq rfl

private def closedNbr {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (u : V) : Finset V :=
  insert u (degIn G W u)

private theorem card_closedNbr {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {u : V} :
    (closedNbr G W u).card = (degIn G W u).card + 1 :=
  Finset.card_insert_of_notMem (fun h => G.loopless.irrefl u (mem_degIn.mp h).2)

private theorem closedNbr_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Finset V} {u : V} (hu : u ∈ W) :
    closedNbr G W u ⊆ W := fun _ hw =>
  (Finset.mem_insert.mp hw).elim (fun h => h ▸ hu) (fun h => (mem_degIn.mp h).1)

/-- **Subcubic-No-Isolates Half-Bound:**
If every vertex `w ∈ W` has `1 ≤ (degIn G W w).card ≤ 2`, then there exists a subset
`I ⊆ W` which is independent in `G`, dominates every vertex of `W`, and satisfies
`2 * I.card ≤ W.card`. -/
theorem exists_indepDom_le_half_of_deg_one_two {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ W : Finset V, W.card = n →
      (∀ w ∈ W, 1 ≤ (degIn G W w).card ∧ (degIn G W w).card ≤ 2) →
      ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
        (∀ w ∈ W, w ∈ I ∨ ∃ x ∈ I, G.Adj w x) ∧
        2 * I.card ≤ W.card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W hWcard hdeg
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · exact ⟨∅, Finset.empty_subset _, by simp [SimpleGraph.IsIndepSet], by simp, by simp⟩
    · have hcombine : ∀ (P R : Finset V),
          P ⊆ R → R ⊆ W →
          G.IsIndepSet (P : Set V) →
          (∀ w ∈ R, w ∈ P ∨ ∃ x ∈ P, G.Adj w x) →
          (∀ p ∈ P, ∀ w ∈ W \ R, ¬ G.Adj p w) →
          2 * P.card ≤ R.card → 1 ≤ R.card →
          (∀ w ∈ W \ R, 1 ≤ (degIn G (W \ R) w).card ∧ (degIn G (W \ R) w).card ≤ 2) →
          ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
            (∀ w ∈ W, w ∈ I ∨ ∃ x ∈ I, G.Adj w x) ∧ 2 * I.card ≤ W.card := by
        intro P R hPR hRW hPind hPdom hPno hPcard hRpos hW'deg
        let W' := W \ R
        have hsplit : W'.card + R.card = W.card := Finset.card_sdiff_add_card_eq_card hRW
        obtain ⟨I', hI'sub, hI'ind, hI'dom, hI'card⟩ := ih W'.card (by linarith) W' rfl hW'deg
        have hdisj : Disjoint P I' := Finset.disjoint_left.mpr fun z hzP hzI' =>
          (Finset.mem_sdiff.mp (hI'sub hzI')).2 (hPR hzP)
        refine ⟨P ∪ I', Finset.union_subset (Finset.Subset.trans hPR hRW)
          (Finset.Subset.trans hI'sub Finset.sdiff_subset), ?_, ?_, ?_⟩
        · intro x hx y hy hxy hadj
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxP | hxI' <;>
            rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyP | hyI'
          · exact hPind (Finset.mem_coe.mpr hxP) (Finset.mem_coe.mpr hyP) hxy hadj
          · exact hPno x hxP y (hI'sub hyI') hadj
          · exact hPno y hyP x (hI'sub hxI') hadj.symm
          · exact hI'ind (Finset.mem_coe.mpr hxI') (Finset.mem_coe.mpr hyI') hxy hadj
        · intro w hw
          by_cases hwR : w ∈ R
          · rcases hPdom w hwR with hwP | ⟨x, hxP, hwx⟩
            · exact Or.inl (Finset.mem_union_left I' hwP)
            · exact Or.inr ⟨x, Finset.mem_union_left I' hxP, hwx⟩
          · rcases hI'dom w (Finset.mem_sdiff.mpr ⟨hw, hwR⟩) with hwI' | ⟨x, hxI', hwx⟩
            · exact Or.inl (Finset.mem_union_right P hwI')
            · exact Or.inr ⟨x, Finset.mem_union_right P hxI', hwx⟩
        · rw [Finset.card_union_of_disjoint hdisj]; linarith
      -- Helper for a single-center step `P = {u}`, `R = closedNbr G W u`.
      have hsingle : ∀ u ∈ W, 2 ≤ (closedNbr G W u).card →
          (∀ w ∈ W \ closedNbr G W u, 1 ≤ (degIn G (W \ closedNbr G W u) w).card) →
          ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
            (∀ w ∈ W, w ∈ I ∨ ∃ x ∈ I, G.Adj w x) ∧ 2 * I.card ≤ W.card := by
        intro u huW hRge2 hnoIso
        apply hcombine {u} (closedNbr G W u)
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u _)
        · exact closedNbr_subset huW
        · simp [SimpleGraph.IsIndepSet]
        · intro w hwR
          rcases Finset.mem_insert.mp hwR with rfl | hwD
          · exact Or.inl (Finset.mem_singleton_self w)
          · exact Or.inr ⟨u, Finset.mem_singleton_self u, (mem_degIn.mp hwD).2.symm⟩
        · intro p hp w hw hadj
          rw [Finset.mem_singleton.mp hp] at hadj
          rcases Finset.mem_sdiff.mp hw with ⟨hwW, hwNotR⟩
          exact hwNotR (Finset.mem_insert_of_mem (mem_degIn.mpr ⟨hwW, hadj⟩))
        · rw [Finset.card_singleton]; linarith
        · linarith
        · intro w hw
          exact ⟨hnoIso w hw,
            le_trans (Finset.card_le_card (degIn_mono Finset.sdiff_subset w))
              (hdeg w (Finset.mem_sdiff.mp hw).1).2⟩
      -- Helper for a closed 4-vertex component step `P = {u, y}`, `R = insert y (closedNbr G W u)`.
      have hfour : ∀ (u y : V), u ∈ W → y ∈ W \ closedNbr G W u →
          (closedNbr G W u).card = 3 →
          (∀ r ∈ insert y (closedNbr G W u), ∀ w ∈ W \ insert y (closedNbr G W u), ¬ G.Adj r w) →
          ∃ I : Finset V, I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧
            (∀ w ∈ W, w ∈ I ∨ ∃ x ∈ I, G.Adj w x) ∧ 2 * I.card ≤ W.card := by
        intro u y huW hyW0 hR3 hclosed
        have hyW : y ∈ W := (Finset.mem_sdiff.mp hyW0).1
        have hyNotR : y ∉ closedNbr G W u := (Finset.mem_sdiff.mp hyW0).2
        have hu_ne_y : u ≠ y := fun h => hyNotR (h ▸ Finset.mem_insert_self u _)
        have hyu : ¬ G.Adj u y := fun hadj =>
          hyNotR (Finset.mem_insert_of_mem (mem_degIn.mpr ⟨hyW, hadj⟩))
        let R₁ := insert y (closedNbr G W u)
        have hR1card : R₁.card = 4 := by rw [Finset.card_insert_of_notMem hyNotR, hR3]
        apply hcombine {u, y} R₁
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzy
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self z _)
          · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_insert_self y _
        · exact Finset.insert_subset hyW (closedNbr_subset huW)
        · exact isIndepSet_pair hyu
        · intro w hwR1
          rcases Finset.mem_insert.mp hwR1 with rfl | hwR0
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
          · rcases Finset.mem_insert.mp hwR0 with rfl | hwD
            · exact Or.inl (Finset.mem_insert_self w _)
            · exact Or.inr ⟨u, Finset.mem_insert_self u _, (mem_degIn.mp hwD).2.symm⟩
        · intro p hp w hw
          refine hclosed p ?_ w hw
          rcases Finset.mem_insert.mp hp with rfl | hpy
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self p _)
          · rw [Finset.mem_singleton.mp hpy]; exact Finset.mem_insert_self y _
        · rw [Finset.card_pair hu_ne_y, hR1card]
        · linarith
        · intro w hw
          rw [degIn_sdiff_eq_of_no_adj (fun r hr => hclosed r hr w hw)]
          exact hdeg w (Finset.mem_sdiff.mp hw).1
      -- Main case split: leaf exists vs every vertex has degree 2 in `W`.
      by_cases hleaf : ∃ v ∈ W, (degIn G W v).card = 1
      · obtain ⟨v, hvW, hvdeg1⟩ := hleaf
        obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hvdeg1
        have hu_mem : u ∈ degIn G W v := by rw [huEq]; exact Finset.mem_singleton_self u
        rcases mem_degIn.mp hu_mem with ⟨huW, hvu⟩
        have hv_in_u : v ∈ degIn G W u := mem_degIn.mpr ⟨hvW, hvu.symm⟩
        let R₀ := closedNbr G W u
        let W₀ := W \ R₀
        have hu_no_W0 : ∀ w ∈ W₀, ¬ G.Adj u w := fun w hw hadj =>
          (Finset.mem_sdiff.mp hw).2
            (Finset.mem_insert_of_mem (mem_degIn.mpr ⟨(Finset.mem_sdiff.mp hw).1, hadj⟩))
        have hv_no_W0 : ∀ w ∈ W₀, ¬ G.Adj v w := fun w hw hvw => by
          rcases Finset.mem_sdiff.mp hw with ⟨hwW, hwNotR⟩
          have hw_eq_u : w = u := Finset.mem_singleton.mp
            (huEq ▸ mem_degIn.mpr ⟨hwW, hvw⟩)
          exact hwNotR (hw_eq_u ▸ Finset.mem_insert_self u _)
        by_cases hiso : ∃ y ∈ W₀, (degIn G W₀ y).card = 0
        · obtain ⟨y, hyW0, hydeg0⟩ := hiso
          have hyW : y ∈ W := (Finset.mem_sdiff.mp hyW0).1
          have hyNotR : y ∉ R₀ := (Finset.mem_sdiff.mp hyW0).2
          have hy_nbr_in_R0 : ∀ z ∈ degIn G W y, z ∈ R₀ := by
            intro z hz
            by_contra hzNotR
            have hpos : 0 < (degIn G W₀ y).card :=
              Finset.card_pos.mpr ⟨z, mem_degIn.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_degIn.mp hz).1, hzNotR⟩,
                (mem_degIn.mp hz).2⟩⟩
            linarith
          have hy_has_nbr : ∃ x ∈ degIn G W u, x ≠ v ∧ G.Adj x y := by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by linarith [(hdeg y hyW).1] : 0 < (degIn G W y).card)
            have hzR := hy_nbr_in_R0 z hz
            rcases Finset.mem_insert.mp hzR with rfl | hzD
            · exact (hu_no_W0 y hyW0 (mem_degIn.mp hz).2.symm).elim
            · have hzv : z ≠ v := fun h => hv_no_W0 y hyW0 (h ▸ (mem_degIn.mp hz).2.symm)
              exact ⟨z, hzD, hzv, (mem_degIn.mp hz).2.symm⟩
          obtain ⟨x, hx_in_u, hxv, hxy⟩ := hy_has_nbr
          rcases mem_degIn.mp hx_in_u with ⟨hxW, hux⟩
          have hdu_sub : ({v, x} : Finset V) ⊆ degIn G W u := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzx
            · exact hv_in_u
            · rw [Finset.mem_singleton.mp hzx]; exact hx_in_u
          have hdu_eq : degIn G W u = {v, x} :=
            (Finset.eq_of_subset_of_card_le hdu_sub
              (by rw [Finset.card_pair hxv.symm]; exact (hdeg u huW).2)).symm
          have hR3 : R₀.card = 3 := by rw [card_closedNbr, hdu_eq, Finset.card_pair hxv.symm]
          have hR_eq : R₀ = {u, v, x} := by simp [R₀, closedNbr, hdu_eq]
          apply hfour u y huW hyW0 hR3
          intro r hr w hw
          have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
          have hwW0 : w ∈ W₀ := Finset.mem_sdiff.mpr ⟨hwW,
            fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)⟩
          rcases Finset.mem_insert.mp hr with rfl | hrR0
          · intro hyw
            have hpos : 0 < (degIn G W₀ r).card :=
              Finset.card_pos.mpr ⟨w, mem_degIn.mpr ⟨hwW0, hyw⟩⟩
            linarith
          · change r ∈ R₀ at hrR0
            rw [hR_eq] at hrR0
            rcases Finset.mem_insert.mp hrR0 with rfl | hrvx
            · exact hu_no_W0 w hwW0
            · rcases Finset.mem_insert.mp hrvx with rfl | hrx
              · exact hv_no_W0 w hwW0
              · rw [Finset.mem_singleton.mp hrx]
                have hu_ne_y : u ≠ y := fun h => hyNotR (h ▸ Finset.mem_insert_self u _)
                have hw_ne_u : w ≠ u := fun h => (Finset.mem_sdiff.mp hwW0).2
                  (h ▸ Finset.mem_insert_self u _)
                have hw_ne_y : w ≠ y := fun h => (Finset.mem_sdiff.mp hw).2
                  (h ▸ Finset.mem_insert_self y R₀)
                exact not_adj_of_two_other_nbrs (hdeg x hxW).2 huW hyW hwW
                  hux.symm hxy hu_ne_y hw_ne_u hw_ne_y
        · push Not at hiso
          apply hsingle u huW
          · rw [card_closedNbr]; linarith [(hdeg u huW).1]
          · intro w hw; exact Nat.pos_of_ne_zero (hiso w hw)
      · -- Case 2: Every vertex in `W` has `deg_W = 2`.
        push Not at hleaf
        have hall2 : ∀ w ∈ W, (degIn G W w).card = 2 := fun w hw =>
          le_antisymm (hdeg w hw).2 (lt_of_le_of_ne (hdeg w hw).1 (Ne.symm (hleaf w hw)))
        obtain ⟨u, huW⟩ := hWne
        obtain ⟨a, b, hab, hdu_eq⟩ := Finset.card_eq_two.mp (hall2 u huW)
        have ha_in_u : a ∈ degIn G W u := by rw [hdu_eq]; simp
        have hb_in_u : b ∈ degIn G W u := by rw [hdu_eq]; simp
        rcases mem_degIn.mp ha_in_u with ⟨haW, hua⟩
        rcases mem_degIn.mp hb_in_u with ⟨hbW, hub⟩
        let R₀ := closedNbr G W u
        let W₀ := W \ R₀
        have hR3 : R₀.card = 3 := by rw [card_closedNbr, hall2 u huW]
        have hR_eq : R₀ = {u, a, b} := by simp [R₀, closedNbr, hdu_eq]
        have hu_no_W0 : ∀ w ∈ W₀, ¬ G.Adj u w := fun w hw hadj =>
          (Finset.mem_sdiff.mp hw).2
            (Finset.mem_insert_of_mem (mem_degIn.mpr ⟨(Finset.mem_sdiff.mp hw).1, hadj⟩))
        by_cases hiso : ∃ y ∈ W₀, (degIn G W₀ y).card = 0
        · obtain ⟨y, hyW0, hydeg0⟩ := hiso
          have hyW : y ∈ W := (Finset.mem_sdiff.mp hyW0).1
          have hyNotR : y ∉ R₀ := (Finset.mem_sdiff.mp hyW0).2
          have hy_sub : degIn G W y ⊆ {a, b} := by
            intro z hz
            have hzR : z ∈ R₀ := by
              by_contra hzNotR
              have hpos : 0 < (degIn G W₀ y).card :=
                Finset.card_pos.mpr ⟨z, mem_degIn.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨(mem_degIn.mp hz).1, hzNotR⟩, (mem_degIn.mp hz).2⟩⟩
              linarith
            rw [hR_eq] at hzR
            rcases Finset.mem_insert.mp hzR with rfl | hzab
            · exact (hu_no_W0 y hyW0 (mem_degIn.mp hz).2.symm).elim
            · exact hzab
          have hy_eq : degIn G W y = {a, b} :=
            Finset.eq_of_subset_of_card_le hy_sub (by rw [hall2 y hyW, Finset.card_pair hab])
          have hay : G.Adj a y := (mem_degIn.mp (by rw [hy_eq]; simp)).2.symm
          have hby : G.Adj b y := (mem_degIn.mp (by rw [hy_eq]; simp)).2.symm
          apply hfour u y huW hyW0 hR3
          intro r hr w hw
          have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
          have hwW0 : w ∈ W₀ := Finset.mem_sdiff.mpr ⟨hwW,
            fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)⟩
          have hu_ne_y : u ≠ y := fun h => hyNotR (h ▸ Finset.mem_insert_self u _)
          have hw_ne_u : w ≠ u := fun h => (Finset.mem_sdiff.mp hwW0).2
            (h ▸ Finset.mem_insert_self u _)
          have hw_ne_y : w ≠ y := fun h => (Finset.mem_sdiff.mp hw).2
            (h ▸ Finset.mem_insert_self y R₀)
          rcases Finset.mem_insert.mp hr with rfl | hrR0
          · intro hyw
            have hpos : 0 < (degIn G W₀ r).card :=
              Finset.card_pos.mpr ⟨w, mem_degIn.mpr ⟨hwW0, hyw⟩⟩
            linarith
          · change r ∈ R₀ at hrR0
            rw [hR_eq] at hrR0
            rcases Finset.mem_insert.mp hrR0 with rfl | hrab
            · exact hu_no_W0 w hwW0
            · rcases Finset.mem_insert.mp hrab with rfl | hrb
              · exact not_adj_of_two_other_nbrs (hdeg r haW).2 huW hyW hwW
                  hua.symm hay hu_ne_y hw_ne_u hw_ne_y
              · rw [Finset.mem_singleton.mp hrb]
                exact not_adj_of_two_other_nbrs (hdeg b hbW).2 huW hyW hwW
                  hub.symm hby hu_ne_y hw_ne_u hw_ne_y
        · push Not at hiso
          apply hsingle u huW
          · linarith
          · intro w hw; exact Nat.pos_of_ne_zero (hiso w hw)

/-! ### Part 3: Full Unconditional Closure of TxGraffiti Conjecture 3 for `r ∈ {1, 2}` -/

/-- **TxGraffiti Conjecture 3 — Full Unconditional Closure for `1`-Regular Graphs.** -/
theorem tx_graffiti_3_one_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hReg : ∀ v : V, G.degree v = 1) :
    indepDominationNumber G ≤ saturationNumber G := by
  have hfloor := regular_saturationNumber_floor (G := G) hReg (by norm_num)
  norm_num at hfloor
  have hdegW : ∀ w ∈ (Finset.univ : Finset V),
      1 ≤ (degIn G Finset.univ w).card ∧ (degIn G Finset.univ w).card ≤ 2 := by
    intro w _
    have heq : degIn G Finset.univ w = G.neighborFinset w := by
      ext z; simp [degIn, mem_neighborFinset]
    rw [heq, G.card_neighborFinset_eq_degree, hReg w]
    norm_num
  obtain ⟨I, _, hInd, hDom, hIcard⟩ :=
    exists_indepDom_le_half_of_deg_one_two (G := G) (Fintype.card V) Finset.univ
      Finset.card_univ hdegW
  have hDomG : IsDominating G (I : Set V) := fun v =>
    (hDom v (Finset.mem_univ v)).elim (fun h => Or.inl (Finset.mem_coe.mpr h))
      (fun ⟨x, hx, hadj⟩ => Or.inr ⟨x, Finset.mem_coe.mpr hx, hadj⟩)
  have hi : indepDominationNumber G ≤ I.card := indepDominationNumber_le_card hInd hDomG
  rw [Finset.card_univ] at hIcard
  linarith

/-- **TxGraffiti Conjecture 3 — Full Unconditional Closure for `2`-Regular Graphs.** -/
theorem tx_graffiti_3_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hReg : ∀ v : V, G.degree v = 2) :
    indepDominationNumber G ≤ saturationNumber G := by
  obtain ⟨M, hM, hMcard⟩ := exists_min_maximalEdgeMatching G
  have hU_ind : G.IsIndepSet (unmatchedVerts M : Set V) := unmatchedVerts_isIndep hM
  let VM := matchedVerts M
  let UM := unmatchedVerts M
  let N_U := VM.filter (fun w => ∃ u ∈ UM, G.Adj w u)
  let W := VM \ N_U
  have hdegUM_le1 : ∀ w ∈ VM, (UM.filter (fun u => G.Adj w u)).card ≤ 1 := by
    intro w hw
    obtain ⟨w', hw'M, hww', _, _⟩ := exists_matching_partner hM.1 hw
    have hsub : UM.filter (fun u => G.Adj w u) ⊆ (G.neighborFinset w).erase w' := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huU, hwu⟩
      exact Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hw'M), (G.mem_neighborFinset w u).mpr hwu⟩
    calc
      (UM.filter (fun u => G.Adj w u)).card
          ≤ ((G.neighborFinset w).erase w').card := Finset.card_le_card hsub
      _ = (G.neighborFinset w).card - 1 :=
        Finset.card_erase_of_mem ((G.mem_neighborFinset w w').mpr hww')
      _ = 1 := by rw [G.card_neighborFinset_eq_degree, hReg w]
  have hNU_card : N_U.card = 2 * UM.card := by
    have hL : ∑ u ∈ UM, (VM.filter (fun w => G.Adj u w)).card = 2 * UM.card := by
      have hpt : ∀ u ∈ UM, (VM.filter (fun w => G.Adj u w)).card = 2 := by
        intro u hu
        have heq : VM.filter (fun w => G.Adj u w) = G.neighborFinset u := by
          ext w
          simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
          intro huw
          by_contra hwNotM
          exact hU_ind (Finset.mem_coe.mpr hu)
            (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNotM⟩)) huw.ne huw
        rw [heq, G.card_neighborFinset_eq_degree, hReg u]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : ∑ w ∈ VM, (UM.filter (fun u => G.Adj w u)).card = N_U.card := by
      have hpt : ∀ w ∈ VM,
          (UM.filter (fun u => G.Adj w u)).card = if w ∈ N_U then 1 else 0 := by
        intro w hw
        by_cases hwN : w ∈ N_U
        · simp only [hwN, ↓reduceIte]
          obtain ⟨u, huU, hwu⟩ := (Finset.mem_filter.mp hwN).2
          exact le_antisymm (hdegUM_le1 w hw)
            (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hwu⟩⟩)
        · simp only [hwN, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hwu
          exact hwN (Finset.mem_filter.mpr ⟨hw, u, hu, hwu⟩)
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hcomm := sum_adj_filter_comm G UM VM
    rw [hL, hR] at hcomm
    exact hcomm.symm
  have hW_card : W.card + 2 * UM.card = 2 * M.card := by
    have hsplit : W.card + N_U.card = VM.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [hNU_card, card_matchedVerts hM.1] at hsplit
    exact hsplit
  have hW_deg : ∀ w ∈ W, 1 ≤ (degIn G W w).card ∧ (degIn G W w).card ≤ 2 := by
    intro w hwW
    have hwM : w ∈ VM := (Finset.mem_sdiff.mp hwW).1
    have hwNotN : w ∉ N_U := (Finset.mem_sdiff.mp hwW).2
    have hle2 : (degIn G W w).card ≤ 2 := by
      have hsub : degIn G W w ⊆ G.neighborFinset w := fun z hz =>
        (G.mem_neighborFinset w z).mpr (mem_degIn.mp hz).2
      calc
        (degIn G W w).card ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
        _ = 2 := by rw [G.card_neighborFinset_eq_degree, hReg w]
    refine ⟨?_, hle2⟩
    obtain ⟨w', hw'M, hww', _, huniq⟩ := exists_matching_partner hM.1 hwM
    by_cases hw'W : w' ∈ W
    · exact Finset.card_pos.mpr ⟨w', mem_degIn.mpr ⟨hw'W, hww'⟩⟩
    · have hcard_er : ((G.neighborFinset w).erase w').card = 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w w').mpr hww'),
          G.card_neighborFinset_eq_degree, hReg w]
      obtain ⟨c, hcEq⟩ := Finset.card_eq_one.mp hcard_er
      have hc_er : c ∈ (G.neighborFinset w).erase w' := by
        rw [hcEq]; exact Finset.mem_singleton_self c
      have hcw' : c ≠ w' := (Finset.mem_erase.mp hc_er).1
      have hwc : G.Adj w c := (G.mem_neighborFinset w c).mp (Finset.mem_erase.mp hc_er).2
      have hcM : c ∈ VM := by
        by_contra hcNotM
        exact hwNotN (Finset.mem_filter.mpr
          ⟨hwM, c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNotM⟩, hwc⟩)
      obtain ⟨c', hc'M, hcc', hfM, _⟩ := exists_matching_partner hM.1 hcM
      have hc'_ne_w : c' ≠ w := by
        intro hEq
        have hfe : s(c, c') = s(w, w') := huniq s(c, c') hfM (hEq ▸ Sym2.mem_mk_right c c')
        have hc_mem : c ∈ s(w, w') := hfe ▸ Sym2.mem_mk_left c c'
        rcases Sym2.mem_iff.mp hc_mem with hcwEq | hcw'Eq
        · exact hwc.ne hcwEq.symm
        · exact hcw' hcw'Eq
      have hcNotN : c ∉ N_U := by
        intro hcN
        obtain ⟨u, huU, hcu⟩ := (Finset.mem_filter.mp hcN).2
        have hdeg_c : (degIn G Finset.univ c).card ≤ 2 := by
          have heq : degIn G Finset.univ c = G.neighborFinset c := by
            ext z; simp [degIn, mem_neighborFinset]
          rw [heq, G.card_neighborFinset_eq_degree, hReg c]
        exact not_adj_of_two_other_nbrs hdeg_c (Finset.mem_univ w) (Finset.mem_univ c')
          (Finset.mem_univ u) hwc.symm hcc' hc'_ne_w.symm
          (fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hwM))
          (fun h => (Finset.mem_sdiff.mp huU).2 (h ▸ hc'M)) hcu
      exact Finset.card_pos.mpr ⟨c, mem_degIn.mpr ⟨Finset.mem_sdiff.mpr ⟨hcM, hcNotN⟩, hwc⟩⟩
  obtain ⟨I, hIsub, hIind, hIdom, hIcard⟩ :=
    exists_indepDom_le_half_of_deg_one_two (G := G) W.card W rfl hW_deg
  have hdisj : Disjoint UM I := Finset.disjoint_left.mpr fun z hzU hzI =>
    (Finset.mem_sdiff.mp hzU).2 (Finset.mem_sdiff.mp (hIsub hzI)).1
  have hD_ind : G.IsIndepSet ((UM ∪ I : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxU | hxI <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyU | hyI
    · exact hU_ind (Finset.mem_coe.mpr hxU) (Finset.mem_coe.mpr hyU) hxy hadj
    · have hyW := hIsub hyI
      exact (Finset.mem_sdiff.mp hyW).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyW).1, x, hxU, hadj.symm⟩)
    · have hxW := hIsub hxI
      exact (Finset.mem_sdiff.mp hxW).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxW).1, y, hyU, hadj⟩)
    · exact hIind (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI) hxy hadj
  have hD_dom : IsDominating G ((UM ∪ I : Finset V) : Set V) := by
    intro v
    by_cases hvM : v ∈ VM
    · by_cases hvN : v ∈ N_U
      · obtain ⟨u, huU, hvu⟩ := (Finset.mem_filter.mp hvN).2
        exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left I huU), hvu⟩
      · rcases hIdom v (Finset.mem_sdiff.mpr ⟨hvM, hvN⟩) with hvI | ⟨x, hxI, hvx⟩
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right UM hvI))
        · exact Or.inr ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right UM hxI), hvx⟩
    · exact Or.inl (Finset.mem_coe.mpr
        (Finset.mem_union_left I (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩)))
  have hi : indepDominationNumber G ≤ (UM ∪ I).card :=
    indepDominationNumber_le_card hD_ind hD_dom
  rw [Finset.card_union_of_disjoint hdisj] at hi
  rw [← hMcard]
  linarith

/-- **Combined Small-Degree Closure of TxGraffiti Conjecture 3 (`1 ≤ r ≤ 2`).** -/
theorem tx_graffiti_3_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hReg : ∀ v : V, G.degree v = r) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    indepDominationNumber G ≤ saturationNumber G := by
  rcases Nat.eq_or_lt_of_le hr1 with rfl | hgt1
  · exact tx_graffiti_3_one_regular hReg
  · have hr_eq2 : r = 2 := le_antisymm hr2 hgt1
    subst hr_eq2
    exact tx_graffiti_3_two_regular hReg

end PegBoard103TxGraffiti3
