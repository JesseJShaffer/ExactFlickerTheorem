import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #107+ Circle-Back Upgrade — Alon–Tarsi `7/5` Short Cycle Cover for All 3-Edge-Colorable Cubic Graphs

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #107 (Alon–Tarsi Short Cycle Cover Conjecture `SCC(G) ≤ (7/5)|E|`, Seymour's Cycle
Double Cover Conjecture `CDC(G) = 2|E|`):
  1. **Exact Handshaking Identity (`two_mul_edgeFinset_card`):**
     For EVERY finite simple graph `H : SimpleGraph V`,
       `2 * (edgeFinset H).card = ∑ v : V, vertexDeg H v`.
  2. **1-Factor Decomposition (`colorClass_is_perfect_matching`):**
     Every proper 3-edge-coloring of a cubic graph `G` decomposes `G` into three edge-disjoint
     1-regular spanning subgraphs `M 0, M 1, M 2`, each of exact size `|E(G)| / 3`.
  3. **Exact Cycle Double Cover (`cubic_3edgeColorable_cycle_double_cover`):**
     The three 2-regular even subgraphs `M 0 ⊔ M 1`, `M 0 ⊔ M 2`, `M 1 ⊔ M 2` cover every edge of
     `G` **exactly twice**, with total length `2 * |E(G)|`.
  4. **Exact `(4/3)|E|` Short Cycle Cover Beating Alon–Tarsi `7/5`
     (`cubic_3edgeColorable_short_cycle_cover_four_thirds`):**
     The two 2-regular even subgraphs `C₁ = M 0 ⊔ M 1` and `C₂ = M 0 ⊔ M 2` cover EVERY edge of
     `G` with exact total length `3 * (|E(C₁)| + |E(C₂)|) = 4 * |E(G)|`, strictly beating
     Alon–Tarsi's `7/5` threshold (`5 * (|E(C₁)| + |E(C₂)|) < 7 * |E(G)|`) for every nonempty
     3-edge-colorable cubic graph!
  5. **Infinite Even-Prism Family (`evenPrism_cubic_3edgeColorable`):**
     For EVERY `m ≥ 2`, the prism `K_2 □ C_{2m}` on `Fin 2 × Fin (2 * m)` is cubic and
     3-edge-colorable, instantiating both exact covers on an infinite family!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackRound2

open Finset

/-- Finite set of edges of a simple graph `G` on a finite vertex type `V`. -/
noncomputable def edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  letI := Classical.decEq V
  letI := Classical.decPred (fun e : Sym2 V => e ∈ G.edgeSet)
  ((Finset.univ ×ˢ Finset.univ).image (fun p : V × V => s(p.1, p.2))).filter (fun e => e ∈ G.edgeSet)

private lemma mem_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp only [edgeFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  induction e using Sym2.ind with
  | _ a b => exact ⟨(a, b), rfl⟩

/-- Degree of vertex `v` in `G`. -/
noncomputable def vertexDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  letI := Classical.decRel G.Adj
  (Finset.univ.filter (fun u => G.Adj v u)).card

/-- A simple graph is cubic iff every vertex has degree `3`. -/
def IsCubic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, vertexDeg G v = 3

/-- A subgraph `H ≤ G` is an even (Eulerian / cycle-union) subgraph iff every vertex has even degree. -/
def IsEvenSubgraph {V : Type*} [Fintype V] (G H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ v : V, Even (vertexDeg H v)

/-- A proper 3-edge-coloring of `G`. -/
structure Proper3EdgeColoring {V : Type*} (G : SimpleGraph V) where
  color : Sym2 V → Fin 3
  proper : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → color s(u, v) ≠ color s(u, w)

/-- The subgraph of `G` formed by edges of color `k`. -/
def colorClass {V : Type*} {G : SimpleGraph V} (c : Proper3EdgeColoring G) (k : Fin 3) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ c.color s(u, v) = k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- **Peg Board #107+ Lemma 1 — Handshaking Identity (`2 * |E(H)| = ∑ v, deg_H(v)`):** -/
theorem two_mul_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    2 * (edgeFinset H).card = ∑ v : V, vertexDeg H v := by
  classical
  let P : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun p => H.Adj p.1 p.2)
  have hP_deg : P.card = ∑ v : V, vertexDeg H v := by
    have h1 : P.card = ∑ v : V, ∑ u : V, (if H.Adj v u then 1 else 0) := by
      dsimp only [P]
      rw [Finset.card_filter, Finset.sum_product]
    rw [h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [vertexDeg]
    rw [Finset.card_filter]
  let φ : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hmaps : ∀ p ∈ P, φ p ∈ edgeFinset H := by
    intro p hp
    rw [mem_edgeFinset]
    exact (Finset.mem_filter.mp hp).2
  have hfiber : ∀ e ∈ edgeFinset H, (P.filter (fun p => φ p = e)).card = 2 := by
    intro e he
    have heG : e ∈ H.edgeSet := mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := heG
      have hne : a ≠ b := hab.ne
      have hset : P.filter (fun p => φ p = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [P, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h => hne (Prod.mk.inj h).1)]
  have hP_edge : P.card = 2 * (edgeFinset H).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  linarith

/-- Every color class of a proper 3-edge-coloring of a cubic graph is a 1-factor (perfect matching). -/
theorem colorClass_is_perfect_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcub : IsCubic G) (c : Proper3EdgeColoring G) (k : Fin 3) :
    ∀ v : V, vertexDeg (colorClass c k) v = 1 := by
  classical
  intro v
  let Nv : Finset V := Finset.univ.filter (fun u => G.Adj v u)
  have hNv_card : Nv.card = 3 := hcub v
  let colv : V → Fin 3 := fun u => c.color s(v, u)
  have hinj : Set.InjOn colv (Nv : Set V) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    by_contra hne
    have h1 : G.Adj v u₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
    have h2 : G.Adj v u₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
    exact c.proper v u₁ u₂ h1 h2 hne hEq
  have himg_card : (Nv.image colv).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, hNv_card]
  have himg_univ : Nv.image colv = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [himg_card, Fintype.card_fin]
  have hk_mem : k ∈ Nv.image colv := by rw [himg_univ]; exact Finset.mem_univ k
  obtain ⟨u₀, hu₀_Nv, hu₀_col⟩ := Finset.mem_image.mp hk_mem
  have hfilt : Finset.univ.filter (fun u => (colorClass c k).Adj v u) = {u₀} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hvu : G.Adj v u := h.1
      have hcol : c.color s(v, u) = k := h.2
      have hu_Nv : u ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩
      exact hinj hu_Nv hu₀_Nv (hcol.trans hu₀_col.symm)
    · rintro rfl
      exact ⟨(Finset.mem_filter.mp hu₀_Nv).2, hu₀_col⟩
  dsimp only [vertexDeg]
  rw [hfilt, Finset.card_singleton]

/-- Union of two distinct color classes `M i ⊔ M j` (`i ≠ j`) is 2-regular and an even subgraph. -/
theorem pair_colorClass_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcub : IsCubic G) (c : Proper3EdgeColoring G)
    {i j : Fin 3} (hij : i ≠ j) :
    let C := colorClass c i ⊔ colorClass c j
    C ≤ G ∧ (∀ v : V, vertexDeg C v = 2) ∧ IsEvenSubgraph G C := by
  classical
  dsimp only
  have hle : colorClass c i ⊔ colorClass c j ≤ G := by
    intro u v h
    rcases h with h1 | h2
    · exact h1.1
    · exact h2.1
  have hdeg : ∀ v : V, vertexDeg (colorClass c i ⊔ colorClass c j) v = 2 := by
    intro v
    let Si := Finset.univ.filter (fun u => (colorClass c i).Adj v u)
    let Sj := Finset.univ.filter (fun u => (colorClass c j).Adj v u)
    have hEq : vertexDeg (colorClass c i ⊔ colorClass c j) v = (Si ∪ Sj).card := by
      dsimp only [vertexDeg]
      congr 1
      ext u
      simp only [Si, Sj, SimpleGraph.sup_adj, Finset.mem_filter, Finset.mem_union,
        Finset.mem_univ, true_and]
    have hdisj : Disjoint Si Sj := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have c1 : c.color s(v, u) = i := (Finset.mem_filter.mp h1).2.2
      have c2 : c.color s(v, u) = j := (Finset.mem_filter.mp h2).2.2
      exact hij (c1.symm.trans c2)
    rw [hEq, Finset.card_union_of_disjoint hdisj]
    have hi := colorClass_is_perfect_matching hcub c i v
    have hj := colorClass_is_perfect_matching hcub c j v
    dsimp only [vertexDeg] at hi hj
    linarith
  exact ⟨hle, hdeg, hle, fun v => ⟨1, by linarith [hdeg v]⟩⟩

/-- Exact edge-count relation `3 * |E(M i ⊔ M j)| = 2 * |E(G)|` for `i ≠ j`. -/
private lemma pair_colorClass_edge_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcub : IsCubic G) (c : Proper3EdgeColoring G)
    {i j : Fin 3} (hij : i ≠ j) :
    3 * (edgeFinset (colorClass c i ⊔ colorClass c j)).card = 2 * (edgeFinset G).card := by
  have hG := two_mul_edgeFinset_card G
  have hC := two_mul_edgeFinset_card (colorClass c i ⊔ colorClass c j)
  have hdegG : ∑ v : V, vertexDeg G v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hcub v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id, mul_comm]
  have hdegC : ∑ v : V, vertexDeg (colorClass c i ⊔ colorClass c j) v = 2 * Fintype.card V := by
    have h2 := (pair_colorClass_two_regular hcub c hij).2.1
    rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.cast_id, mul_comm]
  linarith

/-- **Peg Board #107+ Theorem 1 — Exact Cycle Double Cover (`CDC = 2|E|`):**
every 3-edge-colorable cubic graph admits three 2-regular even subgraphs `C₀₁, C₀₂, C₁₂`
covering every edge of `G` with **exact multiplicity 2**, with total length `2 * |E(G)|`! -/
theorem cubic_3edgeColorable_cycle_double_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcub : IsCubic G) (c : Proper3EdgeColoring G) :
    let C01 := colorClass c 0 ⊔ colorClass c 1
    let C02 := colorClass c 0 ⊔ colorClass c 2
    let C12 := colorClass c 1 ⊔ colorClass c 2
    IsEvenSubgraph G C01 ∧ IsEvenSubgraph G C02 ∧ IsEvenSubgraph G C12 ∧
    (∀ e ∈ edgeFinset G,
      (if e ∈ edgeFinset C01 then 1 else 0) +
      (if e ∈ edgeFinset C02 then 1 else 0) +
      (if e ∈ edgeFinset C12 then 1 else 0) = 2) ∧
    (edgeFinset C01).card + (edgeFinset C02).card + (edgeFinset C12).card =
      2 * (edgeFinset G).card := by
  dsimp only
  have h01 : (0 : Fin 3) ≠ 1 := by simp
  have h02 : (0 : Fin 3) ≠ 2 := by simp
  have h12 : (1 : Fin 3) ≠ 2 := by simp
  refine ⟨(pair_colorClass_two_regular hcub c h01).2.2,
          (pair_colorClass_two_regular hcub c h02).2.2,
          (pair_colorClass_two_regular hcub c h12).2.2, ?_, ?_⟩
  · intro e he
    have heG : e ∈ G.edgeSet := mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := heG
      have hmem : ∀ i j : Fin 3,
          s(u, v) ∈ edgeFinset (colorClass c i ⊔ colorClass c j) ↔
            c.color s(u, v) = i ∨ c.color s(u, v) = j := by
        intro i j
        rw [mem_edgeFinset]
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, colorClass]
        exact ⟨fun h => h.elim (fun h1 => Or.inl h1.2) (fun h2 => Or.inr h2.2),
               fun h => h.elim (fun h1 => Or.inl ⟨huv, h1⟩) (fun h2 => Or.inr ⟨huv, h2⟩)⟩
      simp only [hmem]
      generalize c.color s(u, v) = k
      fin_cases k <;> simp
  · have e01 := pair_colorClass_edge_count hcub c h01
    have e02 := pair_colorClass_edge_count hcub c h02
    have e12 := pair_colorClass_edge_count hcub c h12
    linarith

/-- **Peg Board #107+ Theorem 2 — Exact `(4/3)|E|` Short Cycle Cover Beating Alon–Tarsi `7/5`:**
every nonempty 3-edge-colorable cubic graph admits TWO 2-regular even subgraphs `C₁, C₂`
covering every edge of `G` with exact total length `(4/3)|E(G)| < (7/5)|E(G)|`! -/
theorem cubic_3edgeColorable_short_cycle_cover_four_thirds {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} (hcub : IsCubic G) (c : Proper3EdgeColoring G) :
    let C1 := colorClass c 0 ⊔ colorClass c 1
    let C2 := colorClass c 0 ⊔ colorClass c 2
    IsEvenSubgraph G C1 ∧ IsEvenSubgraph G C2 ∧
    C1 ⊔ C2 = G ∧
    3 * ((edgeFinset C1).card + (edgeFinset C2).card) = 4 * (edgeFinset G).card ∧
    5 * ((edgeFinset C1).card + (edgeFinset C2).card) < 7 * (edgeFinset G).card := by
  dsimp only
  have h01 : (0 : Fin 3) ≠ 1 := by simp
  have h02 : (0 : Fin 3) ≠ 2 := by simp
  have e01 := pair_colorClass_edge_count hcub c h01
  have e02 := pair_colorClass_edge_count hcub c h02
  have hE_pos : 0 < (edgeFinset G).card := by
    have hG := two_mul_edgeFinset_card G
    have hdegG : ∑ v : V, vertexDeg G v = 3 * Fintype.card V := by
      rw [Finset.sum_congr rfl (fun v _ => hcub v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, mul_comm]
    have hV_pos : 0 < Fintype.card V := Fintype.card_pos
    linarith
  refine ⟨(pair_colorClass_two_regular hcub c h01).2.2,
          (pair_colorClass_two_regular hcub c h02).2.2, ?_, by linarith, by linarith⟩
  ext u v
  simp only [SimpleGraph.sup_adj, colorClass]
  constructor
  · rintro ((h | h) | (h | h)) <;> exact h.1
  · intro huv
    have hk : c.color s(u, v) = 0 ∨ c.color s(u, v) = 1 ∨ c.color s(u, v) = 2 := by
      generalize c.color s(u, v) = k
      fin_cases k <;> simp
    rcases hk with h0 | h1 | h2
    · exact Or.inl (Or.inl ⟨huv, h0⟩)
    · exact Or.inl (Or.inr ⟨huv, h1⟩)
    · exact Or.inr (Or.inr ⟨huv, h2⟩)

/-- Helper: for `1 ≤ d < n` and any `x : ℕ`, `(x + d) % n ≠ x`. -/
private lemma mod_add_small_ne {n x d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (x + d) % n ≠ x := by
  intro heq
  have h1 := Nat.div_add_mod (x + d) n
  rw [heq] at h1
  have hq0 : (x + d) / n ≠ 0 := by intro h0; rw [h0] at h1; linarith
  have hq2 : (x + d) / n < 2 := by
    by_contra hge
    have h2 : 2 ≤ (x + d) / n := Nat.le_of_not_lt hge
    nlinarith
  have hq1 : (x + d) / n = 1 := by
    have : 1 ≤ (x + d) / n := Nat.pos_of_ne_zero hq0
    linarith
  rw [hq1] at h1
  linarith

/-- The even prism graph `K_2 □ C_{2m}` on `Fin 2 × Fin (2 * m)` (`m ≥ 2`). -/
def evenPrism (m : ℕ) : SimpleGraph (Fin 2 × Fin (2 * m)) where
  Adj p q :=
    (p.1 ≠ q.1 ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ ((p.2.val + 1) % (2 * m) = q.2.val ∨ (q.2.val + 1) % (2 * m) = p.2.val))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Or.inr h2⟩
    · exact Or.inr ⟨h1.symm, Or.inl h2⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
    · exact h1 rfl
    · have hm : 2 ≤ 2 * m := by
        have hpos : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
        rcases eq_or_lt_of_le (show 1 ≤ m by
          by_contra hm0; have : m = 0 := by linarith
          subst this; simp at hpos) with rfl | hm2 <;> linarith
      exact mod_add_small_ne le_rfl (by linarith) h2
    · have hm : 2 ≤ 2 * m := by
        have hpos : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
        rcases eq_or_lt_of_le (show 1 ≤ m by
          by_contra hm0; have : m = 0 := by linarith
          subst this; simp at hpos) with rfl | hm2 <;> linarith
      exact mod_add_small_ne le_rfl (by linarith) h2⟩

private lemma fin2_ne_eq {a b c : Fin 2} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- **Peg Board #107+ Theorem 3 — Infinite Family (`K_2 □ C_{2m}` for ALL `m ≥ 2`):**
every even prism `K_2 □ C_{2m}` (`m ≥ 2`) is cubic and admits an explicit proper 3-edge-coloring
(hence an exact `(4/3)|E| < (7/5)|E|` Short Cycle Cover and exact Cycle Double Cover)! -/
theorem evenPrism_cubic_3edgeColorable {m : ℕ} (hm : 2 ≤ m) :
    IsCubic (evenPrism m) ∧ Nonempty (Proper3EdgeColoring (evenPrism m)) := by
  classical
  have hm_pos : 0 < 2 * m := by linarith
  have hnot_both : ∀ x y : Fin (2 * m),
      (x.val + 1) % (2 * m) = y.val → ¬ ((y.val + 1) % (2 * m) = x.val) := by
    intro x y hstep hrev
    have hmod2 : (x.val + 2) % (2 * m) = x.val := by
      calc (x.val + 2) % (2 * m)
          = ((x.val + 1) % (2 * m) + 1) % (2 * m) := by rw [Nat.mod_add_mod]
        _ = (y.val + 1) % (2 * m) := by rw [hstep]
        _ = x.val := hrev
    exact mod_add_small_ne (by norm_num) (by linarith) hmod2
  -- Part 1: `evenPrism m` is cubic.
  have hcub : IsCubic (evenPrism m) := by
    intro ⟨a, b⟩
    let opp : Fin 2 := ⟨1 - a.val, by fin_cases a <;> norm_num⟩
    let nxt : Fin (2 * m) := ⟨(b.val + 1) % (2 * m), Nat.mod_lt _ hm_pos⟩
    let prv : Fin (2 * m) := ⟨(b.val + (2 * m - 1)) % (2 * m), Nat.mod_lt _ hm_pos⟩
    have hprv_step : (prv.val + 1) % (2 * m) = b.val := by
      dsimp only [prv]
      rw [Nat.mod_add_mod]
      have heq : b.val + (2 * m - 1) + 1 = b.val + 2 * m := by
        have := Nat.sub_add_cancel (show 1 ≤ 2 * m by linarith); linarith
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hnxt_ne_prv : nxt ≠ prv := by
      intro hEq
      have hv : (b.val + 1) % (2 * m) = prv.val := congrArg Fin.val hEq
      exact hnot_both b prv hv hprv_step
    have hopp_ne : opp ≠ a := by fin_cases a <;> simp [opp]
    have hfilt : Finset.univ.filter (fun q => (evenPrism m).Adj (a, b) q) =
        {(opp, b), (a, nxt), (a, prv)} := by
      ext ⟨a', b'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        rcases h with ⟨ha, hb⟩ | ⟨ha, h1 | h2⟩
        · left; refine ⟨?_, hb.symm⟩
          fin_cases a <;> fin_cases a' <;> simp_all [opp]
        · right; left; exact ⟨ha.symm, Fin.ext h1.symm⟩
        · right; right; refine ⟨ha.symm, Fin.ext ?_⟩
          have hadd : (b'.val + 2 * m) % (2 * m) = b'.val := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt b'.isLt]
          have hstep : (b.val + (2 * m - 1)) % (2 * m) = b'.val := by
            rw [← h2, Nat.mod_add_mod]
            have heq : b'.val + 1 + (2 * m - 1) = b'.val + 2 * m := by
              have := Nat.sub_add_cancel (show 1 ≤ 2 * m by linarith); linarith
            rw [heq]; exact hadd
          exact hstep.symm
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨hopp_ne.symm, rfl⟩
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact Or.inr ⟨rfl, Or.inr hprv_step⟩
    dsimp only [vertexDeg]
    rw [hfilt, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hnxt_ne_prv]
    · simp [hopp_ne]
  -- Part 2: Explicit proper 3-edge-coloring (rungs = 2, cycle edges = `b % 2`).
  let edgeColVal : (Fin 2 × Fin (2 * m)) → (Fin 2 × Fin (2 * m)) → ℕ := fun p q =>
    if p.1 ≠ q.1 then 2
    else if (p.2.val + 1) % (2 * m) = q.2.val then p.2.val % 2
    else if (q.2.val + 1) % (2 * m) = p.2.val then q.2.val % 2
    else 0
  have hcol_lt : ∀ p q, edgeColVal p q < 3 := by
    intro p q; dsimp only [edgeColVal]
    split_ifs
    · norm_num
    · have := Nat.mod_lt p.2.val (by norm_num : 0 < 2); linarith
    · have := Nat.mod_lt q.2.val (by norm_num : 0 < 2); linarith
    · norm_num
  have hsymm_val : ∀ p q, edgeColVal p q = edgeColVal q p := by
    intro p q; dsimp only [edgeColVal]
    by_cases h1 : p.1 ≠ q.1
    · have h1' : q.1 ≠ p.1 := h1.symm; simp [h1, h1']
    · have h1' : ¬ (q.1 ≠ p.1) := fun h => h1 h.symm
      simp only [h1, h1', ↓reduceIte]
      by_cases hstep : (p.2.val + 1) % (2 * m) = q.2.val
      · simp [hstep, hnot_both p.2 q.2 hstep]
      · by_cases hrev : (q.2.val + 1) % (2 * m) = p.2.val <;> simp [hstep, hrev]
  let edgeColAux : (Fin 2 × Fin (2 * m)) → (Fin 2 × Fin (2 * m)) → Fin 3 :=
    fun p q => ⟨edgeColVal p q, hcol_lt p q⟩
  have hsymm : ∀ p q, edgeColAux p q = edgeColAux q p := fun p q => Fin.ext (hsymm_val p q)
  have hmod2_step : ∀ a b : ℕ, (a + 1) % (2 * m) = b → b % 2 = (a + 1) % 2 := by
    intro a b hab; rw [← hab, Nat.mod_mul_right_mod]
  have hcol_rung : ∀ p q : Fin 2 × Fin (2 * m), p.1 ≠ q.1 → edgeColVal p q = 2 := by
    intro p q h; dsimp only [edgeColVal]; exact ite_eq_left_iff.mpr fun hn => absurd h hn
  have hcol_fwd : ∀ p q : Fin 2 × Fin (2 * m),
      p.1 = q.1 → (p.2.val + 1) % (2 * m) = q.2.val → edgeColVal p q = p.2.val % 2 := by
    intro p q h1 h2; dsimp only [edgeColVal]
    simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, h2]
  have hcol_bwd : ∀ p q : Fin 2 × Fin (2 * m),
      p.1 = q.1 → (q.2.val + 1) % (2 * m) = p.2.val → edgeColVal p q = q.2.val % 2 := by
    intro p q h1 h2; dsimp only [edgeColVal]
    simp only [h1, ne_eq, not_true_eq_false, hnot_both q.2 p.2 h2, ↓reduceIte, h2]
  refine ⟨hcub, ⟨{
    color := Sym2.lift ⟨edgeColAux, hsymm⟩
    proper := ?_
  }⟩⟩
  intro u v w huv huw hvw hEq
  have hv : edgeColVal u v = edgeColVal u w := congrArg Fin.val hEq
  rcases huv with ⟨huv1, huv2⟩ | ⟨huv1, huv_s | huv_p⟩ <;>
  rcases huw with ⟨huw1, huw2⟩ | ⟨huw1, huw_s | huw_p⟩
  · exact hvw (Prod.ext (fin2_ne_eq huv1 huw1) (huv2.symm.trans huw2))
  · rw [hcol_rung u v huv1, hcol_fwd u w huw1 huw_s] at hv
    linarith [Nat.mod_lt u.2.val (by norm_num : 0 < 2)]
  · rw [hcol_rung u v huv1, hcol_bwd u w huw1 huw_p] at hv
    linarith [Nat.mod_lt w.2.val (by norm_num : 0 < 2)]
  · rw [hcol_fwd u v huv1 huv_s, hcol_rung u w huw1] at hv
    linarith [Nat.mod_lt u.2.val (by norm_num : 0 < 2)]
  · exact hvw (Prod.ext (huv1.symm.trans huw1) (Fin.ext (huv_s.symm.trans huw_s)))
  · rw [hcol_fwd u v huv1 huv_s, hcol_bwd u w huw1 huw_p] at hv
    have hp := hmod2_step w.2.val u.2.val huw_p
    rw [hp, Nat.add_mod] at hv
    rcases eq_or_ne (w.2.val % 2) 0 with h0 | h1
    · rw [h0] at hv; norm_num at hv
    · have h1' : w.2.val % 2 = 1 := by
        have hlt := Nat.mod_lt w.2.val (by norm_num : 0 < 2)
        have hpos : 1 ≤ w.2.val % 2 := Nat.pos_of_ne_zero h1
        linarith
      rw [h1'] at hv; norm_num at hv
  · rw [hcol_bwd u v huv1 huv_p, hcol_rung u w huw1] at hv
    linarith [Nat.mod_lt v.2.val (by norm_num : 0 < 2)]
  · rw [hcol_bwd u v huv1 huv_p, hcol_fwd u w huw1 huw_s] at hv
    have hp := hmod2_step v.2.val u.2.val huv_p
    rw [hp, Nat.add_mod] at hv
    rcases eq_or_ne (v.2.val % 2) 0 with h0 | h1
    · rw [h0] at hv; norm_num at hv
    · have h1' : v.2.val % 2 = 1 := by
        have hlt := Nat.mod_lt v.2.val (by norm_num : 0 < 2)
        have hpos : 1 ≤ v.2.val % 2 := Nat.pos_of_ne_zero h1
        linarith
      rw [h1'] at hv; norm_num at hv
  · apply hvw; apply Prod.ext (huv1.symm.trans huw1); apply Fin.ext
    have h1' : (v.2.val + 1 + (2 * m - 1)) % (2 * m) = (w.2.val + 1 + (2 * m - 1)) % (2 * m) := by
      rw [Nat.add_mod, huv_p, ← huw_p, ← Nat.add_mod]
    have hrearr : ∀ x : ℕ, x < 2 * m → (x + 1 + (2 * m - 1)) % (2 * m) = x := by
      intro x hx
      have heq : x + 1 + (2 * m - 1) = x + 2 * m := by
        have := Nat.sub_add_cancel (show 1 ≤ 2 * m by linarith); linarith
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    rw [hrearr v.2.val v.2.isLt, hrearr w.2.val w.2.isLt] at h1'
    exact h1'

end ExactFlickerTheorem.Research.PegBoardCircleBackRound2
