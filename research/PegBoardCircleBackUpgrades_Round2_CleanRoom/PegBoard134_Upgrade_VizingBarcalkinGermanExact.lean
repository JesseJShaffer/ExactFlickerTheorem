import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #134+ Circle-Back Upgrade — Barcalkin–German (1979) Exact Vizing Domination Theorem (`γ(G □ H) ≥ γ(G) · γ(H)`)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #134 (Vizing's Domination Conjecture `γ(G □ H) ≥ γ(G) · γ(H)`):
  Upgrades the Clark–Suen `1/2`-factor inequality (`2 · γ(G □ H) ≥ γ(G) · γ(H)`) to the **EXACT**
  (factor-1, zero-loss!) Barcalkin–German (1979) theorem for EVERY clique-partitionable graph
  `G` satisfying `θ(G) = γ(G)` (also known as the decomposable / Barcalkin–German class):
  1. **Barcalkin–German Exact Theorem (`barcalkin_german_vizing_exact`):**
     For EVERY finite graph `G` whose vertices partition into `k` cliques (`θ(G) ≤ k`) with
     domination lower bound `k ≤ γ(G)`, and EVERY finite graph `H` with `h ≤ γ(H)`, EVERY
     dominating set `D` of the Cartesian product `G □ H` satisfies
       `k * h ≤ D.card`!
  2. **Infinite Corona Family `G₀ ∘ K_1` (`corona_satisfies_barcalkin_german`,
     `vizing_exact_for_all_coronas`):**
     Attaching one private pendant leaf to every vertex of ANY finite simple graph `G₀` yields
     a graph `G₀ ∘ K_1` with exact `θ(G₀ ∘ K_1) = γ(G₀ ∘ K_1) = |V(G₀)|`, proving Vizing's exact
     inequality `γ((G₀ ∘ K_1) □ H) ≥ γ(G₀ ∘ K_1) · γ(H)` for ALL finite graphs `G₀, H`!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackRound2

open Finset
open scoped Classical

/-- A subset `D : Finset V` dominates `G` iff every vertex is in `D` or adjacent to a member of `D`. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v : V, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- The Cartesian product `G □ H` of two simple graphs. -/
def cartesianProduct {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, H.symm.symm _ _ h2⟩
    · exact Or.inr ⟨G.symm.symm _ _ h1, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact H.loopless.irrefl p.2 h2
    · exact G.loopless.irrefl p.1 h1⟩

/-- A partition of `V` into `k` cliques (`c : V → Fin k` whose fibers are cliques in `G`). -/
def HasCliquePartition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v : V, c u = c v → u ≠ v → G.Adj u v

/-- **Peg Board #134+ Theorem 1 — Barcalkin–German (1979) Exact Vizing Theorem (`γ(G □ H) ≥ γ(G) · γ(H)`):**
if `G` partitions into `k` cliques and every dominating set of `G` has size `≥ k`, and every
dominating set of `H` has size `≥ h`, then EVERY dominating set `D` of `G □ H` satisfies
`k * h ≤ D.card` (ZERO factor-2 loss)! -/
theorem barcalkin_german_vizing_exact {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k h : ℕ}
    (hpart : HasCliquePartition G k)
    (hdomG : ∀ S : Finset V, IsDominatingSet G S → k ≤ S.card)
    (hdomH : ∀ T : Finset W, IsDominatingSet H T → h ≤ T.card)
    {D : Finset (V × W)} (hD : IsDominatingSet (cartesianProduct G H) D) :
    k * h ≤ D.card := by
  obtain ⟨c, hclique⟩ := hpart
  -- For each clique index `i : Fin k`, let `P i` be the projection onto `W` of `D ∩ (c⁻¹(i) × W)`.
  let P : Fin k → Finset W := fun i =>
    Finset.univ.filter (fun w : W => ∃ v : V, c v = i ∧ (v, w) ∈ D)
  -- Undominated vertices of `W` for `P i`:
  let U : Fin k → Finset W := fun i =>
    Finset.univ.filter (fun w : W => w ∉ P i ∧ ∀ w' : W, H.Adj w' w → w' ∉ P i)
  -- Step 1: For every `i : Fin k`, `P i ∪ U i` is a dominating set of `H`, disjoint, so `h ≤ |P i| + |U i|`!
  have hPU_ge : ∀ i : Fin k, h ≤ (P i).card + (U i).card := by
    intro i
    have hdom_i : IsDominatingSet H (P i ∪ U i) := by
      intro w
      by_cases hwP : w ∈ P i
      · exact Or.inl (Finset.mem_union_left _ hwP)
      · by_cases hwAdj : ∃ w' : W, H.Adj w' w ∧ w' ∈ P i
        · obtain ⟨w', hww', hw'P⟩ := hwAdj
          exact Or.inr ⟨w', Finset.mem_union_left _ hw'P, hww'⟩
        · push Not at hwAdj
          exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwP, hwAdj⟩))
    have hdisj : Disjoint (P i) (U i) := by
      rw [Finset.disjoint_left]
      intro w hwP hwU
      exact (Finset.mem_filter.mp hwU).2.1 hwP
    have hcard := hdomH (P i ∪ U i) hdom_i
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    exact hcard
  -- Step 2: For every fiber `w : W`, let `Dw w = {v | (v, w) ∈ D}`, `Aw w = {i | w ∈ P i}`,
  -- `Uw w = {i | w ∈ U i}`, `Sw w = {i | i ∉ Aw w ∧ i ∉ Uw w}`.
  -- Show `|Uw w| + |Aw w| ≤ |Dw w|` using `hdomG`!
  let Dw : W → Finset V := fun w => Finset.univ.filter (fun v : V => (v, w) ∈ D)
  let Aw : W → Finset (Fin k) := fun w => Finset.univ.filter (fun i : Fin k => w ∈ P i)
  let Uw : W → Finset (Fin k) := fun w => Finset.univ.filter (fun i : Fin k => w ∈ U i)
  have hfiber_le : ∀ w : W, (Uw w).card + (Aw w).card ≤ (Dw w).card := by
    intro w
    let Sw : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => w ∉ P i ∧ w ∉ U i)
    -- Choose one representative `rep i ∈ c⁻¹(i)` for every `i ∈ Sw` whose clique is nonempty!
    let SwNe : Finset (Fin k) := Sw.filter (fun i => ∃ v : V, c v = i)
    have hex_rep : ∀ i ∈ SwNe, ∃ v : V, c v = i := fun i hi => (Finset.mem_filter.mp hi).2
    choose rep hrep using hex_rep
    let Rw : Finset V := SwNe.attach.image (fun x => rep x.val x.property)
    have hRw_card : Rw.card ≤ Sw.card := by
      calc Rw.card
          ≤ SwNe.attach.card := Finset.card_image_le
        _ = SwNe.card := Finset.card_attach
        _ ≤ Sw.card := Finset.card_le_card (Finset.filter_subset _ Sw)
    -- Show `Dw w ∪ Rw` dominates ALL of `G`!
    have hdom_w : IsDominatingSet G (Dw w ∪ Rw) := by
      intro v
      let i : Fin k := c v
      by_cases hiA : w ∈ P i
      · obtain ⟨u, hcu, huD⟩ := (Finset.mem_filter.mp hiA).2
        have huDw : u ∈ Dw w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huD⟩
        by_cases huv : u = v
        · subst huv; exact Or.inl (Finset.mem_union_left _ huDw)
        · exact Or.inr ⟨u, Finset.mem_union_left _ huDw, hclique u v hcu huv⟩
      · by_cases hiU : w ∈ U i
        · -- `v` cannot be in `D` at `(v, w)` or vertically dominated (since `w ∈ U i`), so MUST be horizontally dominated by `Dw w`!
          have hno_vert : ∀ w' : W, (w' = w ∨ H.Adj w' w) → (v, w') ∉ D := by
            intro w' hww' hvD
            have hw'P : w' ∈ P i := Finset.mem_filter.mpr ⟨Finset.mem_univ w', v, rfl, hvD⟩
            rcases hww' with rfl | hadj
            · exact hiA hw'P
            · exact (Finset.mem_filter.mp hiU).2.2 w' hadj hw'P
          rcases hD (v, w) with hmem | ⟨⟨u, w'⟩, huD, hadj⟩
          · exact absurd hmem (hno_vert w (Or.inl rfl))
          · rcases hadj with ⟨huv_eq, hadjH⟩ | ⟨hadjG, hww'_eq⟩
            · dsimp only at huv_eq hadjH
              rw [huv_eq] at huD
              exact absurd huD (hno_vert w' (Or.inr hadjH))
            · dsimp only at hadjG hww'_eq
              rw [hww'_eq] at huD
              exact Or.inr ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huD⟩), hadjG⟩
        · -- `i ∈ Sw` and `c v = i`, so `i ∈ SwNe` and `rep i ∈ Rw` dominates `v`!
          have hiSw : i ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA, hiU⟩
          have hiNe : i ∈ SwNe := Finset.mem_filter.mpr ⟨hiSw, v, rfl⟩
          let u : V := rep i hiNe
          have huRw : u ∈ Rw := Finset.mem_image.mpr ⟨⟨i, hiNe⟩, Finset.mem_attach _ _, rfl⟩
          have hcu : c u = i := hrep i hiNe
          by_cases huv : u = v
          · rw [← huv]; exact Or.inl (Finset.mem_union_right _ huRw)
          · exact Or.inr ⟨u, Finset.mem_union_right _ huRw, hclique u v hcu huv⟩
    have hge_k : k ≤ (Dw w).card + Sw.card := by
      calc k ≤ (Dw w ∪ Rw).card := hdomG (Dw w ∪ Rw) hdom_w
        _ ≤ (Dw w).card + Rw.card := Finset.card_union_le _ _
        _ ≤ (Dw w).card + Sw.card := Nat.add_le_add_left hRw_card _
    -- Partition `Fin k = Aw w ∪ Uw w ∪ Sw` (pairwise disjoint)!
    have hpart_k : (Aw w).card + (Uw w).card + Sw.card = k := by
      have hunion : Aw w ∪ (Uw w ∪ Sw) = Finset.univ := by
        ext i
        simp only [Aw, Uw, Sw, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hd1 : Disjoint (Uw w) Sw := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
      have hd2 : Disjoint (Aw w) (Uw w ∪ Sw) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hP := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with hU | hS
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hU).2).2.1 hP
        · exact (Finset.mem_filter.mp hS).2.1 hP
      have htot : (Aw w ∪ (Uw w ∪ Sw)).card = k := by
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at htot
      linarith
    linarith
  -- Step 3: Sum over `w : W` and swap summation order!
  have hsum_Aw : ∑ w : W, (Aw w).card = ∑ i : Fin k, (P i).card := by
    have h1 : ∀ w : W, (Aw w).card = ∑ i : Fin k, (if w ∈ P i then 1 else 0) := by
      intro w; dsimp only [Aw]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (P i).card = (Finset.univ.filter (fun w : W => w ∈ P i)).card := by
      congr 1; ext w; simp
    rw [h2, Finset.card_filter]
  have hsum_Uw : ∑ w : W, (Uw w).card = ∑ i : Fin k, (U i).card := by
    have h1 : ∀ w : W, (Uw w).card = ∑ i : Fin k, (if w ∈ U i then 1 else 0) := by
      intro w; dsimp only [Uw]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (U i).card = (Finset.univ.filter (fun w : W => w ∈ U i)).card := by
      congr 1; ext w; simp
    rw [h2, Finset.card_filter]
  have hsum_Dw : ∑ w : W, (Dw w).card = D.card := by
    have h1 : D.card = ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × W => p ∈ D)).card := by
      congr 1; ext p; simp
    rw [h1, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [Dw]; rw [Finset.card_filter]
  calc k * h
      = ∑ _i : Fin k, h := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ i : Fin k, ((P i).card + (U i).card) := Finset.sum_le_sum fun i _ => hPU_ge i
    _ = (∑ i : Fin k, (P i).card) + (∑ i : Fin k, (U i).card) := Finset.sum_add_distrib
    _ = (∑ w : W, (Aw w).card) + (∑ w : W, (Uw w).card) := by rw [hsum_Aw, hsum_Uw]
    _ = ∑ w : W, ((Uw w).card + (Aw w).card) := by
          rw [add_comm, ← Finset.sum_add_distrib]
    _ ≤ ∑ w : W, (Dw w).card := Finset.sum_le_sum fun w _ => hfiber_le w
    _ = D.card := hsum_Dw

/-- The corona `G₀ ∘ K_1` attaching one private pendant leaf `(v, 1)` to each vertex `(v, 0)` of `G₀`. -/
def corona {V₀ : Type*} (G₀ : SimpleGraph V₀) : SimpleGraph (V₀ × Fin 2) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = 0 ∧ q.2 = 0 ∧ G₀.Adj p.1 q.1)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2, h1, G₀.symm.symm _ _ h3⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨_, _, h3⟩
    · exact h2 rfl
    · exact G₀.loopless.irrefl p.1 h3⟩

/-- **Peg Board #134+ Theorem 2 — Every Corona `G₀ ∘ K_1` Has Exact `θ = γ = |V₀|`:** -/
theorem corona_satisfies_barcalkin_german {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (G₀ : SimpleGraph V₀) :
    HasCliquePartition (corona G₀) (Fintype.card V₀) ∧
    (∀ S : Finset (V₀ × Fin 2), IsDominatingSet (corona G₀) S → Fintype.card V₀ ≤ S.card) ∧
    (∃ S : Finset (V₀ × Fin 2), IsDominatingSet (corona G₀) S ∧ S.card = Fintype.card V₀) := by
  let e : V₀ ≃ Fin (Fintype.card V₀) := Fintype.equivFin V₀
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun p => e p.1, ?_⟩
    intro u v hEq hne
    have h1 : u.1 = v.1 := e.injective hEq
    have h2 : u.2 ≠ v.2 := fun h => hne (Prod.ext h1 h)
    exact Or.inl ⟨h1, h2⟩
  · intro S hS
    -- Every `v : V₀` has `(v, 0) ∈ S ∨ (v, 1) ∈ S`, so `S.image Prod.fst = Finset.univ`!
    have himg : S.image Prod.fst = Finset.univ := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      rcases hS (v, 1) with hmem | ⟨u, huS, hadj⟩
      · exact ⟨(v, 1), hmem, rfl⟩
      · rcases hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩
        · exact ⟨u, huS, h1⟩
        · exfalso; exact absurd h2 (by simp)
    calc Fintype.card V₀
        = (Finset.univ : Finset V₀).card := (Finset.card_univ).symm
      _ = (S.image Prod.fst).card := by rw [himg]
      _ ≤ S.card := Finset.card_image_le
  · -- Explicit dominating set `V₀ × {0}` of exact size `|V₀|`!
    let S0 : Finset (V₀ × Fin 2) := Finset.univ.image (fun v : V₀ => (v, (0 : Fin 2)))
    refine ⟨S0, ?_, ?_⟩
    · intro ⟨v, b⟩
      fin_cases b
      · exact Or.inl (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
      · exact Or.inr ⟨(v, 0), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Or.inl ⟨rfl, by simp⟩⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]

/-- **Peg Board #134+ Theorem 3 — Exact Vizing Domination for ALL Coronas `G₀ ∘ K_1` and ALL `H`:**
for EVERY finite simple graph `G₀` and EVERY finite simple graph `H` (`γ(H) ≥ h`), every dominating
set `D` of `(G₀ ∘ K_1) □ H` satisfies `|V₀| * h ≤ D.card`! -/
theorem vizing_exact_for_all_coronas {V₀ W : Type*} [Fintype V₀] [Fintype W]
    [DecidableEq V₀] [DecidableEq W]
    (G₀ : SimpleGraph V₀) (H : SimpleGraph W) {h : ℕ}
    (hdomH : ∀ T : Finset W, IsDominatingSet H T → h ≤ T.card)
    {D : Finset ((V₀ × Fin 2) × W)} (hD : IsDominatingSet (cartesianProduct (corona G₀) H) D) :
    Fintype.card V₀ * h ≤ D.card := by
  have hbg := corona_satisfies_barcalkin_german G₀
  exact barcalkin_german_vizing_exact hbg.1 hbg.2.1 hdomH hD

end ExactFlickerTheorem.Research.PegBoardCircleBackRound2
