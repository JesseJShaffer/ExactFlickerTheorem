import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Peg Board Point #34 — Erdős Problem 1008 (Folkman's `K_{n, n^2}` Counterexample)

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjectures/ErdosProblems/1008.lean :: Erdos1008.erdos_1008.variants.folkman`

Proof overview:
1. The edges of `completeBipartiteGraph (Fin n) (Fin (n ^ 2))` correspond bijectively with
   `Fin n × Fin (n ^ 2)` via `(x, y) ↦ s(Sum.inl x, Sum.inr y)`, yielding `n * n ^ 2 = n ^ 3`.
2. For any subgraph `H ≤ K_{n, n^2}` with `n ^ 2 + n.choose 2 < H.edgeSet.ncard`, let `N y` be
   the neighborhood of `Sum.inr y` on the left part `Fin n`. Double-counting yields
   `∑ y, (N y).card = H.edgeSet.ncard > n ^ 2 + n.choose 2`, so
   `n.choose 2 < ∑ y, ((N y).card - 1) ≤ ∑ y, ((N y).powersetCard 2).card`.
3. Since every 2-subset of `N y` lies in `univ.powersetCard 2` (of size `n.choose 2`), the
   families `(N y).powersetCard 2` cannot be pairwise disjoint, giving two distinct vertices
   `y₁ ≠ y₂` sharing two distinct neighbors `x₁ ≠ x₂`, which embeds `cycleGraph 4` into `H`.
-/

open SimpleGraph

namespace Erdos1008

private def pairEdge {n : ℕ} (p : Fin n × Fin (n ^ 2)) : Sym2 (Fin n ⊕ Fin (n ^ 2)) :=
  s(Sum.inl p.1, Sum.inr p.2)

private lemma pairEdge_injective (n : ℕ) : Function.Injective (pairEdge (n := n)) := by
  intro p q hpq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · exact absurd h1 (by simp)

private lemma completeBipartite_edgeSet_eq (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet =
      pairEdge '' (Set.univ : Set (Fin n × Fin (n ^ 2))) := by
  ext e
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with x | y <;> rcases v with x' | y'
      · simp [completeBipartiteGraph] at he
      · exact ⟨(x, y'), Set.mem_univ _, rfl⟩
      · exact ⟨(x', y), Set.mem_univ _, Sym2.eq_swap⟩
      · simp [completeBipartiteGraph] at he
  · rintro ⟨⟨x, y⟩, -, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

private lemma completeBipartite_ncard (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3 := by
  rw [completeBipartite_edgeSet_eq n, Set.ncard_image_of_injective _ (pairEdge_injective n),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  calc
    n * n ^ 2 = n ^ 2 * n := Nat.mul_comm n (n ^ 2)
    _ = n ^ 3 := rfl

private lemma sub_one_le_choose_two : ∀ d : ℕ, d - 1 ≤ d.choose 2
  | 0 => Nat.zero_le _
  | 1 => Nat.zero_le _
  | m + 2 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    exact Nat.le_add_right (m + 1) ((m + 1).choose 2)

private lemma fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Fin 4) : P i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | v + 4 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 4 v))

private lemma c4_copy_of_biclique {n : ℕ} {H : SimpleGraph (Fin n ⊕ Fin (n ^ 2))}
    {x₁ x₂ : Fin n} {y₁ y₂ : Fin (n ^ 2)}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h11 : H.Adj (Sum.inl x₁) (Sum.inr y₁))
    (h21 : H.Adj (Sum.inl x₂) (Sum.inr y₁))
    (h12 : H.Adj (Sum.inl x₁) (Sum.inr y₂))
    (h22 : H.Adj (Sum.inl x₂) (Sum.inr y₂)) :
    cycleGraph 4 ⊑ H := by
  let f : Fin 4 → Fin n ⊕ Fin (n ^ 2) := fun i =>
    match i.val with
    | 0 => Sum.inl x₁
    | 1 => Sum.inr y₁
    | 2 => Sum.inl x₂
    | _ => Sum.inr y₂
  have hf_inj : Function.Injective f := by
    intro a b
    refine fin4_cases (P := fun a => ∀ b, f a = f b → a = b) ?_ ?_ ?_ ?_ a b
    · refine fin4_cases (P := fun b => f 0 = f b → 0 = b) (fun _ => rfl) ?_ ?_ ?_
      · intro h; exact absurd h (by simp [f])
      · intro h; exact absurd (Sum.inl.inj h) hx
      · intro h; exact absurd h (by simp [f])
    · refine fin4_cases (P := fun b => f 1 = f b → 1 = b) ?_ (fun _ => rfl) ?_ ?_
      · intro h; exact absurd h (by simp [f])
      · intro h; exact absurd h (by simp [f])
      · intro h; exact absurd (Sum.inr.inj h) hy
    · refine fin4_cases (P := fun b => f 2 = f b → 2 = b) ?_ ?_ (fun _ => rfl) ?_
      · intro h; exact absurd (Sum.inl.inj h).symm hx
      · intro h; exact absurd h (by simp [f])
      · intro h; exact absurd h (by simp [f])
    · refine fin4_cases (P := fun b => f 3 = f b → 3 = b) ?_ ?_ ?_ (fun _ => rfl)
      · intro h; exact absurd h (by simp [f])
      · intro h; exact absurd (Sum.inr.inj h).symm hy
      · intro h; exact absurd h (by simp [f])
  have hf_map : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → H.Adj (f a) (f b) := by
    intro a b
    refine fin4_cases (P := fun a => ∀ b, (cycleGraph 4).Adj a b → H.Adj (f a) (f b))
      ?_ ?_ ?_ ?_ a b
    · refine fin4_cases (P := fun b => (cycleGraph 4).Adj 0 b → H.Adj (f 0) (f b))
        ?_ ?_ ?_ ?_
      · intro h; simp [cycleGraph] at h
      · intro _; exact h11
      · intro h; simp [cycleGraph, Fin.ext_iff] at h; cases h
      · intro _; exact h12
    · refine fin4_cases (P := fun b => (cycleGraph 4).Adj 1 b → H.Adj (f 1) (f b))
        ?_ ?_ ?_ ?_
      · intro _; exact (H.adj_comm _ _).mp h11
      · intro h; simp [cycleGraph] at h
      · intro _; exact (H.adj_comm _ _).mp h21
      · intro h; simp [cycleGraph, Fin.ext_iff] at h
    · refine fin4_cases (P := fun b => (cycleGraph 4).Adj 2 b → H.Adj (f 2) (f b))
        ?_ ?_ ?_ ?_
      · intro h; simp [cycleGraph, Fin.ext_iff] at h; cases h
      · intro _; exact h21
      · intro h; simp [cycleGraph] at h
      · intro _; exact h22
    · refine fin4_cases (P := fun b => (cycleGraph 4).Adj 3 b → H.Adj (f 3) (f b))
        ?_ ?_ ?_ ?_
      · intro _; exact (H.adj_comm _ _).mp h12
      · intro h; simp [cycleGraph, Fin.ext_iff] at h
      · intro _; exact (H.adj_comm _ _).mp h22
      · intro h; simp [cycleGraph] at h
  exact ⟨⟨⟨f, fun h => hf_map h⟩, hf_inj⟩⟩

/--
Folkman's counterexample $K_{n,n^2}$, which has $n^3$ edges, and yet every subgraph with
$>n^2+\binom{n}{2}$ edges contains a $C_4$.
-/
theorem erdos_1008.variants.folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  refine ⟨completeBipartite_ncard n, ?_⟩
  intro H hH hcard
  let : DecidableRel H.Adj := Classical.decRel H.Adj
  let E_H : Finset (Fin n × Fin (n ^ 2)) :=
    Finset.univ.filter (fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2))
  let N : Fin (n ^ 2) → Finset (Fin n) := fun y =>
    Finset.univ.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y))
  have hEdgeSet : H.edgeSet = pairEdge '' (E_H : Set (Fin n × Fin (n ^ 2))) := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have hG : (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).Adj u v := hH he
        rcases u with x | y <;> rcases v with x' | y'
        · simp [completeBipartiteGraph] at hG
        · exact ⟨(x, y'), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩), rfl⟩
        · exact ⟨(x', y),
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.adj_comm _ _).mp he⟩),
            Sym2.eq_swap⟩
        · simp [completeBipartiteGraph] at hG
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hxy)).2
  have hncard : H.edgeSet.ncard = E_H.card := by
    rw [hEdgeSet, Set.ncard_image_of_injective _ (pairEdge_injective n), Set.ncard_coe_finset]
  let embY : Fin (n ^ 2) → Fin n ↪ Fin n × Fin (n ^ 2) := fun y =>
    ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩
  have hE_eq : E_H = Finset.univ.biUnion (fun y : Fin (n ^ 2) => (N y).map (embY y)) := by
    ext ⟨x, y⟩
    simp only [E_H, N, embY, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · intro h
      exact ⟨y, x, h, rfl⟩
    · rintro ⟨y', x', h, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact h
  have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n ^ 2)))
      (fun y => (N y).map (embY y)) := by
    intro y₁ _ y₂ _ hyne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, embY] at hp₁ hp₂
    rcases hp₁ with ⟨x₁, -, rfl⟩
    rcases hp₂ with ⟨x₂, -, h2⟩
    exact hyne (Prod.mk.inj h2).2.symm
  have hE_card : E_H.card = ∑ y : Fin (n ^ 2), (N y).card := by
    rw [hE_eq, Finset.card_biUnion hE_disj]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Finset.card_map _
  have hsum_le : ∑ y : Fin (n ^ 2), (N y).card ≤
      (∑ y : Fin (n ^ 2), ((N y).card - 1)) + n ^ 2 := by
    calc
      ∑ y : Fin (n ^ 2), (N y).card
          ≤ ∑ y : Fin (n ^ 2), (((N y).card - 1) + 1) := by
            refine Finset.sum_le_sum fun y _ => ?_
            cases (N y).card with
            | zero => exact Nat.zero_le _
            | succ k => exact le_rfl
      _ = (∑ y : Fin (n ^ 2), ((N y).card - 1)) + ∑ _y : Fin (n ^ 2), 1 :=
            Finset.sum_add_distrib
      _ = (∑ y : Fin (n ^ 2), ((N y).card - 1)) + n ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
  have hsub_gt : n.choose 2 < ∑ y : Fin (n ^ 2), ((N y).card - 1) := by
    have h1 : n ^ 2 + n.choose 2 < (∑ y : Fin (n ^ 2), ((N y).card - 1)) + n ^ 2 := by
      rw [hncard, hE_card] at hcard
      exact Nat.lt_of_lt_of_le hcard hsum_le
    rw [Nat.add_comm (n ^ 2) (n.choose 2)] at h1
    exact Nat.lt_of_add_lt_add_right h1
  have hchoose_gt : n.choose 2 < ∑ y : Fin (n ^ 2), ((N y).powersetCard 2).card := by
    calc
      n.choose 2 < ∑ y : Fin (n ^ 2), ((N y).card - 1) := hsub_gt
      _ ≤ ∑ y : Fin (n ^ 2), ((N y).card).choose 2 :=
            Finset.sum_le_sum fun y _ => sub_one_le_choose_two (N y).card
      _ = ∑ y : Fin (n ^ 2), ((N y).powersetCard 2).card := by
            refine Finset.sum_congr rfl fun y _ => (Finset.card_powersetCard 2 (N y)).symm
  have hbiUnion_le :
      (Finset.univ.biUnion (fun y : Fin (n ^ 2) => (N y).powersetCard 2)).card ≤ n.choose 2 := by
    have hsub : Finset.univ.biUnion (fun y : Fin (n ^ 2) => (N y).powersetCard 2) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      rw [Finset.biUnion_subset]
      intro y _
      exact Finset.powersetCard_mono (Finset.subset_univ _)
    calc
      (Finset.univ.biUnion (fun y : Fin (n ^ 2) => (N y).powersetCard 2)).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := Finset.card_le_card hsub
      _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hnot_disj : ¬ Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n ^ 2)))
      (fun y => (N y).powersetCard 2) := by
    intro hdisj
    have heq := Finset.card_biUnion (s := (Finset.univ : Finset (Fin (n ^ 2))))
      (t := fun y => (N y).powersetCard 2) hdisj
    rw [← heq] at hchoose_gt
    exact Nat.not_lt_of_ge hbiUnion_le hchoose_gt
  rw [Set.PairwiseDisjoint, Set.Pairwise] at hnot_disj
  push Not at hnot_disj
  rcases hnot_disj with ⟨y₁, -, y₂, -, hyne, hnd⟩
  rw [Function.onFun, Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨S, hS1, hS2⟩
  rw [Finset.mem_powersetCard] at hS1 hS2
  rcases Finset.card_eq_two.mp hS1.2 with ⟨x₁, x₂, hxne, rfl⟩
  have hx1y1 : H.Adj (Sum.inl x₁) (Sum.inr y₁) :=
    (Finset.mem_filter.mp (hS1.1 (Finset.mem_insert_self x₁ {x₂}))).2
  have hx2y1 : H.Adj (Sum.inl x₂) (Sum.inr y₁) :=
    (Finset.mem_filter.mp (hS1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))).2
  have hx1y2 : H.Adj (Sum.inl x₁) (Sum.inr y₂) :=
    (Finset.mem_filter.mp (hS2.1 (Finset.mem_insert_self x₁ {x₂}))).2
  have hx2y2 : H.Adj (Sum.inl x₂) (Sum.inr y₂) :=
    (Finset.mem_filter.mp (hS2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)))).2
  exact c4_copy_of_biclique hxne hyne hx1y1 hx2y1 hx1y2 hx2y2

end Erdos1008
