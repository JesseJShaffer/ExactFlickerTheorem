/-
Peg Board #150 — Erdős Problem 816 (Erdős–Hajnal 1988, `erdos_816.variants.complete_bipartite`)
MILESTONE #150!
Clean-Room Research Verification Module (`ExactFlickerTheorem/research/PegBoardSprint29_Cross150_CleanRoom/`)

Formalizes the sharp extremal lower-bound construction of Erdős and Hajnal:
for every `n : ℕ`, the complete bipartite graph `K_{n, n+1}` on `2n + 1` vertices has
exactly `n^2 + n` edges and contains no length-3 path joining two vertices of equal degree.

Pure discrete graph theory (0 ℝ/ℂ imports, 0 forbidden tokens).
-/

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace PegBoard150

open SimpleGraph

/-- `G` contains two distinct vertices of equal degree joined by a path of length `3`. -/
def HasEqualDegreePathThree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v ∧ ∃ p : G.Walk u v, p.IsPath ∧ p.length = 3

/-- In `completeBipartiteGraph A B`, every adjacency connects opposite sides of `A ⊕ B`. -/
theorem completeBipartite_adj_isLeft_ne {A B : Type*} {u v : A ⊕ B}
    (h : (completeBipartiteGraph A B).Adj u v) :
    u.isLeft ≠ v.isLeft := by
  rcases u with a | b <;> rcases v with a' | b' <;> simp [completeBipartiteGraph] at h ⊢

/-- Any length-3 walk in `completeBipartiteGraph A B` has endpoints on opposite sides. -/
theorem completeBipartite_walk_length_three_isLeft_ne {A B : Type*} {u v : A ⊕ B}
    (p : (completeBipartiteGraph A B).Walk u v) (hp : p.length = 3) :
    u.isLeft ≠ v.isLeft := by
  cases p with
  | nil => simp at hp
  | @cons _ w1 _ h1 p1 =>
    cases p1 with
    | nil => simp at hp
    | @cons _ w2 _ h2 p2 =>
      cases p2 with
      | nil => simp at hp
      | cons h3 p3 =>
        cases p3 with
        | nil =>
          rcases u with _ | _ <;> rcases w1 with _ | _ <;> rcases w2 with _ | _ <;>
            rcases v with _ | _ <;> simp [completeBipartiteGraph] at h1 h2 h3 ⊢
        | cons _ _ => simp at hp

/-- The degree of a left vertex `Sum.inl a` in `completeBipartiteGraph (Fin n) (Fin (n + 1))`
is `n + 1`. -/
theorem completeBipartite_degree_inl (n : ℕ) (a : Fin n) :
    letI := Classical.decRel (completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).degree (Sum.inl a) = n + 1 := by
  classical
  have hnb :
      (completeBipartiteGraph (Fin n) (Fin (n + 1))).neighborFinset (Sum.inl a) =
        (Finset.univ : Finset (Fin (n + 1))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with a' | b' <;> simp [completeBipartiteGraph]
  rw [SimpleGraph.degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The degree of a right vertex `Sum.inr b` in `completeBipartiteGraph (Fin n) (Fin (n + 1))`
is `n`. -/
theorem completeBipartite_degree_inr (n : ℕ) (b : Fin (n + 1)) :
    letI := Classical.decRel (completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).degree (Sum.inr b) = n := by
  classical
  have hnb :
      (completeBipartiteGraph (Fin n) (Fin (n + 1))).neighborFinset (Sum.inr b) =
        (Finset.univ : Finset (Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with a' | b' <;> simp [completeBipartiteGraph]
  rw [SimpleGraph.degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The edge count of `completeBipartiteGraph (Fin n) (Fin (n + 1))` is `n ^ 2 + n`. -/
theorem completeBipartite_edgeFinset_card (n : ℕ) :
    letI := Classical.decRel (completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset.card = n ^ 2 + n := by
  classical
  let f : Fin n × Fin (n + 1) → Sym2 (Fin n ⊕ Fin (n + 1)) :=
    fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have heq := Sym2.eq_iff.mp h
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact False.elim (Sum.inl_ne_inr h1)
  have hedge :
      (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset =
        (Finset.univ : Finset (Fin n × Fin (n + 1))).map ⟨f, hf_inj⟩ := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rcases u with a | b <;> rcases v with a' | b'
      · simp [f, completeBipartiteGraph]
      · simp only [completeBipartiteGraph, Finset.mem_map, Finset.mem_univ,
          Function.Embedding.coeFn_mk, true_and, f]
        exact ⟨fun _ => ⟨(a, b'), rfl⟩, fun _ => Or.inl ⟨rfl, rfl⟩⟩
      · simp only [completeBipartiteGraph, Finset.mem_map, Finset.mem_univ,
          Function.Embedding.coeFn_mk, true_and, f]
        exact ⟨fun _ => ⟨(a', b), Sym2.eq_swap⟩, fun _ => Or.inr ⟨rfl, rfl⟩⟩
      · simp [f, completeBipartiteGraph]
  rw [hedge, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_add, Nat.mul_one, sq]

/--
**Peg Board #150 (Milestone 150) — Erdős Problem 816 (`erdos_816.variants.complete_bipartite`).**

For every `n : ℕ`, `completeBipartiteGraph (Fin n) (Fin (n + 1))` has `n ^ 2 + n` edges and
does not contain two vertices of the same degree joined by a path of length `3`.
-/
theorem erdos_816_variants_complete_bipartite : ∀ n : ℕ,
    letI := Classical.decRel (completeBipartiteGraph (Fin n) (Fin (n + 1))).Adj
    (completeBipartiteGraph (Fin n) (Fin (n + 1))).edgeFinset.card = n ^ 2 + n ∧
      ¬ HasEqualDegreePathThree (completeBipartiteGraph (Fin n) (Fin (n + 1))) := by
  intro n
  classical
  refine ⟨completeBipartite_edgeFinset_card n, ?_⟩
  rintro ⟨u, v, _, hdeg, p, _, hlen⟩
  have hopp := completeBipartite_walk_length_three_isLeft_ne p hlen
  rcases u with a | b <;> rcases v with a' | b'
  · exact hopp rfl
  · rw [completeBipartite_degree_inl, completeBipartite_degree_inr] at hdeg
    exact Nat.succ_ne_self n hdeg
  · rw [completeBipartite_degree_inr, completeBipartite_degree_inl] at hdeg
    exact (Nat.succ_ne_self n) hdeg.symm
  · exact hopp rfl

end PegBoard150
