import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board Point #50 — Sharpness of Sumner's Universal Tournament Conjecture

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`:
  - `Digraph.IsTournament`
  - `Digraph.IsOrientation`
  - `Digraph.Hom` (`→g`)
- `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`:
  - `SumnerUniversalTournamentConjecture.IsOrientedTree`
  - `SumnerUniversalTournamentConjecture.Embeds`
  - `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp` (Point #50)

Proof overview:
For every `n ≥ 2`:
1. Take `W = Fin n` with the out-star digraph `D.Adj u v ↔ u.val = 0 ∧ v.val ≠ 0`.
   Its underlying simple graph `starGraph n` is connected (every vertex is adjacent to `0`)
   and acyclic (any closed walk of length `≥ 3` visits `0` at least twice in `support.tail`),
   so `D` is an oriented tree on `n` vertices.
2. Take `V = Fin (2 * n - 3)` with the cyclic regular tournament
   `G.Adj a b ↔ 0 < (b + m - a) % m ∧ (b + m - a) % m ≤ n - 2` where `m = 2 * n - 3`.
   Every vertex in `G` has out-degree `n - 2`, whereas vertex `0` in `D` has `n - 1`
   out-neighbors, so no injective digraph homomorphism `D →g G` can exist.
-/

/--
Verbatim 2-line `Digraph` structure from `Mathlib.Combinatorics.Digraph.Basic`
(inlined for read-only verification without rebuilding Mathlib `.olean`s).
-/
@[ext]
structure Digraph (V : Type*) where
  /-- The adjacency relation of a digraph. -/
  Adj : V → V → Prop

namespace Digraph

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

end Digraph

open SimpleGraph Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f

section SharpConstruction

/-- Undirected star graph centered at `0` on `Fin n`. -/
private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starGraph_connected {n : ℕ} (hn : 1 ≤ n) : (starGraph n).Connected := by
  let z : Fin n := ⟨0, by linarith⟩
  have hz_reach : ∀ u : Fin n, (starGraph n).Reachable u z := by
    intro u
    rcases em (u.val = 0) with hu0 | hu0
    · have huz : u = z := Fin.ext hu0
      rw [huz]
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hu0⟩)
  have : Nonempty (Fin n) := ⟨z⟩
  exact ⟨fun u v => (hz_reach u).trans (hz_reach v).symm⟩

private lemma starGraph_isAcyclic (n : ℕ) : (starGraph n).IsAcyclic := by
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  cases p with
  | nil => simp at hlen
  | cons h01 p1 =>
    rename_i v1
    cases p1 with
    | nil => simp at hlen
    | cons h12 p2 =>
      rename_i v2
      cases p2 with
      | nil => simp at hlen
      | cons h23 q =>
        rename_i v3
        have htail : (SimpleGraph.Walk.cons h01
            (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 q))).support.tail =
            v1 :: v2 :: q.support := by
          simp [SimpleGraph.Walk.support_cons]
        rw [htail] at hnodup
        rcases em (u.val = 0) with hu0 | hu0
        · have hv1 : v1.val ≠ 0 := by
            rcases h01 with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact (h hu0).elim
          have hv2 : v2.val = 0 := by
            rcases h12 with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hv1 h).elim
            · exact h
          have hv2u : v2 = u := Fin.ext (hv2.trans hu0.symm)
          have hu_mem : u ∈ q.support := SimpleGraph.Walk.end_mem_support q
          rw [hv2u] at hnodup
          have hnodup2 : (u :: q.support).Nodup := (List.nodup_cons.mp hnodup).2
          exact (List.nodup_cons.mp hnodup2).1 hu_mem
        · have hv1 : v1.val = 0 := by
            rcases h01 with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hu0 h).elim
            · exact h
          have hv2 : v2.val ≠ 0 := by
            rcases h12 with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact (h hv1).elim
          have hv3 : v3.val = 0 := by
            rcases h23 with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hv2 h).elim
            · exact h
          have hv1v3 : v1 = v3 := Fin.ext (hv1.trans hv3.symm)
          have hv3_mem : v3 ∈ q.support := SimpleGraph.Walk.start_mem_support q
          rw [hv1v3] at hnodup
          exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem v2 hv3_mem)

private lemma starGraph_isTree {n : ℕ} (hn : 1 ≤ n) : (starGraph n).IsTree :=
  ⟨starGraph_connected hn, starGraph_isAcyclic n⟩

/-- Out-star digraph on `Fin n` with arcs `0 → v` for all `v ≠ 0`. -/
private def outStar (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val = 0 ∧ v.val ≠ 0

private instance (n : ℕ) : DecidableRel (outStar n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.val = 0 ∧ v.val ≠ 0))

private lemma outStar_isOrientedTree {n : ℕ} (hn : 1 ≤ n) : IsOrientedTree (outStar n) := by
  refine ⟨starGraph n, starGraph_isTree hn, ?_, ?_⟩
  · intro u v h
    exact Or.inl h
  · intro u v h
    rcases h with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
    · constructor
      · intro _ hba
        exact hv0 hba.1
      · intro _
        exact ⟨hu0, hv0⟩
    · constructor
      · intro hab _
        exact hu0 hab.1
      · intro hnot
        exact (hnot ⟨hv0, hu0⟩).elim

/-- Cyclic regular tournament on `Fin (2 * n - 3)` where each vertex has out-degree `n - 2`. -/
private def cycTourn (n : ℕ) : Digraph (Fin (2 * n - 3)) where
  Adj a b :=
    let m := 2 * n - 3
    let d := (b.val + m - a.val) % m
    0 < d ∧ d ≤ n - 2

private instance (n : ℕ) : DecidableRel (cycTourn n).Adj :=
  fun a b =>
    let m := 2 * n - 3
    let d := (b.val + m - a.val) % m
    inferInstanceAs (Decidable (0 < d ∧ d ≤ n - 2))

private lemma cycDiff_eq_of_lt {m a b : ℕ} (hb : b < m) (hab : a < b) :
    (b + m - a) % m = b - a := by
  have h1 : b + m - a = (b - a) + m := by
    have : a ≤ b := le_of_lt hab
    have hsub1 : (b - a) + a = b := Nat.sub_add_cancel this
    have hsub2 : (b + m - a) + a = b + m := Nat.sub_add_cancel (by linarith)
    linarith
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt]
  have : (b - a) + a = b := Nat.sub_add_cancel (le_of_lt hab)
  linarith

private lemma cycDiff_eq_of_gt {m a b : ℕ} (ha : a < m) (hba : b < a) :
    (b + m - a) % m = b + m - a := by
  apply Nat.mod_eq_of_lt
  have hsub : (b + m - a) + a = b + m := Nat.sub_add_cancel (by linarith)
  linarith

private lemma cycDiff_add_rev {m a b : ℕ} (ha : a < m) (hb : b < m) (hne : a ≠ b) :
    (b + m - a) % m + (a + m - b) % m = m ∧
    0 < (b + m - a) % m ∧ 0 < (a + m - b) % m := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [cycDiff_eq_of_lt hb hab, cycDiff_eq_of_gt hb hab]
    have h1 : (b - a) + a = b := Nat.sub_add_cancel (le_of_lt hab)
    have h2 : (a + m - b) + b = a + m := Nat.sub_add_cancel (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [cycDiff_eq_of_gt ha hba, cycDiff_eq_of_lt ha hba]
    have h1 : (a - b) + b = a := Nat.sub_add_cancel (le_of_lt hba)
    have h2 : (b + m - a) + a = b + m := Nat.sub_add_cancel (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma cycTourn_isTournament {n : ℕ} (hn : 2 ≤ n) : (cycTourn n).IsTournament := by
  set m := 2 * n - 3 with hm_def
  have hm_eq : m = 2 * (n - 2) + 1 := by
    have h1 : (2 * n - 3) + 3 = 2 * n := Nat.sub_add_cancel (by linarith)
    have h2 : (n - 2) + 2 = n := Nat.sub_add_cancel hn
    linarith
  constructor
  · intro v h
    have hsub : v.val + m - v.val = m := Nat.add_sub_cancel_left v.val m
    have hpos : 0 < (v.val + m - v.val) % m := h.1
    rw [hsub, Nat.mod_self] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases cycDiff_add_rev u.isLt v.isLt hne with ⟨hsum, hpos1, hpos2⟩
    constructor
    · intro h1 h2
      have hle1 : (v.val + m - u.val) % m ≤ n - 2 := h1.2
      have hle2 : (u.val + m - v.val) % m ≤ n - 2 := h2.2
      linarith
    · intro hnot
      refine ⟨hpos1, ?_⟩
      by_contra hgt
      have hge : n - 2 + 1 ≤ (v.val + m - u.val) % m := lt_of_not_ge hgt
      have hle2 : (u.val + m - v.val) % m ≤ n - 2 := by linarith
      exact hnot ⟨hpos2, hle2⟩

private lemma cycDiff_inj {m a b1 b2 : ℕ} (ha : a < m) (hb1 : b1 < m) (hb2 : b2 < m)
    (heq : (b1 + m - a) % m = (b2 + m - a) % m) : b1 = b2 := by
  have hmod1 : ((b1 + m - a) % m + a) % m = b1 := by
    rw [Nat.mod_add_mod]
    have hsub : b1 + m - a + a = b1 + m := Nat.sub_add_cancel (by linarith)
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hb1]
  have hmod2 : ((b2 + m - a) % m + a) % m = b2 := by
    rw [Nat.mod_add_mod]
    have hsub : b2 + m - a + a = b2 + m := Nat.sub_add_cancel (by linarith)
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hb2]
  rw [← hmod1, heq, hmod2]

private lemma not_embeds_outStar_cycTourn {n : ℕ} (hn : 2 ≤ n) :
    ¬ Embeds (outStar n) (cycTourn n) := by
  rintro ⟨f, hfinj⟩
  set m := 2 * n - 3 with hm_def
  let z : Fin n := ⟨0, by linarith⟩
  let U : Finset (Fin n) := Finset.univ.erase z
  let h : Fin n → ℕ := fun u => ((f u).val + m - (f z).val) % m
  have hU_card : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  have himg_sub : U.image h ⊆ Finset.Icc 1 (n - 2) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨u, huU, rfl⟩
    have huz : u ≠ z := (Finset.mem_erase.mp huU).1
    have hu0 : u.val ≠ 0 := fun hv => huz (Fin.ext hv)
    have hadj : (cycTourn n).Adj (f z) (f u) := f.map_adj' ⟨rfl, hu0⟩
    exact Finset.mem_Icc.mpr ⟨hadj.1, hadj.2⟩
  have h_inj : Set.InjOn h (U : Set (Fin n)) := by
    intro u1 _ u2 _ heq
    have hval := cycDiff_inj (f z).isLt (f u1).isLt (f u2).isLt heq
    exact hfinj (Fin.ext hval)
  have hcard_le : U.card ≤ (Finset.Icc 1 (n - 2)).card := by
    rw [← Finset.card_image_of_injOn h_inj]
    exact Finset.card_le_card himg_sub
  rw [hU_card, Nat.card_Icc, Nat.add_sub_cancel] at hcard_le
  have hsub1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  have hsub2 : (n - 2) + 2 = n := Nat.sub_add_cancel hn
  linarith

end SharpConstruction

/--
**The bound $2n - 2$ would be sharp.**

For every $n \ge 2$ there is an oriented tree on $n$ vertices — the out-star, with arcs from a
centre to the $n - 1$ other vertices — that embeds in no regular tournament on $2n - 3$ vertices:
every vertex of such a tournament has out-degree $n - 2 < n - 1$.
-/
theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  refine ⟨Fin n, inferInstance, inferInstance, outStar n, inferInstance,
    Fintype.card_fin n, outStar_isOrientedTree (by linarith),
    Fin (2 * n - 3), inferInstance, inferInstance, cycTourn n, inferInstance,
    Fintype.card_fin (2 * n - 3), cycTourn_isTournament hn, not_embeds_outStar_cycTourn hn⟩

end SumnerUniversalTournamentConjecture
