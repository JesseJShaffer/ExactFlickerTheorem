/-
Peg Board #149 — Erdős Problem 1098 (B. H. Neumann 1976, `erdos_1098.variants.upper_bound`)
Clean-Room Research Verification Module (`ExactFlickerTheorem/research/PegBoardSprint29_Cross150_CleanRoom/`)

Formalizes B. H. Neumann's upper bound on the clique number of the non-commuting graph
of any group whose center has finite index:
  `(nonCommutingGraph G).CliqueFree ((Subgroup.center G).index + 1)`
and the immediate finite-clique corollary for groups of finite central index.

Pure discrete group theory & combinatorics (0 ℝ/ℂ imports, 0 forbidden tokens).
-/

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.GroupTheory.Index

namespace PegBoard149

open SimpleGraph

/-- The non-commuting graph of a group `G`: two elements are adjacent iff `g * h ≠ h * g`. -/
def nonCommutingGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj g h := g * h ≠ h * g
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

@[simp]
theorem nonCommutingGraph_adj {G : Type*} [Group G] (g h : G) :
    (nonCommutingGraph G).Adj g h ↔ g * h ≠ h * g := Iff.rfl

/-- Two elements of `G` in the same left coset of `Subgroup.center G` commute. -/
theorem commute_of_quotient_center_eq {G : Type*} [Group G] {a b : G}
    (h : (a : G ⧸ Subgroup.center G) = (b : G ⧸ Subgroup.center G)) :
    a * b = b * a := by
  have hmem : a⁻¹ * b ∈ Subgroup.center G :=
    (QuotientGroup.eq).mp h
  have hcomm : (a⁻¹ * b) * a = a * (a⁻¹ * b) :=
    (Subgroup.mem_center_iff.mp hmem a).symm
  have hcancel : a * (a⁻¹ * b) = b := by
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hleft : a * ((a⁻¹ * b) * a) = b * a := by
    rw [← mul_assoc, hcancel]
  rw [← hleft, hcomm, hcancel]

/-- Any clique in `nonCommutingGraph G` maps injectively into the quotient `G ⧸ Subgroup.center G`. -/
theorem injOn_quotient_center_of_isClique {G : Type*} [Group G] {s : Set G}
    (hs : (nonCommutingGraph G).IsClique s) :
    Set.InjOn (fun x : G => (x : G ⧸ Subgroup.center G)) s := by
  intro a ha b hb hq
  by_contra hne
  exact hs ha hb hne (commute_of_quotient_center_eq hq)

/--
**Peg Board #149 — Erdős Problem 1098 (`erdos_1098.variants.upper_bound`, B. H. Neumann 1976).**

If the center of a group `G` has finite index `n = (Subgroup.center G).index`, then the
non-commuting graph of `G` has no clique of size `n + 1`.
-/
theorem erdos_1098_variants_upper_bound (G : Type*) [Group G]
    [(Subgroup.center G).FiniteIndex] :
    (nonCommutingGraph G).CliqueFree ((Subgroup.center G).index + 1) := by
  classical
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite (G ⧸ Subgroup.center G)
  intro s hs
  have hinj : Set.InjOn (fun x : G => (x : G ⧸ Subgroup.center G)) (s : Set G) :=
    injOn_quotient_center_of_isClique hs.1
  have hcard_le : s.card ≤ Fintype.card (G ⧸ Subgroup.center G) := by
    calc s.card
        = (s.image (fun x : G => (x : G ⧸ Subgroup.center G))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (G ⧸ Subgroup.center G)).card :=
          Finset.card_le_univ _
      _ = Fintype.card (G ⧸ Subgroup.center G) := Finset.card_univ
  have hidx : Fintype.card (G ⧸ Subgroup.center G) = (Subgroup.center G).index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hs.2, hidx] at hcard_le
  exact Nat.not_succ_le_self _ hcard_le

/-- Immediate corollary: if `Subgroup.center G` has finite index, every clique of
`nonCommutingGraph G` is finite (and bounded in size by `(Subgroup.center G).index`). -/
theorem clique_finite_of_center_finiteIndex (G : Type*) [Group G]
    [(Subgroup.center G).FiniteIndex] (s : Set G)
    (hs : (nonCommutingGraph G).IsClique s) :
    s.Finite := by
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  exact Set.Finite.of_finite_image (Set.toFinite _) (injOn_quotient_center_of_isClique hs)

end PegBoard149
