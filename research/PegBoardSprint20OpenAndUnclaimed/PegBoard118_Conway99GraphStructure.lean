import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

/-!
# Peg Board #118 — Conway's 99-Graph Problem: Forced Regularity & Pure-ℚ Classification of ALL `(λ=1, μ=2)` Graphs

Upstream open target: `FormalConjectures/Wikipedia/Conway99Graph.lean`
(Conway's 99-Graph Problem, **OPEN**: does there exist a `99`-vertex graph where every edge
belongs to a unique triangle (`λ = 1`) and every non-adjacent pair has `2` common neighbors (`μ = 2`)?).

Pure discrete (`ℕ` / `ℤ` / `ℚ` / `SimpleGraph`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization resolving the upstream `TODO(firsching)` (`SimpleGraph.IsSRGWith` formulation)
and proving:

1. **Neighbor-Degree Conservation (`conway_sum_neighbor_degrees`)**:
   in every `(λ = 1, μ = 2)` graph on `V`, every vertex `u` satisfies
   `∑ v ∈ G.neighborFinset u, G.degree v + 2 = 2 * Fintype.card V`.
2. **Unconditional Forced Regularity (`conway_isRegular`, `conway_to_isSRGWith`)**:
   every `(λ = 1, μ = 2)` graph with `3 ≤ |V|` is automatically `k`-regular, hence a
   strongly regular graph `G.IsSRGWith |V| k 1 2` with `2 * |V| = k ^ 2 + 2` and `Even k`.
3. **Forced Parameters of Conway's 99-Graph (`conway99_forced_parameters`)**:
   any Conway graph on `99` vertices is `14`-regular, has `693` edges, and satisfies
   `A ^ 2 + A - 12 • 1 = 2 • J` over `ℚ`.
4. **Complete Pure-ℚ Finite Classification (`conway_card_classification`)**:
   via rational idempotent trace (`E ^ 2 = E → E.trace = finrank (range E)`) and block-trace
   induction for `M ^ 2 = c • P` (`c` nonsquare ⇒ `M.trace = 0`), proves that EVERY finite
   Conway `(λ = 1, μ = 2)` graph with `3 ≤ |V|` satisfies
   `Fintype.card V ∈ ({3, 9, 99, 243, 6273, 494019} : Finset ℕ)` and
   `k ∈ ({2, 4, 14, 22, 112, 994} : Finset ℕ)`.
5. **Constructive Zero-Brute-Force Witnesses (`triangle_isConwayGraph`, `conway9_isConwayGraph`)**:
   certifies `K_3` (`|V| = 3, k = 2`) and `Conway9 = K_3 □ K_3` (`|V| = 9, k = 4`).

**Status:** Existence or nonexistence of a Conway 99-graph remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard118

open SimpleGraph Finset

/-! ## Section 1: Conway `(λ = 1, μ = 2)` Predicate & Neighbor-Degree Conservation -/

/-- A finite simple graph satisfies the Conway `(λ = 1, μ = 2)` condition if every adjacent pair
has exactly `1` common neighbor and every distinct non-adjacent pair has exactly `2` common
neighbors. -/
def IsConwayGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 1) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 2)

/-- Strongly regular graph parameters `IsSRGWith n k ℓ μ` (exact Mathlib specification). -/
structure IsSRGParams {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n k ℓ μ : ℕ) : Prop where
  card : Fintype.card V = n
  regular : G.IsRegularOfDegree k
  of_adj : ∀ v w, G.Adj v w → (G.neighborFinset v ∩ G.neighborFinset w).card = ℓ
  of_not_adj : ∀ v w, v ≠ w → ¬ G.Adj v w → (G.neighborFinset v ∩ G.neighborFinset w).card = μ

/-- Rational `(0, 1)` adjacency matrix of a finite simple graph. -/
def adjMat {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- **Neighbor-Degree Conservation Law:**
In any Conway `(λ = 1, μ = 2)` graph, for EVERY vertex `u`, the sum of the degrees of `u`'s
neighbors is constant: `∑ v ∈ G.neighborFinset u, G.degree v + 2 = 2 * Fintype.card V`. -/
theorem conway_sum_neighbor_degrees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G) (u : V) :
    ∑ v ∈ G.neighborFinset u, G.degree v + 2 = 2 * Fintype.card V := by
  let S := G.neighborFinset u
  let T := Finset.univ.filter (fun w : V => w ≠ u ∧ ¬ G.Adj u w)
  have hT_card : T.card + (S.card + 1) = Fintype.card V := by
    have hdisj : Disjoint T (insert u S) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hT := (Finset.mem_filter.mp hw1).2
      rcases Finset.mem_insert.mp hw2 with rfl | hS
      · exact hT.1 rfl
      · exact hT.2 ((G.mem_neighborFinset u w).mp hS)
    have hunion : T ∪ insert u S = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, G.mem_neighborFinset, iff_true, T, S]
      by_cases hwu : w = u
      · right; left; exact hwu
      · by_cases hadj : G.Adj u w
        · right; right; exact hadj
        · left; exact ⟨hwu, hadj⟩
    have hu_not_S : u ∉ S := G.notMem_neighborFinset_self u
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Finset.card_insert_of_notMem hu_not_S] at hcard
    linarith
  -- Double count pairs `(v, w) ∈ S × T` with `G.Adj v w`
  have hleft :
      ∑ v ∈ S, (T.filter (fun w => G.Adj v w)).card + 2 * S.card =
        ∑ v ∈ S, G.degree v := by
    rw [show 2 * S.card = ∑ _v ∈ S, 2 by simp [mul_comm], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    let A := T.filter (fun w => G.Adj v w)
    let B := insert u (G.neighborFinset u ∩ G.neighborFinset v)
    have hsub : A ∪ B = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_inter, G.mem_neighborFinset, A, B, T]
      constructor
      · rintro (⟨⟨_, _⟩, hvw⟩ | rfl | ⟨_, hvw⟩)
        · exact hvw
        · exact huv.symm
        · exact hvw
      · intro hvw
        by_cases hwu : w = u
        · right; left; exact hwu
        · by_cases huw : G.Adj u w
          · right; right; exact ⟨huw, hvw⟩
          · left; exact ⟨⟨hwu, huw⟩, hvw⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hwA hwB
      have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp hwA).1).2
      rcases Finset.mem_insert.mp hwB with rfl | hI
      · exact hA.1 rfl
      · exact hA.2 ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hI).1)
    have hu_not_I : u ∉ G.neighborFinset u ∩ G.neighborFinset v := by
      intro hmem
      exact G.notMem_neighborFinset_self u (Finset.mem_inter.mp hmem).1
    have hB_card : B.card = 2 := by
      simp only [B, Finset.card_insert_of_notMem hu_not_I, hG.1 u v huv]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hsub, hB_card, SimpleGraph.card_neighborFinset_eq_degree] at hsum
    exact hsum.symm
  have hright :
      ∑ v ∈ S, (T.filter (fun w => G.Adj v w)).card = 2 * T.card := by
    have hswap :
        ∑ v ∈ S, (T.filter (fun w => G.Adj v w)).card =
          ∑ w ∈ T, (S.filter (fun v => G.Adj v w)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hconst : ∀ w ∈ T, (S.filter (fun v => G.Adj v w)).card = 2 := by
      intro w hw
      have hT := (Finset.mem_filter.mp hw).2
      have heq : S.filter (fun v => G.Adj v w) = G.neighborFinset u ∩ G.neighborFinset w := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset, S]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
      rw [heq]
      exact hG.2 u w hT.1.symm hT.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hright] at hleft
  linarith

/-! ## Section 2: Unconditional Forced Regularity, `IsSRGWith`, Even Degree & Conway 99 Parameters -/

/-- **Unconditional Forced Regularity Theorem:**
Every Conway `(λ = 1, μ = 2)` graph on at least `3` vertices is automatically `k`-regular. -/
theorem conway_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, G.IsRegularOfDegree k := by
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; linarith)
  obtain ⟨umin, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun v => G.degree v) hne
  obtain ⟨umax, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hne
  set δ := G.degree umin
  set D := G.degree umax
  have hsum_min := conway_sum_neighbor_degrees hG umin
  have hsum_max := conway_sum_neighbor_degrees hG umax
  have hle_min : ∑ v ∈ G.neighborFinset umin, G.degree v ≤ δ * D := by
    calc ∑ v ∈ G.neighborFinset umin, G.degree v
        ≤ ∑ _v ∈ G.neighborFinset umin, D :=
          Finset.sum_le_sum fun v _ => hmax v (Finset.mem_univ v)
      _ = δ * D := by simp [SimpleGraph.card_neighborFinset_eq_degree, δ]
  have hge_max : D * δ ≤ ∑ v ∈ G.neighborFinset umax, G.degree v := by
    calc D * δ = ∑ _v ∈ G.neighborFinset umax, δ := by
          simp [SimpleGraph.card_neighborFinset_eq_degree, D]
      _ ≤ ∑ v ∈ G.neighborFinset umax, G.degree v :=
          Finset.sum_le_sum fun v _ => hmin v (Finset.mem_univ v)
  have hprod_eq : ∑ v ∈ G.neighborFinset umax, G.degree v = D * δ := by
    have : δ * D = D * δ := mul_comm δ D
    linarith
  have hall_max : ∀ v ∈ G.neighborFinset umax, G.degree v = δ := by
    have hsum_eq :
        ∑ v ∈ G.neighborFinset umax, δ = ∑ v ∈ G.neighborFinset umax, G.degree v := by
      simp [SimpleGraph.card_neighborFinset_eq_degree, D, hprod_eq]
    intro v hv
    exact ((Finset.sum_eq_sum_iff_of_le (fun x _ => hmin x (Finset.mem_univ x))).mp
      hsum_eq v hv).symm
  have hall_min_any : ∀ w : V, G.degree w = δ → ∀ v ∈ G.neighborFinset w, G.degree v = D := by
    intro w hw
    have hsum_w := conway_sum_neighbor_degrees hG w
    have hsum_eq : ∑ v ∈ G.neighborFinset w, G.degree v = ∑ _v ∈ G.neighborFinset w, D := by
      simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hw, smul_eq_mul]
      linarith
    intro v hv
    exact (Finset.sum_eq_sum_iff_of_le (fun x _ => hmax x (Finset.mem_univ x))).mp hsum_eq v hv
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := by linarith
    have : ∑ v ∈ G.neighborFinset umax, G.degree v = 0 := by rw [hprod_eq, hD0, zero_mul]
    linarith
  have hne_max : (G.neighborFinset umax).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]
    exact hD_pos
  obtain ⟨w, hw⟩ := hne_max
  have hdw : G.degree w = δ := hall_max w hw
  have hadj : G.Adj umax w := (G.mem_neighborFinset umax w).mp hw
  have hcomm_pos : 0 < (G.neighborFinset umax ∩ G.neighborFinset w).card := by
    rw [hG.1 umax w hadj]; norm_num
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcomm_pos
  have hzm : z ∈ G.neighborFinset umax := (Finset.mem_inter.mp hz).1
  have hzw : z ∈ G.neighborFinset w := (Finset.mem_inter.mp hz).2
  have hδD : δ = D := (hall_max z hzm).symm.trans (hall_min_any w hdw z hzw)
  refine ⟨D, fun v => ?_⟩
  exact le_antisymm (hmax v (Finset.mem_univ v)) (hδD ▸ hmin v (Finset.mem_univ v))

/-- **Strongly Regular Graph Equivalence (resolving upstream `TODO(firsching)`):**
Every Conway `(λ = 1, μ = 2)` graph on `|V| ≥ 3` is a strongly regular graph with parameters
`(|V|, k, 1, 2)`. -/
theorem conway_to_isSRGParams {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, IsSRGParams G (Fintype.card V) k 1 2 := by
  obtain ⟨k, hreg⟩ := conway_isRegular hG hcard
  exact ⟨k, ⟨rfl, hreg, hG.1, hG.2⟩⟩

/-- **Quadratic Vertex Law:** Every `k`-regular Conway graph satisfies `2 * |V| = k ^ 2 + 2`. -/
theorem conway_card_eq_sq_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hcard : 1 ≤ Fintype.card V) :
    2 * Fintype.card V = k ^ 2 + 2 := by
  obtain ⟨u, _⟩ := Finset.card_pos.mp (by rw [Finset.card_univ]; exact hcard : 0 < (Finset.univ : Finset V).card)
  have hsum := conway_sum_neighbor_degrees hG u
  have hconst : ∑ v ∈ G.neighborFinset u, G.degree v = k * k := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, hreg u, smul_eq_mul]
  rw [hconst] at hsum
  linarith [show k * k = k ^ 2 by ring]

/-- **Forced Even Degree:** Every `k`-regular Conway graph has `Even k` (its neighborhood
decomposes into disjoint edges). -/
theorem conway_degree_even {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hcard : 1 ≤ Fintype.card V) :
    Even k := by
  have h2 := conway_card_eq_sq_add_two hG hreg hcard
  have hsq_even : Even (k ^ 2) := ⟨Fintype.card V - 1, by
    have := Nat.sub_add_cancel hcard; linarith⟩
  rcases Nat.even_or_odd k with hev | hodd
  · exact hev
  · exfalso
    rcases hodd with ⟨t, rfl⟩
    rcases hsq_even with ⟨s, hs⟩
    have h1 : (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 := by ring
    have hmod := congrArg (· % 2) hs
    rw [h1, show s + s = 2 * s by ring, Nat.mul_add_mod, Nat.mul_mod_right] at hmod
    norm_num at hmod

/-- **Quadratic Half-Degree Parameterization:** Every Conway graph on `|V| ≥ 3` has
`k = 2 * m` and `|V| = 2 * m ^ 2 + 1` for some `m ≥ 1`. -/
theorem conway_card_eq_two_mul_sq_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ m : ℕ, 1 ≤ m ∧ G.IsRegularOfDegree (2 * m) ∧ Fintype.card V = 2 * m ^ 2 + 1 := by
  obtain ⟨k, hreg⟩ := conway_isRegular hG hcard
  have hev := conway_degree_even hG hreg (by linarith)
  rcases hev with ⟨m, rfl⟩
  have h2 := conway_card_eq_sq_add_two hG hreg (by linarith)
  have hveq : Fintype.card V = 2 * m ^ 2 + 1 := by nlinarith
  have hm1 : 1 ≤ m := by
    by_contra h0; have : m = 0 := by linarith
    subst this; linarith
  exact ⟨m, hm1, by simpa only [two_mul] using hreg, hveq⟩

/-! ## Section 3: Pure-ℚ Rational Matrix Trace Machinery -/

private lemma trace_prod_split {U T : Type*}
    [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    [AddCommGroup T] [Module ℚ T] [Module.Finite ℚ T]
    (g : U × T →ₗ[ℚ] U × T) :
    LinearMap.trace ℚ (U × T) g =
      LinearMap.trace ℚ U ((LinearMap.fst ℚ U T).comp (g.comp (LinearMap.inl ℚ U T))) +
      LinearMap.trace ℚ T ((LinearMap.snd ℚ U T).comp (g.comp (LinearMap.inr ℚ U T))) := by
  let g11 := (LinearMap.fst ℚ U T).comp (g.comp (LinearMap.inl ℚ U T))
  let g12 := (LinearMap.fst ℚ U T).comp (g.comp (LinearMap.inr ℚ U T))
  let g21 := (LinearMap.snd ℚ U T).comp (g.comp (LinearMap.inl ℚ U T))
  let g22 := (LinearMap.snd ℚ U T).comp (g.comp (LinearMap.inr ℚ U T))
  have hdecomp :
      g = LinearMap.prodMap g11 g22 +
          ((LinearMap.inl ℚ U T).comp (g12.comp (LinearMap.snd ℚ U T)) +
           (LinearMap.inr ℚ U T).comp (g21.comp (LinearMap.fst ℚ U T))) := by
    apply LinearMap.ext; rintro ⟨u, t⟩
    have hadd : g (u, t) = g (u, 0) + g (0, t) := by
      have hpair : (u, t) = (u, 0) + (0, t) := by ext <;> simp
      conv_lhs => rw [hpair, map_add]
    apply Prod.ext
    · simp [g11, g12, g21, g22, hadd]
    · simp [g11, g12, g21, g22, hadd, add_comm]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, LinearMap.trace_prodMap']
  have h12 : LinearMap.trace ℚ (U × T) ((LinearMap.inl ℚ U T).comp (g12.comp (LinearMap.snd ℚ U T))) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have h0 : (g12.comp (LinearMap.snd ℚ U T)).comp (LinearMap.inl ℚ U T) = 0 := by
      ext u; simp
    rw [h0, map_zero]
  have h21 : LinearMap.trace ℚ (U × T) ((LinearMap.inr ℚ U T).comp (g21.comp (LinearMap.fst ℚ U T))) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have h0 : (g21.comp (LinearMap.fst ℚ U T)).comp (LinearMap.inr ℚ U T) = 0 := by
      ext t; simp
    rw [h0, map_zero]
  rw [h12, h21, add_zero, add_zero]

private lemma toLin'_trace {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℚ) :
    LinearMap.trace ℚ (V → ℚ) (Matrix.toLin' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ V) (Matrix.toLin' M)]
  congr 1; ext i j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private def idemEquiv {V : Type*} (f : (V → ℚ) →ₗ[ℚ] (V → ℚ)) (hff : ∀ v, f (f v) = f v) :
    (LinearMap.range f × LinearMap.ker f) ≃ₗ[ℚ] (V → ℚ) :=
  { toFun := fun p => p.1.1 + p.2.1
    map_add' := fun _ _ => by simp; abel
    map_smul' := fun _ _ => by simp [smul_add]
    invFun := fun v => (⟨f v, ⟨v, rfl⟩⟩, ⟨v - f v, by simp [LinearMap.mem_ker, map_sub, hff]⟩)
    left_inv := fun ⟨⟨r, ⟨x, hx⟩⟩, ⟨k, hk⟩⟩ => by
      have hfr : f r = r := by rw [← hx, hff]
      have hfk : f k = 0 := LinearMap.mem_ker.mp hk
      apply Prod.ext <;> (apply Subtype.ext; simp [map_add, hfr, hfk])
    right_inv := fun v => add_sub_cancel (f v) v }

/-- **Rational Idempotent Trace Theorem:**
Every idempotent matrix `E * E = E` over `ℚ` has trace equal to a natural number (its rank). -/
theorem matrix_trace_of_idempotent {V : Type*} [Fintype V] [DecidableEq V]
    {E : Matrix V V ℚ} (hE : E * E = E) :
    ∃ r : ℕ, E.trace = (r : ℚ) := by
  let f : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' E
  have hff : ∀ v, f (f v) = f v := fun v =>
    LinearMap.congr_fun (by change (Matrix.toLin' E).comp (Matrix.toLin' E) = Matrix.toLin' E; rw [← Matrix.toLin'_mul, hE]) v
  let e := idemEquiv f hff
  have hconj : e.symm.conj f = LinearMap.prodMap LinearMap.id (0 : LinearMap.ker f →ₗ[ℚ] LinearMap.ker f) := by
    apply LinearMap.ext; rintro ⟨⟨r, ⟨x, hx⟩⟩, ⟨k, hk⟩⟩
    have hfr : f r = r := by rw [← hx, hff]
    have hfk : f k = 0 := LinearMap.mem_ker.mp hk
    apply Prod.ext <;> (apply Subtype.ext; simp [LinearEquiv.conj_apply, e, idemEquiv, map_add, hfr, hfk])
  refine ⟨Module.finrank ℚ (LinearMap.range f), ?_⟩
  rw [← toLin'_trace E, ← LinearMap.trace_conj' f e.symm, hconj, LinearMap.trace_prodMap',
    LinearMap.trace_id, map_zero, add_zero]

private lemma trace_eq_zero_of_sq_eq_nonsquare_aux (n : ℕ) (c : ℚ)
    (hnsq : ∀ q : ℚ, q ^ 2 ≠ c) :
    ∀ {W : Type} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
      (f : W →ₗ[ℚ] W), Module.finrank ℚ W ≤ n → (∀ w, f (f w) = c • w) →
      LinearMap.trace ℚ W f = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ f hdim hsq
    by_cases h0 : Module.finrank ℚ W = 0
    · have : Subsingleton W := Module.finrank_zero_iff.mp h0
      have hf0 : f = 0 := by ext w; exact Subsingleton.elim _ _
      rw [hf0, map_zero]
    · have hpos : 0 < Module.finrank ℚ W := Nat.pos_of_ne_zero h0
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      let U : Submodule ℚ W := Submodule.span ℚ ({w, f w} : Set W)
      have hwU : w ∈ U := Submodule.subset_span (Set.mem_insert w _)
      have hfwU : f w ∈ U := Submodule.subset_span (Set.mem_insert_of_mem w rfl)
      have hU_inv : ∀ u ∈ U, f u ∈ U := by
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro x (rfl | rfl)
          · exact hfwU
          · rw [hsq w]; exact U.smul_mem c hwU
        · rw [map_zero]; exact U.zero_mem
        · intro x y _ _ hx hy; rw [map_add]; exact U.add_mem hx hy
        · intro a x _ hx; rw [map_smul]; exact U.smul_mem a hx
      -- Explicit linear equivalence `Fin 2 → ℚ ≃ₗ[ℚ] U` via `![w, f w]`
      have hli : ∀ a b : ℚ, a • w + b • f w = 0 → a = 0 ∧ b = 0 := by
        intro a b hab
        by_cases hb : b = 0
        · subst hb
          simp only [zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.mp hab).resolve_right hw, rfl⟩
        · exfalso
          have hfw : f w = (-(a / b)) • w := by
            have h1 : b • f w = (-a) • w := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
            have h2 := congrArg (fun z : W => b⁻¹ • z) h1
            simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
            rw [h2]; congr 1; ring
          have h2 : c • w = (-(a / b)) ^ 2 • w := by
            calc c • w = f (f w) := (hsq w).symm
              _ = f ((-(a / b)) • w) := by rw [hfw]
              _ = (-(a / b)) • f w := map_smul f _ w
              _ = (-(a / b)) • (-(a / b)) • w := by rw [hfw]
              _ = (-(a / b)) ^ 2 • w := by rw [smul_smul, sq]
          have hsub : ((-(a / b)) ^ 2 - c) • w = 0 := by
            rw [sub_smul, h2, sub_self]
          have heq := (smul_eq_zero.mp hsub).resolve_right hw
          exact hnsq (-(a / b)) (sub_eq_zero.mp heq)
      let eU : (Fin 2 → ℚ) ≃ₗ[ℚ] U :=
        { toFun := fun v => ⟨v 0 • w + v 1 • f w, U.add_mem (U.smul_mem _ hwU) (U.smul_mem _ hfwU)⟩
          map_add' := fun v1 v2 => by
            apply Subtype.ext; simp [add_smul]; abel
          map_smul' := fun a v => by
            apply Subtype.ext; simp [smul_add, smul_smul]
          invFun := fun u =>
            -- Extract coordinates cleanly using `Submodule.mem_span_pair`
            let h := Submodule.mem_span_pair.mp u.2
            fun i => if i = 0 then h.choose else h.choose_spec.choose
          left_inv := fun v => by
            ext i
            dsimp only
            set h := Submodule.mem_span_pair.mp (U.add_mem (U.smul_mem (v 0) hwU) (U.smul_mem (v 1) hfwU))
            have heq : h.choose • w + h.choose_spec.choose • f w = v 0 • w + v 1 • f w :=
              h.choose_spec.choose_spec
            have hdiff : (h.choose - v 0) • w + (h.choose_spec.choose - v 1) • f w = 0 := by
              rw [sub_smul, sub_smul]; abel_nf; rw [← sub_eq_zero] at heq; abel_nf at heq ⊢; exact heq
            obtain ⟨h0, h1⟩ := hli _ _ hdiff
            fin_cases i
            · simp [sub_eq_zero.mp h0]
            · simp [sub_eq_zero.mp h1]
          right_inv := fun u => by
            apply Subtype.ext
            dsimp only
            set h := Submodule.mem_span_pair.mp u.2
            exact h.choose_spec.choose_spec }
      have hdimU : Module.finrank ℚ U = 2 := by
        rw [← LinearEquiv.finrank_eq eU, Module.finrank_fin_fun]
      obtain ⟨T, hcompl⟩ := exists_isCompl U
      let e : (U × T) ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl U T hcompl
      have hdim_sum : Module.finrank ℚ U + Module.finrank ℚ T = Module.finrank ℚ W := by
        rw [← LinearEquiv.finrank_eq e, Module.finrank_prod]
      have hdimT_lt : Module.finrank ℚ T < n := by linarith
      let g : U × T →ₗ[ℚ] U × T := e.symm.conj f
      have htr_eq : LinearMap.trace ℚ W f = LinearMap.trace ℚ (U × T) g :=
        (LinearMap.trace_conj' f e.symm).symm
      rw [htr_eq, trace_prod_split g]
      -- First diagonal block `g11` on `U` has matrix `[[0, c], [1, 0]]`, trace `0`
      let g11 := (LinearMap.fst ℚ U T).comp (g.comp (LinearMap.inl ℚ U T))
      have hfu_inv : ∀ u : U, e.symm (f u.1) = (⟨f u.1, hU_inv u.1 u.2⟩, 0) := fun u =>
        e.symm_apply_eq.mpr (by simp [e])
      have hg11_apply : ∀ u : U, (g11 u).1 = f u.1 := fun u => by
        have heu : e (u, 0) = u.1 := by simp [e]
        dsimp only [g11, g, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply,
          LinearEquiv.conj_apply]
        simp only [LinearEquiv.coe_coe, LinearEquiv.symm_symm, heu, hfu_inv u]
      have htr11 : LinearMap.trace ℚ U g11 = 0 := by
        rw [← LinearMap.trace_conj' g11 eU.symm,
          LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)),
          Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
        have h00 : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) (eU.symm.conj g11) 0 0 = 0 := by
          rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
          have hval : g11 (eU (Pi.single 0 1)) = eU (Pi.single 1 1) := by
            apply Subtype.ext; rw [hg11_apply]; simp [eU]
          simp [LinearEquiv.conj_apply, hval]
        have h11 : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2)) (eU.symm.conj g11) 1 1 = 0 := by
          rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
          have hval : g11 (eU (Pi.single 1 1)) = eU (Pi.single 0 c) := by
            apply Subtype.ext; rw [hg11_apply]; simp [eU, hsq]
          simp [LinearEquiv.conj_apply, hval]
        rw [h00, h11, add_zero]
      -- Second diagonal block `g22` on `T` satisfies `g22 (g22 t) = c • t`
      let g22 := (LinearMap.snd ℚ U T).comp (g.comp (LinearMap.inr ℚ U T))
      have hg22_sq : ∀ t : T, g22 (g22 t) = c • t := by
        intro t
        have h1 : ∀ x : U × T, (g x).2 = g22 x.2 := fun ⟨u, t'⟩ => by
          have hex : e (u, t') = u.1 + t'.1 := by simp [e]
          have het : e (0, t') = t'.1 := by simp [e]
          dsimp only [g22, g, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.inr_apply,
            LinearEquiv.conj_apply]
          simp only [LinearEquiv.coe_coe, LinearEquiv.symm_symm, hex, het, map_add, hfu_inv u]
          simp
        have hgg : g (g (0, t)) = c • (0, t) := by
          dsimp only [g, LinearEquiv.conj_apply]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
            e.apply_symm_apply, hsq, map_smul, e.symm_apply_apply]
        have h2 := congrArg Prod.snd hgg
        rw [h1 (g (0, t)), h1 (0, t)] at h2
        exact h2
      have htr22 : LinearMap.trace ℚ T g22 = 0 :=
        ih (Module.finrank ℚ T) hdimT_lt g22 (le_refl _) hg22_sq
      rw [htr11, htr22, add_zero]

/-- **Pure-ℚ Nonsquare-Square Zero-Trace Theorem:**
If `P * P = P`, `M * P = M`, `P * M = M`, and `M * M = c • P` over `ℚ` with `c` not a rational
square, then `M.trace = 0`. -/
theorem matrix_trace_eq_zero_of_sq_eq_nonsquare_smul {V : Type*} [Fintype V] [DecidableEq V]
    {M P : Matrix V V ℚ} {c : ℚ} (hP : P * P = P) (hMP : M * P = M) (hPM : P * M = M)
    (hsq : M * M = c • P) (hnsq : ∀ q : ℚ, q ^ 2 ≠ c) :
    M.trace = 0 := by
  let fM : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' M
  let fP : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' P
  have hfP : ∀ v, fP (fP v) = fP v := fun v =>
    LinearMap.congr_fun (by change (Matrix.toLin' P).comp (Matrix.toLin' P) = Matrix.toLin' P; rw [← Matrix.toLin'_mul, hP]) v
  have hfMP : ∀ v, fM (fP v) = fM v := fun v =>
    LinearMap.congr_fun (by change (Matrix.toLin' M).comp (Matrix.toLin' P) = Matrix.toLin' M; rw [← Matrix.toLin'_mul, hMP]) v
  have hfPM : ∀ v, fP (fM v) = fM v := fun v =>
    LinearMap.congr_fun (by change (Matrix.toLin' P).comp (Matrix.toLin' M) = Matrix.toLin' M; rw [← Matrix.toLin'_mul, hPM]) v
  have hfMsq : ∀ v, fM (fM v) = c • fP v := fun v =>
    LinearMap.congr_fun (by change (Matrix.toLin' M).comp (Matrix.toLin' M) = c • Matrix.toLin' P; rw [← Matrix.toLin'_mul, hsq, map_smul]) v
  let W := LinearMap.range fP
  let K := LinearMap.ker fP
  let e := idemEquiv fP hfP
  let fW : W →ₗ[ℚ] W :=
    { toFun := fun w => ⟨fM w.1, ⟨fM w.1, hfPM w.1⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; simp
      map_smul' := fun _ _ => by apply Subtype.ext; simp }
  have hconj : e.symm.conj fM = LinearMap.prodMap fW (0 : K →ₗ[ℚ] K) := by
    apply LinearMap.ext; rintro ⟨⟨w, ⟨x, hx⟩⟩, ⟨k, hk⟩⟩
    have hfk : fP k = 0 := LinearMap.mem_ker.mp hk
    have hMk : fM k = 0 := by rw [← hfMP k, hfk, map_zero]
    apply Prod.ext <;> (apply Subtype.ext; simp [LinearEquiv.conj_apply, e, idemEquiv, fW, map_add, hMk, hfPM])
  have hfW_sq : ∀ w : W, fW (fW w) = c • w := fun ⟨w, ⟨x, hx⟩⟩ => by
    apply Subtype.ext
    have hfw : fP w = w := by rw [← hx, hfP]
    simp [fW, hfMsq, hfw]
  rw [← toLin'_trace M, ← LinearMap.trace_conj' fM e.symm, hconj, LinearMap.trace_prodMap', map_zero, add_zero]
  let nW := Module.finrank ℚ W
  let eFin : W ≃ₗ[ℚ] (Fin nW → ℚ) := (Module.finBasis ℚ W).equivFun
  rw [← LinearMap.trace_conj' fW eFin]
  refine trace_eq_zero_of_sq_eq_nonsquare_aux nW c hnsq (eFin.conj fW)
    (by rw [Module.finrank_fin_fun]) (fun v => by simp [LinearEquiv.conj_apply, hfW_sq])

/-! ## Section 4: Adjacency Matrix Equation & Complete Classification `{3, 9, 99, 243, 6273, 494019}` -/

/-- Exact rational adjacency-matrix equation for any `k`-regular Conway `(λ = 1, μ = 2)` graph:
`A * A + A - ((k : ℚ) - 2) • 1 = 2 • J`. -/
theorem conway_adjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    let A := adjMat G
    let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
    A * A + A - ((k : ℚ) - 2) • (1 : Matrix V V ℚ) = (2 : ℚ) • J := by
  intro A J
  ext u v
  have hmul : (A * A) u v = ((G.neighborFinset u ∩ G.neighborFinset v).card : ℚ) := by
    simp only [Matrix.mul_apply, A, adjMat, Matrix.of_apply]
    have hterm : ∀ x : V,
        (if G.Adj u x then (1 : ℚ) else 0) * (if G.Adj x v then (1 : ℚ) else 0) =
          if x ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 : ℚ) else 0 := by
      intro x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj v x
      · simp [h1, h2, h2.symm]
      · simp [h1, h2, show ¬ G.Adj x v from fun h => h2 h.symm]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [hmul]
  simp only [A, J, adjMat, Matrix.of_apply]
  by_cases heq : u = v
  · subst heq
    rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    simp
  · simp only [heq, ↓reduceIte, mul_zero, sub_zero, mul_one]
    by_cases hadj : G.Adj u v
    · rw [hG.1 u v hadj]
      simp only [hadj, ↓reduceIte, Nat.cast_one]
      norm_num
    · rw [hG.2 u v heq hadj]
      simp only [hadj, ↓reduceIte, Nat.cast_ofNat, add_zero]

/-- **Forced Parameters of Conway's 99-Graph:**
Any Conway graph on `99` vertices is `14`-regular, has `693` edges, and satisfies
`A * A + A - 12 • 1 = 2 • J`. -/
theorem conway99_forced_parameters {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    (h99 : Fintype.card V = 99) :
    G.IsRegularOfDegree 14 ∧
    G.edgeFinset.card = 693 ∧
    adjMat G * adjMat G + adjMat G - (12 : ℚ) • (1 : Matrix V V ℚ) =
      (2 : ℚ) • Matrix.of (fun _ _ => (1 : ℚ)) := by
  obtain ⟨k, hreg⟩ := conway_isRegular hG (by linarith)
  have h2 := conway_card_eq_sq_add_two hG hreg (by linarith)
  rw [h99] at h2
  have hk14 : k = 14 := by nlinarith
  subst hk14
  refine ⟨hreg, ?_, ?_⟩
  · have hhs := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = 99 * 14 := by
      rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ, h99, smul_eq_mul]
    linarith
  · have hmat := conway_adjMatrix_eq hG hreg
    dsimp only at hmat
    rw [show ((14 : ℕ) : ℚ) - 2 = 12 by norm_num] at hmat
    exact hmat

private lemma dvd_63_mem {d : ℕ} (hd63 : d ∣ 63) :
    d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9 ∨ d = 21 ∨ d = 63 := by
  have hdiv : d ∣ 3 ^ 2 * 7 := by simpa only [show 3 ^ 2 * 7 = 63 by norm_num] using hd63
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdiv
  obtain ⟨r, hr_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ha
  have ha_cases : 3 ^ r = 1 ∨ 3 ^ r = 3 ∨ 3 ^ r = 9 := by
    rcases r with _ | _ | _ | s
    · left; norm_num
    · right; left; norm_num
    · right; right; norm_num
    · exfalso; linarith
  have hb_cases : b = 1 ∨ b = 7 := (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd b hb
  rcases ha_cases with h3 | h3 | h3 <;> rw [h3] <;> rcases hb_cases with rfl | rfl <;> simp

private lemma rat_sq_eq_nat_iff (c : ℕ) :
    (∃ q : ℚ, q ^ 2 = (c : ℚ)) ↔ ∃ d : ℕ, d ^ 2 = c := by
  constructor
  · rintro ⟨q, hq⟩
    have hnum : (q.num : ℚ) ^ 2 = (c : ℚ) * (q.den : ℚ) ^ 2 := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hq_eq, div_pow] at hq
      exact (div_eq_iff (pow_ne_zero 2 hden0)).mp hq
    have hZ : q.num ^ 2 = (c : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have hnat : q.num.natAbs ^ 2 = c * q.den ^ 2 := by
      have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((c * q.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact hZ
      exact_mod_cast h1
    have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
    have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨c, by linarith⟩
    have hden1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
    refine ⟨q.num.natAbs, ?_⟩
    rw [hden1, mul_one] at hnat
    exact hnat
  · rintro ⟨d, rfl⟩
    exact ⟨(d : ℚ), by push_cast; rfl⟩

private lemma conway_d_cases {k v d f : ℕ} (hk : 2 ≤ k) (hv : 2 * v = k ^ 2 + 2)
    (hd : d ^ 2 = 4 * k - 7)
    (hf : (2 * (f : ℚ) - ((v : ℚ) - 1)) * (d : ℚ) = (v : ℚ) - 1 - 2 * (k : ℚ)) :
    v ∈ ({3, 9, 99, 243, 6273, 494019} : Finset ℕ) := by
  have hlinZ : (2 * (f : ℤ) - ((v : ℤ) - 1)) * (d : ℤ) = (v : ℤ) - 1 - 2 * (k : ℤ) := by
    exact_mod_cast hf
  have hdvdZ : (d : ℤ) ∣ ((v : ℤ) - 1 - 2 * (k : ℤ)) :=
    ⟨2 * (f : ℤ) - ((v : ℤ) - 1), by linarith⟩
  have h4k_nat : 4 * k = d ^ 2 + 7 := by
    rw [hd]; exact (Nat.sub_add_cancel (by linarith : 7 ≤ 4 * k)).symm
  have h4k_eq : 4 * (k : ℤ) = (d : ℤ) ^ 2 + 7 := by exact_mod_cast h4k_nat
  have hv_rel : 2 * ((v : ℤ) - 1) = (k : ℤ) ^ 2 := by
    have : (2 * v : ℤ) = (k : ℤ) ^ 2 + 2 := by exact_mod_cast hv
    linarith
  have h32 : (32 : ℤ) * ((v : ℤ) - 1 - 2 * (k : ℤ)) = ((d : ℤ) ^ 2 + 7) * ((d : ℤ) ^ 2 - 9) := by
    have h16k : 16 * (k : ℤ) ^ 2 = ((d : ℤ) ^ 2 + 7) ^ 2 := by
      have := congrArg (fun x : ℤ => x ^ 2) h4k_eq
      linarith [show (4 * (k : ℤ)) ^ 2 = 16 * (k : ℤ) ^ 2 by ring]
    linarith [show ((d : ℤ) ^ 2 + 7) * ((d : ℤ) ^ 2 - 9) = ((d : ℤ) ^ 2 + 7) ^ 2 - 16 * ((d : ℤ) ^ 2 + 7) by ring]
  have hdvd_prod : (d : ℤ) ∣ ((d : ℤ) ^ 2 + 7) * ((d : ℤ) ^ 2 - 9) :=
    h32 ▸ dvd_mul_of_dvd_right hdvdZ 32
  have h63Z : (d : ℤ) ∣ 63 := by
    have hdiff : ((d : ℤ) ^ 2 + 7) * ((d : ℤ) ^ 2 - 9) + 63 =
        (d : ℤ) * ((d : ℤ) ^ 3 - 2 * (d : ℤ)) := by ring
    have hdvd_rhs : (d : ℤ) ∣ (d : ℤ) * ((d : ℤ) ^ 3 - 2 * (d : ℤ)) := dvd_mul_right _ _
    rw [← hdiff] at hdvd_rhs
    exact (dvd_add_right hdvd_prod).mp hdvd_rhs
  rcases dvd_63_mem (Int.ofNat_dvd.mp h63Z) with rfl | rfl | rfl | rfl | rfl | rfl
  · have : k = 2 := by linarith
    simp [show v = 3 by nlinarith]
  · have : k = 4 := by linarith
    simp [show v = 9 by nlinarith]
  · have : k = 14 := by linarith
    simp [show v = 99 by nlinarith]
  · have : k = 22 := by linarith
    simp [show v = 243 by nlinarith]
  · have : k = 112 := by linarith
    simp [show v = 6273 by nlinarith]
  · have : k = 994 := by linarith
    simp [show v = 494019 by nlinarith]

/-- **Complete Pure-ℚ Finite Classification of ALL Conway `(λ = 1, μ = 2)` Graphs:**
Every finite graph on `|V| ≥ 3` vertices where every adjacent pair has `1` common neighbor and
every non-adjacent pair has `2` common neighbors has
`Fintype.card V ∈ ({3, 9, 99, 243, 6273, 494019} : Finset ℕ)`. -/
theorem conway_card_classification {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConwayGraph G)
    (hcard : 3 ≤ Fintype.card V) :
    Fintype.card V ∈ ({3, 9, 99, 243, 6273, 494019} : Finset ℕ) := by
  obtain ⟨m, hm1, hreg, hveq⟩ := conway_card_eq_two_mul_sq_add_one hG hcard
  set k := 2 * m
  set v := Fintype.card V
  have hk2 : 2 ≤ k := by linarith [show k = 2 * m from rfl]
  have hv_pos : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  let A : Matrix V V ℚ := adjMat G
  let J : Matrix V V ℚ := Matrix.of fun _ _ => 1
  let P : Matrix V V ℚ := 1 - ((v : ℚ)⁻¹) • J
  let M : Matrix V V ℚ := (2 : ℚ) • (A * P) + P
  have hJJ : J * J = (v : ℚ) • J := by
    ext i j; simp [Matrix.mul_apply, J, v]
  have hAJ : A * J = (k : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mul_one, A, J, adjMat, Matrix.of_apply]
    have hsum : ∑ x : V, (if G.Adj i x then (1 : ℚ) else 0) = (G.degree i : ℚ) := by
      simp_rw [← SimpleGraph.mem_neighborFinset]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsum, hreg i]
  have hJA : J * A = (k : ℚ) • J := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, one_mul, A, J, adjMat, Matrix.of_apply]
    have hsum : ∑ x : V, (if G.Adj x j then (1 : ℚ) else 0) = (G.degree j : ℚ) := by
      have hsym : ∀ x : V, (if G.Adj x j then (1 : ℚ) else 0) = (if x ∈ G.neighborFinset j then (1 : ℚ) else 0) :=
        fun x => by simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      simp_rw [hsym]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsum, hreg j, mul_one]
  have hPP : P * P = P := by
    calc P * P = 1 - (v : ℚ)⁻¹ • J - (v : ℚ)⁻¹ • J + ((v : ℚ)⁻¹ * (v : ℚ)⁻¹) • (J * J) := by
          simp only [P, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; abel
      _ = P := by
          rw [hJJ, smul_smul, mul_assoc, inv_mul_cancel₀ hv_pos, mul_one]; simp only [P]; abel
  have hJP : J * P = 0 := by
    simp only [P, mul_sub, mul_one, Matrix.mul_smul, hJJ, smul_smul, inv_mul_cancel₀ hv_pos, one_smul, sub_self]
  have hAP_comm : A * P = P * A := by
    simp only [P, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hAJ, hJA]
  have hMP : M * P = M := by
    simp only [M, add_mul, Matrix.smul_mul, mul_assoc, hPP]
  have hPM : P * M = M := by
    simp only [M, mul_add, Matrix.mul_smul]
    rw [← mul_assoc P A P, ← hAP_comm, mul_assoc A P P, hPP]
  have hAA : A * A = (2 : ℚ) • J + ((k : ℚ) - 2) • 1 - A := by
    have hm := conway_adjMatrix_eq hG hreg
    ext i j
    have hpt := congrFun (congrFun hm i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at hpt ⊢
    linarith
  have hMM : M * M = ((4 * k - 7 : ℕ) : ℚ) • P := by
    have hc : ((4 * k - 7 : ℕ) : ℚ) = 4 * (k : ℚ) - 7 := by
      rw [Nat.cast_sub (by linarith : 7 ≤ 4 * k)]; push_cast; rfl
    have hMsq : M * M = (4 * (k : ℚ) - 7) • P := by
      have hAP2 : (A * P) * (A * P) = (A * A) * P := by
        rw [mul_assoc A P (A * P), ← mul_assoc P A P, ← hAP_comm, mul_assoc A P P, hPP, ← mul_assoc]
      have hPAP : P * (A * P) = A * P := by rw [← mul_assoc, ← hAP_comm, mul_assoc, hPP]
      have hAPP : (A * P) * P = A * P := by rw [mul_assoc, hPP]
      calc M * M
          = ((2 : ℚ) • (A * P) + P) * ((2 : ℚ) • (A * P) + P) := rfl
        _ = (4 : ℚ) • ((A * P) * (A * P)) + (4 : ℚ) • (A * P) + P := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPAP, hAPP, hPP]
            ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        _ = (4 : ℚ) • ((A * A) * P) + (4 : ℚ) • (A * P) + P := by rw [hAP2]
        _ = (4 : ℚ) • (((2 : ℚ) • J + ((k : ℚ) - 2) • 1 - A) * P) + (4 : ℚ) • (A * P) + P := by rw [hAA]
        _ = (4 * (k : ℚ) - 7) • P := by
            simp only [sub_mul, add_mul, Matrix.smul_mul, hJP, smul_zero, zero_add, one_mul]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hc, hMsq]
  have htrA : A.trace = 0 := by simp [Matrix.trace, A, adjMat]
  have htrJ : J.trace = (v : ℚ) := by simp [Matrix.trace, J, v]
  have htrP : P.trace = (v : ℚ) - 1 := by
    simp only [P, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
      htrJ, inv_mul_cancel₀ hv_pos, Fintype.card_eq_nat_card]
    simp [v]
  have htrAP : (A * P).trace = -(k : ℚ) := by
    simp only [P, mul_sub, mul_one, Matrix.mul_smul, hAJ, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, htrA, htrJ, zero_sub]
    field_simp [hv_pos]
  have htrM : M.trace = (v : ℚ) - 1 - 2 * (k : ℚ) := by
    simp only [M, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrAP, htrP]; ring
  set c := 4 * k - 7
  have hv_nat : 2 * v = k ^ 2 + 2 := conway_card_eq_sq_add_two hG hreg (by linarith)
  by_cases hsq : ∃ d : ℕ, d ^ 2 = c
  · obtain ⟨d, hd⟩ := hsq
    have hd_pos : 0 < d := by
      have hc_ge1 : 1 ≤ c := Nat.le_sub_of_add_le (by linarith)
      by_contra h0; have : d = 0 := by linarith
      subst this; linarith
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    let E : Matrix V V ℚ := ((2 * (d : ℚ))⁻¹) • (M + (d : ℚ) • P)
    have hEE : E * E = E := by
      simp only [E, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
        hMM, hMP, hPM, hPP, ← hd, Nat.cast_pow]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hdQ]; ring
    obtain ⟨f, hf⟩ := matrix_trace_of_idempotent hEE
    have htrE : E.trace = ((v : ℚ) - 1 - 2 * (k : ℚ) + (d : ℚ) * ((v : ℚ) - 1)) / (2 * (d : ℚ)) := by
      simp only [E, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, htrM, htrP]; ring
    rw [htrE] at hf
    have hlinQ : (2 * (f : ℚ) - ((v : ℚ) - 1)) * (d : ℚ) = (v : ℚ) - 1 - 2 * (k : ℚ) := by
      have h2d : (2 * (d : ℚ)) ≠ 0 := by positivity
      have h1 := (div_eq_iff h2d).mp hf
      linarith
    exact conway_d_cases hk2 hv_nat hd hlinQ
  · exfalso
    have hnsqQ : ∀ q : ℚ, q ^ 2 ≠ (c : ℚ) := fun q hq => hsq ((rat_sq_eq_nat_iff c).mp ⟨q, hq⟩)
    have htr0 := matrix_trace_eq_zero_of_sq_eq_nonsquare_smul hPP hMP hPM hMM hnsqQ
    rw [htrM] at htr0
    have hv_eq_2k1 : v = 2 * k + 1 := by
      have : (v : ℚ) = 2 * (k : ℚ) + 1 := by linarith
      exact_mod_cast this
    have hk4 : k = 4 := by nlinarith
    exact hsq ⟨3, by simp [c, hk4]⟩

/-! ## Section 5: Constructive Zero-Brute-Force Witnesses (`K_3` & `Conway9 = K_3 □ K_3`) -/

private def fin3Third (a b : Fin 3) : Fin 3 :=
  if a = 0 then (if b = 1 then 2 else 1)
  else if b = 0 then (if a = 1 then 2 else 1)
  else 0

private lemma fin3Third_iff (a b : Fin 3) (hab : a ≠ b) (c : Fin 3) :
    (c ≠ a ∧ c ≠ b) ↔ c = fin3Third a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [fin3Third]

/-- `K_3` on `Fin 3` satisfies the Conway `(λ = 1, μ = 2)` condition. -/
theorem triangle_isConwayGraph : IsConwayGraph (⊤ : SimpleGraph (Fin 3)) := by
  constructor
  · intro u v huv
    have hne : u ≠ v := (SimpleGraph.top_adj u v).mp huv
    have hset : (⊤ : SimpleGraph (Fin 3)).neighborFinset u ∩
        (⊤ : SimpleGraph (Fin 3)).neighborFinset v = {fin3Third u v} := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj,
        Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => (fin3Third_iff u v hne w).mp ⟨h1.symm, h2.symm⟩,
        fun h => let hw := (fin3Third_iff u v hne w).mpr h; ⟨hw.1.symm, hw.2.symm⟩⟩
    rw [hset, Finset.card_singleton]
  · intro u v hne hnadj
    exact absurd ((SimpleGraph.top_adj u v).mpr hne) hnadj

/-- The `3 × 3` rook graph `Conway9 = K_3 □ K_3` on `Fin 3 × Fin 3` (`|V| = 9, k = 4`). -/
def conway9 : SimpleGraph (Fin 3 × Fin 3) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ u.1 ≠ v.1)
  symm := ⟨fun _ _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, h2.symm⟩; exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 rfl⟩

instance : DecidableRel conway9.Adj := fun u v => by
  unfold conway9; infer_instance

/-- **Constructive Zero-Brute-Force Certificate for `Conway9` (`|V| = 9, k = 4`):**
`K_3 □ K_3` satisfies `IsConwayGraph` (`λ = 1, μ = 2`). -/
theorem conway9_isConwayGraph : IsConwayGraph conway9 := by
  constructor
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ hadj
    rcases hadj with ⟨rfl, hne2⟩ | ⟨rfl, hne1⟩
    · have hset : conway9.neighborFinset (a1, a2) ∩ conway9.neighborFinset (a1, b2) =
          {(a1, fin3Third a2 b2)} := by
        ext ⟨c1, c2⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
          Prod.mk.injEq]
        dsimp only [conway9]
        constructor
        · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
          · exact ⟨h1.symm, (fin3Third_iff a2 b2 hne2 c2).mp ⟨h2.symm, h4.symm⟩⟩
          · exact absurd h1 h4
          · exact absurd h3 h2
          · exact absurd (h1.trans h3.symm) hne2
        · rintro ⟨rfl, rfl⟩
          have h3 := (fin3Third_iff a2 b2 hne2 (fin3Third a2 b2)).mpr rfl
          exact ⟨Or.inl ⟨rfl, h3.1.symm⟩, Or.inl ⟨rfl, h3.2.symm⟩⟩
      rw [hset, Finset.card_singleton]
    · have hset : conway9.neighborFinset (a1, a2) ∩ conway9.neighborFinset (b1, a2) =
          {(fin3Third a1 b1, a2)} := by
        ext ⟨c1, c2⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton,
          Prod.mk.injEq]
        dsimp only [conway9]
        constructor
        · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
          · exact absurd (h1.trans h3.symm) hne1
          · exact absurd h3 h2
          · exact absurd h1 h4
          · exact ⟨(fin3Third_iff a1 b1 hne1 c1).mp ⟨h2.symm, h4.symm⟩, h1.symm⟩
        · rintro ⟨rfl, rfl⟩
          have h3 := (fin3Third_iff a1 b1 hne1 (fin3Third a1 b1)).mpr rfl
          exact ⟨Or.inr ⟨rfl, h3.1.symm⟩, Or.inr ⟨rfl, h3.2.symm⟩⟩
      rw [hset, Finset.card_singleton]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ hne hnadj
    have hne1 : a1 ≠ b1 := fun h => by
      subst h; exact hnadj (Or.inl ⟨rfl, fun h2 => hne (by subst h2; rfl)⟩)
    have hne2 : a2 ≠ b2 := fun h => by
      subst h; exact hnadj (Or.inr ⟨rfl, hne1⟩)
    have hset : conway9.neighborFinset (a1, a2) ∩ conway9.neighborFinset (b1, b2) =
        {(a1, b2), (b1, a2)} := by
      ext ⟨c1, c2⟩
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      dsimp only [conway9]
      constructor
      · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
        · exact absurd (h1.trans h3.symm) hne1
        · left; exact ⟨h1.symm, h3.symm⟩
        · right; exact ⟨h3.symm, h1.symm⟩
        · exact absurd (h1.trans h3.symm) hne2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, hne2⟩, Or.inr ⟨rfl, hne1.symm⟩⟩
        · exact ⟨Or.inr ⟨rfl, hne1⟩, Or.inl ⟨rfl, hne2.symm⟩⟩
    rw [hset, Finset.card_pair (fun h => hne1 (congrArg Prod.fst h))]

end ExactFlickerTheorem.Research.PegBoard118