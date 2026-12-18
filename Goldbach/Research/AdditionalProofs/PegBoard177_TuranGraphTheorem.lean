import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #177 — Turán's Graph Theorem (1941), Mantel's Theorem (1907) & Exact `T(n, r)` Sharpness

100% pure discrete (`ℕ` / `ℤ` / `Finset` / `SimpleGraph`, zero `ℝ` / `ℂ`, zero forbidden tokens)
formalization of **Turán's Extremal Graph Theorem (1941)**, **Mantel's Triangle-Free Theorem (1907)**,
and constructive sharpness of the balanced Turán graph `T(r * q, r)`:

1. **Clique-Free Predicate (`IsFinsetCliqueFree G k`):**
   A simple graph `G : SimpleGraph V` is `K_k`-free if no `S : Finset V` of cardinality `k` has
   every pair of distinct vertices adjacent in `G`.
2. **Maximum-Degree Neighborhood Reduction (`turan_degree_sum_bound`):**
   Proves by induction on `r ≥ 1` (Erdős–Zykov max-degree split + completion of the square
   `(r * n - (r + 1) * d)^2 ≥ 0`) that every `K_{r + 1}`-free simple graph on `n` vertices obeys:
     `r * (∑ v : V, G.degree v) ≤ (r - 1) * n ^ 2`.
3. **HEADLINE 1 — Turán's Graph Theorem (`turan_graph_theorem`):**
   Using the exact handshake identity `∑ v, G.degree v = 2 * G.edgeFinset.card`, proves for every
   `r ≥ 1` and every `K_{r + 1}`-free finite simple graph `G` on `n = Fintype.card V` vertices:
     `2 * r * G.edgeFinset.card ≤ (r - 1) * n ^ 2`!
4. **HEADLINE 2 — Mantel's Theorem (`mantel_triangle_free_theorem`):**
   Instant `r = 2` corollary: every triangle-free graph on `n` vertices satisfies
     `4 * G.edgeFinset.card ≤ n ^ 2`!
5. **HEADLINE 3 — Constructive Turán Graph `T(n, r)` & Exact Equality Sharpness (`turanGraph_sharp_mul`):**
   Defines `turanGraph n r` (`u.val % r ≠ v.val % r`), proves `IsFinsetCliqueFree (turanGraph n r) (r + 1)`
   by pigeonhole on `Fin (r + 1) → Fin r`, and proves EXACT EQUALITY
     `2 * r * (turanGraph (r * q) r).edgeFinset.card = (r - 1) * (r * q) ^ 2` for all `1 ≤ r` and `q`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint36

open scoped BigOperators

section

/-! ## Section 1: Pure-Discrete Clique-Free Predicate & Neighborhood Induction -/

/-- A simple graph `G` is `K_k`-free if no `k`-element subset of vertices is pairwise adjacent. -/
def IsFinsetCliqueFree {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card = k → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v

/-- Every `K_2`-free graph has zero edges (every vertex has degree `0`). -/
private theorem degree_eq_zero_of_k2_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : IsFinsetCliqueFree G 2) (v : V) : G.degree v = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
  have hne : v ≠ w := G.ne_of_adj hadj
  have hcard : ({v, w} : Finset V).card = 2 := Finset.card_pair hne
  obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hfree {v, w} hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hxy rfl
  · exact hnot hadj
  · exact hnot hadj.symm
  · exact hxy rfl

/-- If `G` is `K_{r + 2}`-free, then the induced subgraph on `G.neighborFinset v₀` is `K_{r + 1}`-free. -/
private theorem induce_neighbor_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hfree : IsFinsetCliqueFree G (r + 2)) (v₀ : V) :
    IsFinsetCliqueFree (G.induce (G.neighborFinset v₀ : Set V)) (r + 1) := by
  intro S hScard
  let T : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTcard : T.card = r + 1 := by rw [Finset.card_map, hScard]
  have hv0_notMem : v₀ ∉ T := by
    intro hmem
    obtain ⟨⟨x, hx⟩, _, hx_eq⟩ := Finset.mem_map.mp hmem
    change x = v₀ at hx_eq
    rw [hx_eq] at hx
    exact G.loopless.irrefl v₀ ((SimpleGraph.mem_neighborFinset G v₀ v₀).mp hx)
  have hcard_ins : (insert v₀ T).card = r + 2 := by
    rw [Finset.card_insert_of_notMem hv0_notMem, hTcard]
  obtain ⟨x, hx, y, hy, hxy, hnot⟩ := hfree (insert v₀ T) hcard_ins
  rcases Finset.mem_insert.mp hx with rfl | hxT <;> rcases Finset.mem_insert.mp hy with rfl | hyT
  · exact False.elim (hxy rfl)
  · obtain ⟨⟨y', hy'⟩, _, hy_eq⟩ := Finset.mem_map.mp hyT
    change y' = y at hy_eq
    subst hy_eq
    exact False.elim (hnot ((SimpleGraph.mem_neighborFinset G x y').mp hy'))
  · obtain ⟨⟨x', hx'⟩, _, hx_eq⟩ := Finset.mem_map.mp hxT
    change x' = x at hx_eq
    subst hx_eq
    exact False.elim (hnot ((SimpleGraph.mem_neighborFinset G y x').mp hx').symm)
  · obtain ⟨x', hx'S, rfl⟩ := Finset.mem_map.mp hxT
    obtain ⟨y', hy'S, rfl⟩ := Finset.mem_map.mp hyT
    refine ⟨x', hx'S, y', hy'S, fun h => hxy (congrArg Subtype.val h), ?_⟩
    exact hnot

/-- Exact bipartite cross-edge symmetry between `A` and `B` inside `G`. -/
private theorem sum_inter_neighbor_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hL : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext b
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
  have hR : ∑ b ∈ B, (G.neighborFinset b ∩ A).card =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj b a then 1 else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext a
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, and_comm]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : G.Adj a b
  · have h' : G.Adj b a := h.symm
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ G.Adj b a := fun hba => h hba.symm
    simp only [h, h', ↓reduceIte]

/-- Induced degree sum on `A` equals `∑ a ∈ A, (G.neighborFinset a ∩ A).card`. -/
private theorem induce_sum_degrees_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ x : {a // a ∈ (A : Set V)}, (G.induce (A : Set V)).degree x =
      ∑ a ∈ A, (G.neighborFinset a ∩ A).card := by
  let H := G.induce (A : Set V)
  have h1 : ∀ x : {a // a ∈ (A : Set V)},
      H.degree x = (G.neighborFinset x.val ∩ A).card := by
    intro x
    rw [SimpleGraph.degree]
    refine Finset.card_nbij Subtype.val ?_ ?_ ?_
    · intro y hy
      have hadj : G.Adj x.val y.val := (SimpleGraph.mem_neighborFinset H x y).mp hy
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G x.val y.val).mpr hadj, y.property⟩)
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro b hb
      obtain ⟨hnb, hbA⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
      refine ⟨⟨b, hbA⟩, ?_, rfl⟩
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset H x ⟨b, hbA⟩).mpr
        ((SimpleGraph.mem_neighborFinset G x.val b).mp hnb))
  calc ∑ x : {a // a ∈ (A : Set V)}, H.degree x
      = ∑ x : {a // a ∈ (A : Set V)}, (G.neighborFinset x.val ∩ A).card :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ a ∈ A, (G.neighborFinset a ∩ A).card := by
        simpa using (Finset.sum_coe_sort A (fun a => (G.neighborFinset a ∩ A).card))

/-- **Core Turán Degree-Sum Inequality (Induction on `r` via Max-Degree Split & Completion of the Square):**
    For EVERY `r ≥ 1` and EVERY `K_{r + 1}`-free simple graph `G` on `V`:
      `r * (∑ v : V, G.degree v) ≤ (r - 1) * (Fintype.card V) ^ 2`! -/
theorem turan_degree_sum_bound :
    ∀ (r : ℕ), 1 ≤ r →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFinsetCliqueFree G (r + 1) →
      r * (∑ v : V, G.degree v) ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  intro r hr
  induction r with
  | zero => linarith
  | succ k ih =>
    intro V _ _ G _ hfree
    by_cases hk0 : k = 0
    · subst hk0
      have hsum0 : ∑ v : V, G.degree v = 0 :=
        Finset.sum_eq_zero fun v _ => degree_eq_zero_of_k2_free G hfree v
      rw [hsum0]; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      by_cases hVempty : (Finset.univ : Finset V) = ∅
      · have hcard0 : Fintype.card V = 0 := by rw [← Finset.card_univ, hVempty, Finset.card_empty]
        have hsum0 : ∑ v : V, G.degree v = 0 := by rw [hVempty, Finset.sum_empty]
        rw [hsum0, hcard0]; norm_num
      · have hne : (Finset.univ : Finset V).Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
        obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hne
        set A : Finset V := G.neighborFinset v₀
        set B : Finset V := Finset.univ \ A
        set d : ℕ := G.degree v₀
        set n : ℕ := Fintype.card V
        have hAcard : A.card = d := rfl
        have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
        have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
        have hd_le_n : d ≤ n := by
          have : A.card ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ A)
          simpa [hAcard, n] using this
        have hBcard : B.card + d = n := by
          have hc := Finset.card_union_of_disjoint hAB_disj
          rw [hAB_union, Finset.card_univ, hAcard] at hc
          linarith
        -- Induced graph on A is K_{k+1}-free
        have hfreeA : IsFinsetCliqueFree (G.induce (A : Set V)) (k + 1) :=
          induce_neighbor_cliqueFree G hfree v₀
        have hihA := ih hk1 (G.induce (A : Set V)) hfreeA
        have hcardA_type : Fintype.card {a // a ∈ (A : Set V)} = d := by
          simp [hAcard]
        rw [induce_sum_degrees_eq, hcardA_type] at hihA
        -- Split total degree sum over A and B
        have hdeg_split_a : ∀ a ∈ A,
            G.degree a = (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card := by
          intro a _
          have hd_ab : Disjoint (G.neighborFinset a ∩ A) (G.neighborFinset a ∩ B) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB_disj
          have hu_ab : (G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B) = G.neighborFinset a := by
            rw [← Finset.inter_union_distrib_left, hAB_union, Finset.inter_univ]
          rw [← Finset.card_union_of_disjoint hd_ab, hu_ab]; rfl
        have hsum_all : ∑ v : V, G.degree v =
            (∑ a ∈ A, (G.neighborFinset a ∩ A).card) +
            (∑ a ∈ A, (G.neighborFinset a ∩ B).card) +
            (∑ b ∈ B, G.degree b) := by
          rw [← hAB_union, Finset.sum_union hAB_disj]
          have hA_eq : ∑ a ∈ A, G.degree a =
              ∑ a ∈ A, (G.neighborFinset a ∩ A).card + ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hdeg_split_a
          rw [hA_eq]
        have hcross_le : ∑ a ∈ A, (G.neighborFinset a ∩ B).card ≤ ∑ b ∈ B, G.degree b := by
          rw [sum_inter_neighbor_symm]
          exact Finset.sum_le_sum fun b _ => Finset.card_le_card Finset.inter_subset_left
        have hB_le : ∑ b ∈ B, G.degree b ≤ B.card * d := by
          calc ∑ b ∈ B, G.degree b ≤ ∑ _b ∈ B, d := Finset.sum_le_sum fun b _ => hv₀_max b (Finset.mem_univ b)
            _ = B.card * d := by rw [Finset.sum_const, smul_eq_mul]
        -- Pure integer completion of the square: `(k * n - (k + 1) * d)^2 ≥ 0`
        have hZ_sum : (k : ℤ) * ((∑ v : V, G.degree v : ℕ) : ℤ) ≤
            ((k : ℤ) - 1) * (d : ℤ) ^ 2 + 2 * (k : ℤ) * ((B.card : ℤ) * (d : ℤ)) := by
          have h1 : (∑ v : V, G.degree v : ℕ) ≤
              (∑ a ∈ A, (G.neighborFinset a ∩ A).card) + 2 * (B.card * d) := by
            linarith
          have h2 : k * (∑ v : V, G.degree v) ≤
              k * (∑ a ∈ A, (G.neighborFinset a ∩ A).card) + 2 * k * (B.card * d) := by
            have hm := Nat.mul_le_mul_left k h1
            linarith
          have h3 : k * (∑ v : V, G.degree v) ≤ (k - 1) * d ^ 2 + 2 * k * (B.card * d) := by
            linarith
          have h3Z : ((k * (∑ v : V, G.degree v) : ℕ) : ℤ) ≤
              (((k - 1) * d ^ 2 + 2 * k * (B.card * d) : ℕ) : ℤ) := Int.ofNat_le.mpr h3
          have hksub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk1
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
              Nat.cast_mul, Nat.cast_ofNat, hksub] at h3Z
          exact h3Z
        have hBZ : (B.card : ℤ) = (n : ℤ) - (d : ℤ) := by
          have hEq : ((B.card + d : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hBcard
          push_cast at hEq
          linarith
        have hsq : (0 : ℤ) ≤ ((k : ℤ) * (n : ℤ) - ((k : ℤ) + 1) * (d : ℤ)) ^ 2 := sq_nonneg _
        have hmulZ : (k : ℤ) * (((k : ℤ) + 1) * ((∑ v : V, G.degree v : ℕ) : ℤ)) ≤
            (k : ℤ) * ((k : ℤ) * (n : ℤ) ^ 2) := by
          have hk1_pos : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
          have hstep := mul_le_mul_of_nonneg_left hZ_sum hk1_pos
          rw [hBZ] at hstep
          nlinarith [hstep, hsq]
        have hk_posZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk1
        have hfinZ : ((k : ℤ) + 1) * ((∑ v : V, G.degree v : ℕ) : ℤ) ≤ (k : ℤ) * (n : ℤ) ^ 2 :=
          le_of_mul_le_mul_left hmulZ hk_posZ
        have hfinN : (k + 1) * (∑ v : V, G.degree v) ≤ k * n ^ 2 := by exact_mod_cast hfinZ
        simpa [Nat.add_sub_cancel, n] using hfinN

/-! ## Section 2: Headline Theorems — Turán (1941) & Mantel (1907) -/

/-- **HEADLINE 1 — Turán's Graph Theorem (1941):**
    Every `K_{r + 1}`-free simple graph `G` on `n = Fintype.card V` vertices (`1 ≤ r`) satisfies
      `2 * r * G.edgeFinset.card ≤ (r - 1) * (Fintype.card V) ^ 2`! -/
theorem turan_graph_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hfree : IsFinsetCliqueFree G (r + 1)) :
    2 * r * G.edgeFinset.card ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg := turan_degree_sum_bound r hr G hfree
  rw [hhand] at hdeg
  linarith

/-- **HEADLINE 2 — Mantel's Theorem (1907):**
    Every triangle-free (`K_3`-free) simple graph `G` on `n` vertices satisfies
      `4 * G.edgeFinset.card ≤ (Fintype.card V) ^ 2`! -/
theorem mantel_triangle_free_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : IsFinsetCliqueFree G 3) :
    4 * G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
  have h := turan_graph_theorem G (r := 2) (by norm_num) hfree
  linarith

/-! ## Section 3: Constructive Turán Graph `T(n, r)` & Exact Equality Sharpness -/

/-- Constructive `r`-partite Turán graph `T(n, r)` on `Fin n`: `u` and `v` are adjacent iff
    `u.val % r ≠ v.val % r`. -/
def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (n r : ℕ) : DecidableRel (turanGraph n r).Adj := by
  intro u v; unfold turanGraph; infer_instance

/-- **Pigeonhole `K_{r + 1}`-Freeness of `T(n, r)`:**
    For every `1 ≤ r` and `n : ℕ`, `turanGraph n r` is `K_{r + 1}`-free! -/
theorem turanGraph_cliqueFree (n r : ℕ) (hr : 1 ≤ r) :
    IsFinsetCliqueFree (turanGraph n r) (r + 1) := by
  intro S hScard
  let f : Fin n → Fin r := fun u => ⟨u.val % r, Nat.mod_lt u.val (Nat.pos_of_ne_zero (by linarith))⟩
  have hlt : (Finset.univ : Finset (Fin r)).card < S.card := by
    rw [Finset.card_univ, Fintype.card_fin, hScard]; linarith
  have hmaps : ∀ u ∈ S, f u ∈ (Finset.univ : Finset (Fin r)) := fun _ _ => Finset.mem_univ _
  obtain ⟨u, hu, v, hv, huv, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨u, hu, v, hv, huv, ?_⟩
  unfold turanGraph
  dsimp only
  intro hne
  exact hne (congrArg Fin.val hfeq)

/-- **HEADLINE 3 — Exact Equality Sharpness of Balanced Turán Graph `T(r * q, r)`:**
    When `n = r * q` (`1 ≤ r`), EVERY vertex of `turanGraph (r * q) r` has degree `(r - 1) * q`,
    achieving EXACT EQUALITY `2 * r * |E(T(r * q, r))| = (r - 1) * (r * q) ^ 2`! -/
theorem turanGraph_sharp_mul (r q : ℕ) (hr : 1 ≤ r) :
    IsFinsetCliqueFree (turanGraph (r * q) r) (r + 1) ∧
    2 * r * (turanGraph (r * q) r).edgeFinset.card = (r - 1) * (r * q) ^ 2 := by
  refine ⟨turanGraph_cliqueFree (r * q) r hr, ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  -- Every residue class `c < r` has exact size `q` inside `Fin (r * q)`
  have hclass_card : ∀ c : ℕ, c < r →
      ((Finset.univ : Finset (Fin (r * q))).filter (fun v => v.val % r = c)).card = q := by
    intro c hc
    have hbij : ((Finset.univ : Finset (Fin (r * q))).filter (fun v => v.val % r = c)).card =
        (Finset.range q).card := by
      refine Finset.card_nbij (fun v => v.val / r) ?_ ?_ ?_
      · intro v _
        have hlt : v.val < q * r := lt_of_lt_of_eq v.isLt (Nat.mul_comm r q)
        have hq : v.val / r < q := (Nat.div_lt_iff_lt_mul hr_pos).mpr hlt
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hq)
      · intro v₁ hv₁ v₂ hv₂ hdiv
        dsimp only at hdiv
        have hc1 : v₁.val % r = c := (Finset.mem_filter.mp hv₁).2
        have hc2 : v₂.val % r = c := (Finset.mem_filter.mp hv₂).2
        have hd1 := Nat.div_add_mod v₁.val r
        have hd2 := Nat.div_add_mod v₂.val r
        rw [hdiv, hc1] at hd1
        rw [hc2] at hd2
        exact Fin.ext (by linarith)
      · intro k hk
        have hkq : k < q := Finset.mem_range.mp (Finset.mem_coe.mp hk)
        have hlt : r * k + c < r * q := by
          have hk1 : k + 1 ≤ q := hkq
          have hmul : r * (k + 1) ≤ r * q := Nat.mul_le_mul_left r hk1
          linarith
        refine ⟨⟨r * k + c, hlt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
        · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        · dsimp only; rw [Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hc, add_zero]
    rw [hbij, Finset.card_range]
  have hdeg : ∀ u : Fin (r * q), (turanGraph (r * q) r).degree u = (r - 1) * q := by
    intro u
    rw [SimpleGraph.degree]
    have hcompl : (turanGraph (r * q) r).neighborFinset u =
        (Finset.univ : Finset (Fin (r * q))).filter (fun v => ¬ v.val % r = u.val % r) := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [turanGraph, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    rw [hcompl]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (r * q)))) (p := fun v => v.val % r = u.val % r)
    rw [Finset.card_univ, Fintype.card_fin, hclass_card (u.val % r) (Nat.mod_lt u.val hr_pos)] at hpart
    have hmul_sub : (r - 1) * q + q = r * q := by
      have hc := Nat.sub_add_cancel hr
      calc (r - 1) * q + q = ((r - 1) + 1) * q := by ring
        _ = r * q := by rw [hc]
    linarith
  have hhand := (turanGraph (r * q) r).sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Fin (r * q), (turanGraph (r * q) r).degree u = (r * q) * ((r - 1) * q) := by
    calc ∑ u : Fin (r * q), (turanGraph (r * q) r).degree u
        = ∑ _u : Fin (r * q), (r - 1) * q := Finset.sum_congr rfl fun u _ => hdeg u
      _ = (r * q) * ((r - 1) * q) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum] at hhand
  calc 2 * r * (turanGraph (r * q) r).edgeFinset.card
      = r * (2 * (turanGraph (r * q) r).edgeFinset.card) := by ring
    _ = r * ((r * q) * ((r - 1) * q)) := by rw [← hhand]
    _ = (r - 1) * (r * q) ^ 2 := by ring

end

end ExactFlickerTheorem.Research.PegBoardSprint36
