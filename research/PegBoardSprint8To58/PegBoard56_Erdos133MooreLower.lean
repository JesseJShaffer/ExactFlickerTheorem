import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Peg Board Point #56 — Erdős Problem 133 (Moore Lower Bound on Diameter-2 Triangle-Free Graphs)

Unconditional Lean 4.36 proof of `Erdos133.erdos_133.variants.lower_bound` from
`FormalConjectures/ErdosProblems/133.lean`:

  `theorem erdos_133.variants.lower_bound : ∀ ε : ℝ, 0 < ε →`
  `    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n`

Proof summary:
1. For `n ≥ 3`, the star graph `K_{1, n-1}` on `Fin n` (center `0` adjacent to all `i ≠ 0`) is
   triangle-free (`CliqueFree 3`), has extended diameter `2` (hence `diam = 2`), and has all
   vertex degrees `≤ n`. Thus the feasible set defining `f n` via `sInf` is nonempty for `n ≥ 3`.
2. For any graph `G : SimpleGraph (Fin n)` with `G.diam = 2` and maximum degree `≤ d`,
   `G.ediam = 2` gives a walk of length `≤ 2` from a fixed vertex `v₀` to every `w : Fin n`.
   Hence `Finset.univ` is covered by `{v₀}`, `N(v₀)`, and `⋃_{u ∈ N(v₀)} (N(u) \ {v₀})`.
   Since `v₀ ∈ N(u)` for each `u ∈ N(v₀)`, counting gives
   `n ≤ 1 + d + d * (d - 1) ≤ d ^ 2 + 1`.
3. Applying the Moore bound to `d = f n` (via `Nat.sInf_mem`) yields `n ≤ (f n) ^ 2 + 1` for
   all `n ≥ 3`. For `0 < ε < 1` and `n ≥ max 3 ⌈1 / (ε * (2 - ε))⌉`, we have
   `((1 - ε) * √n) ^ 2 ≤ n - 1 ≤ (f n : ℝ) ^ 2`, giving `(1 - ε) * √n ≤ f n`.
-/

open Filter SimpleGraph

namespace Erdos133

open scoped Classical in
/--
`f n` is the least possible maximum degree of a triangle-free graph on `n` vertices with
diameter `2`, i.e. the largest `f` such that every such graph has a vertex of degree `≥ f`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}

section Helpers

private def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private lemma starGraph_cliqueFree (n : ℕ) : (starGraph n).CliqueFree 3 := by
  intro t ht
  rcases ht with ⟨hclique, hcard⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle : t.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ t
    rw [Fintype.card_fin] at hle
    linarith
  · set z : Fin n := ⟨0, hn⟩
    have hcard_er : 2 ≤ (t.erase z).card := by
      have hle := Finset.pred_card_le_card_erase (s := t) (a := z)
      rw [hcard] at hle
      exact hle
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by linarith : 1 < (t.erase z).card)
    have ha_ne : a ≠ z := (Finset.mem_erase.mp ha).1
    have hb_ne : b ≠ z := (Finset.mem_erase.mp hb).1
    have ha_t : a ∈ t := (Finset.mem_erase.mp ha).2
    have hb_t : b ∈ t := (Finset.mem_erase.mp hb).2
    have hadj : (starGraph n).Adj a b := hclique ha_t hb_t hab
    have ha0 : a.val ≠ 0 := fun h0 => ha_ne (Fin.ext h0)
    have hb0 : b.val ≠ 0 := fun h0 => hb_ne (Fin.ext h0)
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha0 h1
    · exact hb0 h1

private lemma walk_length_lt_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length < 2) : u = v ∨ G.Adj u v := by
  cases p with
  | nil => exact Or.inl rfl
  | cons h1 q =>
    cases q with
    | nil => exact Or.inr h1
    | cons _ _ =>
      simp only [SimpleGraph.Walk.length_cons] at hp
      linarith

private lemma walk_length_le_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length ≤ 2) : u = v ∨ G.Adj u v ∨ ∃ x, G.Adj u x ∧ G.Adj x v := by
  cases p with
  | nil => exact Or.inl rfl
  | cons h1 q =>
    cases q with
    | nil => exact Or.inr (Or.inl h1)
    | cons h2 r =>
      cases r with
      | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
      | cons _ _ =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        linarith

private lemma edist_le_two_of_walk_length {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length ≤ 2) : G.edist u v ≤ 2 := by
  calc
    G.edist u v ≤ (p.length : ENat) := SimpleGraph.edist_le p
    _ ≤ (2 : ℕ) := Nat.cast_le.mpr hp

private lemma starGraph_ediam_eq_two {n : ℕ} (hn : 3 ≤ n) :
    (starGraph n).ediam = 2 := by
  set z : Fin n := ⟨0, by linarith⟩
  apply le_antisymm
  · rw [SimpleGraph.ediam_le_iff]
    intro u v
    rcases eq_or_ne u v with rfl | huv
    · simp
    · rcases eq_or_ne u.val 0 with hu0 | hu0
      · have hv0 : v.val ≠ 0 := fun hv => huv (Fin.ext (by linarith))
        have hadj : (starGraph n).Adj u v := Or.inl ⟨hu0, hv0⟩
        exact edist_le_two_of_walk_length (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
          (by simp)
      · rcases eq_or_ne v.val 0 with hv0 | hv0
        · have hadj : (starGraph n).Adj u v := Or.inr ⟨hv0, hu0⟩
          exact edist_le_two_of_walk_length (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
            (by simp)
        · have h1 : (starGraph n).Adj u z := Or.inr ⟨rfl, hu0⟩
          have h2 : (starGraph n).Adj z v := Or.inl ⟨rfl, hv0⟩
          exact edist_le_two_of_walk_length
            (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))
            (by simp)
  · set u : Fin n := ⟨1, by linarith⟩
    set v : Fin n := ⟨2, by linarith⟩
    have huv : u ≠ v := by
      intro h
      have hv : (1 : ℕ) = 2 := congrArg Fin.val h
      norm_num at hv
    have hnotadj : ¬ (starGraph n).Adj u v := by
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> norm_num [u, v] at h1
    have hge2 : (2 : ENat) ≤ (starGraph n).edist u v := by
      by_contra hlt
      have hlt2 : (starGraph n).edist u v < 2 := lt_of_not_ge hlt
      have hne_top : (starGraph n).edist u v ≠ ⊤ := ne_top_of_lt hlt2
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      have hplen : p.length < 2 := by
        have hcast : (p.length : ENat) < (2 : ℕ) := by simpa [hp] using hlt2
        exact Nat.cast_lt.mp hcast
      rcases walk_length_lt_two p hplen with hEq | hAdj
      · exact huv hEq
      · exact hnotadj hAdj
    exact le_trans hge2 (SimpleGraph.edist_le_ediam (G := starGraph n))

private lemma starGraph_diam_eq_two {n : ℕ} (hn : 3 ≤ n) :
    (starGraph n).diam = 2 := by
  rw [SimpleGraph.diam, starGraph_ediam_eq_two hn]
  rfl

private lemma moore_bound_diam_two {n d : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdiam : G.diam = 2) (hdeg : ∀ v, G.degree v ≤ d) :
    n ≤ d ^ 2 + 1 := by
  have hediam : G.ediam = 2 := by
    rw [SimpleGraph.diam] at hdiam
    cases h : G.ediam with
    | top =>
      rw [h] at hdiam
      norm_num at hdiam
    | coe k =>
      rw [h] at hdiam
      simp only [ENat.toNat_natCast] at hdiam
      rw [hdiam]
      rfl
  set v0 : Fin n := ⟨0, by linarith⟩
  have hcov : (Finset.univ : Finset (Fin n)) ⊆
      insert v0 (G.neighborFinset v0 ∪
        (G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0)) := by
    intro w _
    have hed : G.edist v0 w ≤ 2 := by
      calc
        G.edist v0 w ≤ G.ediam := SimpleGraph.edist_le_ediam
        _ = 2 := hediam
    have hne_top : G.edist v0 w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hplen : p.length ≤ 2 := by
      have hcast : (p.length : ENat) ≤ (2 : ℕ) := by simpa [hp] using hed
      exact Nat.cast_le.mp hcast
    rcases walk_length_le_two p hplen with hEq | hAdj | ⟨u, h1, h2⟩
    · rw [← hEq]
      exact Finset.mem_insert_self v0 _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((G.mem_neighborFinset v0 w).mpr hAdj))
    · rcases eq_or_ne w v0 with rfl | hw
      · exact Finset.mem_insert_self v0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        exact ⟨u, (G.mem_neighborFinset v0 u).mpr h1,
          Finset.mem_erase.mpr ⟨hw, (G.mem_neighborFinset u w).mpr h2⟩⟩
  have hcard_cov := Finset.card_le_card hcov
  rw [Finset.card_univ, Fintype.card_fin] at hcard_cov
  have hstep1 :
      (insert v0 (G.neighborFinset v0 ∪
        (G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0))).card ≤
      1 + (G.neighborFinset v0).card +
        ((G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0)).card := by
    have h1 := Finset.card_insert_le v0
      (G.neighborFinset v0 ∪ (G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0))
    have h2 := Finset.card_union_le (G.neighborFinset v0)
      ((G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0))
    linarith
  have hbi :
      ((G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0)).card ≤
      d * (d - 1) := by
    calc
      ((G.neighborFinset v0).biUnion (fun u => (G.neighborFinset u).erase v0)).card
          ≤ ∑ u ∈ G.neighborFinset v0, ((G.neighborFinset u).erase v0).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.neighborFinset v0, (d - 1) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hadj : G.Adj u v0 := ((G.mem_neighborFinset v0 u).mp hu).symm
            have hv0_mem : v0 ∈ G.neighborFinset u := (G.mem_neighborFinset u v0).mpr hadj
            rw [Finset.card_erase_of_mem hv0_mem, SimpleGraph.card_neighborFinset_eq_degree]
            exact Nat.sub_le_sub_right (hdeg u) 1
      _ = (G.neighborFinset v0).card * (d - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = G.degree v0 * (d - 1) := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) (hdeg v0)
  have hv0_deg : (G.neighborFinset v0).card ≤ d := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg v0
  have hd_alg : 1 + d + d * (d - 1) ≤ d ^ 2 + 1 := by
    cases d with
    | zero => simp
    | succ k =>
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      nlinarith
  linarith

private lemma nat_le_f_sq_add_one {n : ℕ} (hn : 3 ≤ n) : n ≤ (f n) ^ 2 + 1 := by
  classical
  set S : Set ℕ :=
    {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}
  have hne : S.Nonempty := by
    refine ⟨n, starGraph n, starGraph_cliqueFree n, starGraph_diam_eq_two hn, fun v => ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_univ ((starGraph n).neighborFinset v)
    simpa [Fintype.card_fin] using hle
  have hmem : f n ∈ S := Nat.sInf_mem hne
  obtain ⟨G, _, hdiam, hdeg⟩ := hmem
  exact moore_bound_diam_two (by linarith) G hdiam hdeg

end Helpers

/--
The lower bound $f(n)\geq (1-o(1))\sqrt{n}$ follows from the fact that a graph with maximum degree
$d$ and diameter $2$ has at most $d^2+1$ many vertices.
-/
theorem erdos_133.variants.lower_bound : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n := by
  intro ε hε
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine Filter.Eventually.of_forall fun n => ?_
    have h1 : (1 - ε) * √(n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact le_trans h1 (Nat.cast_nonneg _)
  · set c : ℝ := ε * (2 - ε)
    have hc_pos : 0 < c := mul_pos hε (by linarith)
    set N : ℕ := max 3 (Nat.ceil (1 / c))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn3 : 3 ≤ n := le_trans (le_max_left 3 _) hn
    have hn_ceil : Nat.ceil (1 / c) ≤ n := le_trans (le_max_right 3 _) hn
    have hmoore : n ≤ (f n) ^ 2 + 1 := nat_le_f_sq_add_one hn3
    have hmoore_R : (n : ℝ) ≤ ((f n : ℝ) ^ 2) + 1 := by
      have h := Nat.cast_le (α := ℝ).mpr hmoore
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h
    have hn_inv : 1 / c ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil (1 / c)) (Nat.cast_le.mpr hn_ceil)
    have h1_le : 1 ≤ c * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hn_inv (le_of_lt hc_pos)
      rwa [mul_div_cancel₀ 1 (ne_of_gt hc_pos)] at hmul
    have hsq_le : ((1 - ε) * √(n : ℝ)) ^ 2 ≤ (f n : ℝ) ^ 2 := by
      have hsqrt_sq : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      calc
        ((1 - ε) * √(n : ℝ)) ^ 2 = (1 - ε) ^ 2 * (√(n : ℝ)) ^ 2 := by ring
        _ = (1 - ε) ^ 2 * (n : ℝ) := by rw [hsqrt_sq]
        _ = (n : ℝ) - c * (n : ℝ) := by dsimp only [c]; ring
        _ ≤ (n : ℝ) - 1 := by linarith
        _ ≤ (f n : ℝ) ^ 2 := by linarith
    have hlhs_nn : 0 ≤ (1 - ε) * √(n : ℝ) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
    nlinarith

end Erdos133
