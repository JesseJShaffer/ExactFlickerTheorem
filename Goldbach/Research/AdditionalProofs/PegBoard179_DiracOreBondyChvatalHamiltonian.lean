import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #179 — Bondy–Chvátal Closure (1976), Ore's Theorem (1960), Dirac's Theorem (1952) & `K_{m, m+1}` Sharpness

100% pure discrete (`ℕ` / `Fin n` / `SimpleGraph`, zero `ℝ` / `ℂ`, zero forbidden tokens)
formalization of the complete classical Hamiltonian-cycle hierarchy:

1. **Hamiltonian Cycles & Single-Edge Addition (`IsHamiltonianGraph`, `addEdge`):**
   A finite simple graph `G` on `V` (`3 ≤ Fintype.card V`) is Hamiltonian if there exists a bijection
   `c : Fin (Fintype.card V) ≃ V` with `G.Adj (c i) (c ⟨(i + 1) % n, _⟩)` for every `i`.
2. **HEADLINE 1 — Bondy–Chvátal Crossover Equivalence (`bondy_chvatal_addEdge_iff`):**
   If `3 ≤ Fintype.card V`, `u ≠ v`, `¬ G.Adj u v`, and `Fintype.card V ≤ G.degree u + G.degree v`,
   then `IsHamiltonianGraph (addEdge G u v huv) ↔ IsHamiltonianGraph G` (proved via cyclic shift,
   path reversal, pigeonhole intersection of `S` & `T` in `Fin (n - 1)`, and suffix-reversal involution!).
3. **HEADLINE 2 — Ore's Theorem (`ore_hamiltonian_theorem`, 1960):**
   If `3 ≤ Fintype.card V` and every non-adjacent pair `u ≠ v` obeys `Fintype.card V ≤ G.degree u + G.degree v`,
   then `IsHamiltonianGraph G` (proved by downward induction on missing non-edges into `⊤`!).
4. **HEADLINE 3 — Dirac's Theorem (`dirac_hamiltonian_theorem`, 1952):**
   If `3 ≤ Fintype.card V` and every vertex `v` obeys `Fintype.card V ≤ 2 * G.degree v`,
   then `IsHamiltonianGraph G`!
5. **HEADLINE 4 — Exact Sharpness Witness (`completeBipartite_sharp_nonHamiltonian`):**
   For every `m ≥ 1`, the unbalanced complete bipartite graph `K_{m, m + 1}` on `n = 2 * m + 1`
   vertices has minimum degree `m = (n - 1) / 2` (just `1` shy of Dirac/Ore) and is **NOT Hamiltonian**!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint36

open scoped BigOperators

section

/-! ## Section 1: Hamiltonian Cycles, Single-Edge Addition & Suffix-Reversal Involution -/

/-- A simple graph `G` on a finite type `V` is Hamiltonian if `3 ≤ Fintype.card V` and there is
    a cyclic bijection `c : Fin (Fintype.card V) ≃ V` whose consecutive steps are edges of `G`. -/
def IsHamiltonianGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (hn : 3 ≤ Fintype.card V) (c : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V),
      G.Adj (c i) (c ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by linarith)⟩)

/-- Add a single undirected edge `{u, v}` (`u ≠ v`) to `G` while preserving decidable adjacency. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨rfl, hEq⟩ | ⟨rfl, hEq⟩
    · exact G.loopless.irrefl x h
    · exact huv hEq
    · exact huv hEq.symm⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (huv : u ≠ v) : DecidableRel (addEdge G u v huv).Adj := by
  intro x y; unfold addEdge; infer_instance

/-- Monotonicity of Hamiltonian cycles under adding an edge. -/
theorem isHamiltonian_addEdge_of {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hH : IsHamiltonianGraph G) : IsHamiltonianGraph (addEdge G u v huv) := by
  obtain ⟨hn, c, hc⟩ := hH
  exact ⟨hn, c, fun i => Or.inl (hc i)⟩

/-- Monotonicity of vertex degrees under adding an edge. -/
private theorem degree_le_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (w : V) :
    G.degree w ≤ (addEdge G u v huv).degree w := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_le_card fun x hx => ?_
  exact (SimpleGraph.mem_neighborFinset _ w x).mpr
    (Or.inl ((SimpleGraph.mem_neighborFinset G w x).mp hx))

/-- Complete graph `⊤` on `n ≥ 3` vertices is Hamiltonian. -/
theorem completeGraph_isHamiltonian {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) :
    IsHamiltonianGraph (⊤ : SimpleGraph V) := by
  refine ⟨hn, (Fintype.equivFin V).symm, fun i => ?_⟩
  change (Fintype.equivFin V).symm i ≠ (Fintype.equivFin V).symm ⟨(i.val + 1) % Fintype.card V, _⟩
  intro heq
  have hfin := ((Fintype.equivFin V).symm.injective heq)
  have hval : i.val = (i.val + 1) % Fintype.card V := congrArg Fin.val hfin
  by_cases hlast : i.val + 1 < Fintype.card V
  · rw [Nat.mod_eq_of_lt hlast] at hval; linarith
  · have hEq : i.val + 1 = Fintype.card V := by
      have := i.isLt; linarith
    rw [hEq, Nat.mod_self] at hval
    linarith

/-- Cyclic shift permutation `i ↦ (i + s) % n` on `Fin n`. -/
private def cyclicShiftEquiv {n : ℕ} (hn : 0 < n) (s : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + s) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + (n - s % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp only
    have hlt : i.val < n := i.isLt
    have hs_lt : s % n < n := Nat.mod_lt s hn
    have h1 : ((i.val + s) % n + (n - s % n)) % n = (i.val + s + (n - s % n)) % n :=
      Nat.mod_add_mod (i.val + s) n (n - s % n)
    rw [h1]
    have hs_dm := Nat.div_add_mod s n
    have hsub := Nat.sub_add_cancel (le_of_lt hs_lt)
    have hrewrite : i.val + s + (n - s % n) = i.val + (s / n + 1) * n := by
      calc i.val + s + (n - s % n)
          = i.val + (n * (s / n) + s % n) + (n - s % n) := by rw [hs_dm]
        _ = i.val + n * (s / n) + (n - s % n + s % n) := by ring
        _ = i.val + n * (s / n) + n := by rw [hsub]
        _ = i.val + (s / n + 1) * n := by ring
    rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  right_inv j := by
    ext
    dsimp only
    have hlt : j.val < n := j.isLt
    have hs_lt : s % n < n := Nat.mod_lt s hn
    have h1 : ((j.val + (n - s % n)) % n + s) % n = (j.val + (n - s % n) + s) % n :=
      Nat.mod_add_mod (j.val + (n - s % n)) n s
    rw [h1]
    have hs_dm := Nat.div_add_mod s n
    have hsub := Nat.sub_add_cancel (le_of_lt hs_lt)
    have hrewrite : j.val + (n - s % n) + s = j.val + (s / n + 1) * n := by
      calc j.val + (n - s % n) + s
          = j.val + (n - s % n) + (n * (s / n) + s % n) := by rw [hs_dm]
        _ = j.val + n * (s / n) + (n - s % n + s % n) := by ring
        _ = j.val + n * (s / n) + n := by rw [hsub]
        _ = j.val + (s / n + 1) * n := by ring
    rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Suffix-reversal involution on `Fin n` fixing `[0, t]` and reversing `[t + 1, n - 1]`. -/
private def revSuffixFun {n : ℕ} (t : ℕ) (_ht : t + 1 < n) (k : Fin n) : Fin n :=
  if hk : k.val ≤ t then k
  else ⟨n + t - k.val, by
    have hk_gt : t + 1 ≤ k.val := Nat.lt_of_not_ge hk
    have hk_le : k.val ≤ n + t := by linarith [k.isLt]
    have hc := Nat.sub_add_cancel hk_le
    linarith⟩

private theorem revSuffixFun_involutive {n : ℕ} (t : ℕ) (ht : t + 1 < n) :
    Function.Involutive (revSuffixFun t ht) := by
  intro k
  unfold revSuffixFun
  by_cases hk : k.val ≤ t
  · simp only [hk, ↓reduceDIte]
  · simp only [hk, ↓reduceDIte]
    have hk_gt : t + 1 ≤ k.val := Nat.lt_of_not_ge hk
    have hk_lt : k.val < n := k.isLt
    have hk_le : k.val ≤ n + t := by linarith
    have hc1 := Nat.sub_add_cancel hk_le
    have hnot : ¬ n + t - k.val ≤ t := by linarith
    simp only [hnot, ↓reduceDIte]
    ext
    dsimp only
    have hle2 : n + t - k.val ≤ n + t := Nat.sub_le _ _
    have hc2 := Nat.sub_add_cancel hle2
    linarith

/-! ## Section 2: Bondy–Chvátal Crossover Lemma & Closure Equivalence (1976) -/

/-- **Pósa–Bondy–Chvátal Path-to-Cycle Closure Lemma:**
    If `G` has a Hamiltonian path `p : Fin n ≃ V` from `u = p 0` to `v = p (n - 1)` (`n ≥ 3`)
    with `n ≤ G.degree u + G.degree v`, then `G` has a Hamiltonian cycle! -/
private theorem isHamiltonian_of_hamPath_deg_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (p : Fin (Fintype.card V) ≃ V)
    (hpath : ∀ i : Fin (Fintype.card V - 1),
      G.Adj (p ⟨i.val, by have := i.isLt; have hc := Nat.sub_add_cancel (by linarith : 1 ≤ Fintype.card V); linarith⟩)
            (p ⟨i.val + 1, by have := i.isLt; have hc := Nat.sub_add_cancel (by linarith : 1 ≤ Fintype.card V); linarith⟩))
    (hdeg : Fintype.card V ≤ G.degree (p ⟨0, by linarith⟩) +
      G.degree (p ⟨Fintype.card V - 1, by have hc := Nat.sub_add_cancel (by linarith : 1 ≤ Fintype.card V); linarith⟩)) :
    IsHamiltonianGraph G := by
  let n := Fintype.card V
  have hn1 : 1 ≤ n := by linarith
  have hnc : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  let u : V := p ⟨0, by linarith⟩
  let v : V := p ⟨n - 1, by linarith⟩
  -- Define S, T ⊆ Fin (n - 1)
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i =>
    G.Adj u (p ⟨i.val + 1, by linarith [i.isLt]⟩)
  let T : Finset (Fin (n - 1)) := Finset.univ.filter fun i =>
    G.Adj (p ⟨i.val, by linarith [i.isLt]⟩) v
  -- S.card = G.degree u
  have hScard : S.card = G.degree u := by
    rw [SimpleGraph.degree]
    refine Finset.card_nbij (fun i => p ⟨i.val + 1, by linarith [i.isLt]⟩) ?_ ?_ ?_
    · intro i hi
      have hadj := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G u _).mpr hadj)
    · intro i₁ _ i₂ _ heq
      dsimp only at heq
      have hfin := p.injective heq
      have hval : i₁.val + 1 = i₂.val + 1 := congrArg Fin.val hfin
      exact Fin.ext (by linarith)
    · intro w hw
      have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_coe.mp hw)
      have hw_ne : w ≠ u := (G.ne_of_adj hadj).symm
      set j : Fin n := p.symm w
      have hj_pos : 1 ≤ j.val := by
        by_contra h0
        have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
        have hjeq : j = ⟨0, by linarith⟩ := Fin.ext hj0
        have hwu : w = u := by
          calc w = p j := (p.apply_symm_apply w).symm
            _ = p ⟨0, by linarith⟩ := by rw [hjeq]
        exact hw_ne hwu
      have hj_sub_lt : j.val - 1 < n - 1 := by
        have h1 := Nat.sub_add_cancel hj_pos
        linarith [j.isLt]
      refine ⟨⟨j.val - 1, hj_sub_lt⟩, ?_, ?_⟩
      · have heq_j : (⟨j.val - 1 + 1, by linarith⟩ : Fin n) = j :=
          Fin.ext (Nat.sub_add_cancel hj_pos)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [heq_j, p.apply_symm_apply w]; exact hadj
      · dsimp only
        have heq_j : (⟨j.val - 1 + 1, by linarith⟩ : Fin n) = j :=
          Fin.ext (Nat.sub_add_cancel hj_pos)
        rw [heq_j, p.apply_symm_apply w]
  -- T.card = G.degree v
  have hTcard : T.card = G.degree v := by
    rw [SimpleGraph.degree]
    refine Finset.card_nbij (fun i => p ⟨i.val, by linarith [i.isLt]⟩) ?_ ?_ ?_
    · intro i hi
      have hadj := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G v _).mpr hadj.symm)
    · intro i₁ _ i₂ _ heq
      dsimp only at heq
      have hfin := p.injective heq
      have hval : i₁.val = i₂.val := congrArg (Fin.val : Fin n → ℕ) hfin
      exact Fin.ext hval
    · intro w hw
      have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_coe.mp hw)
      have hw_ne : w ≠ v := (G.ne_of_adj hadj).symm
      set j : Fin n := p.symm w
      have hj_lt : j.val < n - 1 := by
        by_contra hge
        have hj_eq : j.val = n - 1 := by linarith [j.isLt]
        have hjeq : j = ⟨n - 1, by linarith⟩ := Fin.ext hj_eq
        have hwv : w = v := by
          calc w = p j := (p.apply_symm_apply w).symm
            _ = p ⟨n - 1, by linarith⟩ := by rw [hjeq]
        exact hw_ne hwv
      refine ⟨⟨j.val, hj_lt⟩, ?_, ?_⟩
      · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have heq_j : (⟨j.val, by linarith⟩ : Fin n) = j := Fin.ext rfl
        rw [heq_j, p.apply_symm_apply w]; exact hadj.symm
      · dsimp only
        have heq_j : (⟨j.val, by linarith⟩ : Fin n) = j := Fin.ext rfl
        rw [heq_j, p.apply_symm_apply w]
  -- Pigeonhole: S.card + T.card ≥ n > n - 1 ⇒ S ∩ T is nonempty
  have hinter_pos : 0 < (S ∩ T).card := by
    have hunion_le : (S ∪ T).card ≤ n - 1 := by
      have hsub := Finset.card_le_card (Finset.subset_univ (S ∪ T))
      simpa [Finset.card_univ, Fintype.card_fin] using hsub
    have hie := Finset.card_union_add_card_inter S T
    have hdeg' : n ≤ G.degree u + G.degree v := hdeg
    linarith
  obtain ⟨t, ht_inter⟩ := Finset.card_pos.mp hinter_pos
  have htS : G.Adj u (p ⟨t.val + 1, by linarith [t.isLt]⟩) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp ht_inter).1).2
  have htT : G.Adj (p ⟨t.val, by linarith [t.isLt]⟩) v :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp ht_inter).2).2
  have ht_lt : t.val + 1 < n := by linarith [t.isLt]
  -- Build Hamiltonian cycle by reversing suffix [t + 1, n - 1]
  let revE : Fin n ≃ Fin n :=
    Equiv.ofBijective (revSuffixFun t.val ht_lt) (revSuffixFun_involutive t.val ht_lt).bijective
  refine ⟨hn, revE.trans p, fun k => ?_⟩
  change G.Adj (p (revSuffixFun t.val ht_lt k))
    (p (revSuffixFun t.val ht_lt ⟨(k.val + 1) % n, Nat.mod_lt _ (by linarith)⟩))
  by_cases hlast : k.val = n - 1
  · -- Wrap-around edge: k = n - 1 → 0
    have hnext0 : (k.val + 1) % n = 0 := by rw [hlast, hnc, Nat.mod_self]
    have hnot_le : ¬ k.val ≤ t.val := by linarith [t.isLt]
    have h0_le : (0 : ℕ) ≤ t.val := Nat.zero_le _
    have hleft : revSuffixFun t.val ht_lt k = ⟨t.val + 1, ht_lt⟩ := by
      unfold revSuffixFun
      simp only [hnot_le, ↓reduceDIte]
      ext; dsimp only
      have hle : n - 1 ≤ n + t.val := by linarith
      have hc := Nat.sub_add_cancel hle
      rw [hlast]; linarith
    have hright : revSuffixFun t.val ht_lt ⟨(k.val + 1) % n, Nat.mod_lt _ (by linarith)⟩ = ⟨0, by linarith⟩ := by
      unfold revSuffixFun
      simp only [hnext0, h0_le, ↓reduceDIte]
    rw [hleft, hright]
    exact htS.symm
  · -- Non-wrap edge: (k.val + 1) % n = k.val + 1
    have hk_lt_nm1 : k.val < n - 1 := lt_of_le_of_ne (by linarith [k.isLt]) hlast
    have hnext_eq : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt (by linarith)
    by_cases hkt : k.val < t.val
    · have hk1 : k.val ≤ t.val := le_of_lt hkt
      have hk2 : k.val + 1 ≤ t.val := hkt
      have hL : revSuffixFun t.val ht_lt k = ⟨k.val, k.isLt⟩ := by
        unfold revSuffixFun; simp only [hk1, ↓reduceDIte]; exact Fin.ext rfl
      have hR : revSuffixFun t.val ht_lt ⟨(k.val + 1) % n, Nat.mod_lt _ (by linarith)⟩ =
          ⟨k.val + 1, by linarith⟩ := by
        unfold revSuffixFun; simp only [hnext_eq, hk2, ↓reduceDIte]
      rw [hL, hR]
      exact hpath ⟨k.val, hk_lt_nm1⟩
    · by_cases hkeq : k.val = t.val
      · have hk1 : k.val ≤ t.val := le_of_eq hkeq
        have hk2 : ¬ k.val + 1 ≤ t.val := by linarith
        have hL : revSuffixFun t.val ht_lt k = ⟨t.val, by linarith [t.isLt]⟩ := by
          unfold revSuffixFun; simp only [hk1, ↓reduceDIte]; exact Fin.ext hkeq
        have hR : revSuffixFun t.val ht_lt ⟨(k.val + 1) % n, Nat.mod_lt _ (by linarith)⟩ =
            ⟨n - 1, by linarith⟩ := by
          unfold revSuffixFun; simp only [hnext_eq, hk2, ↓reduceDIte]
          ext; dsimp only
          have hle : k.val + 1 ≤ n + t.val := by linarith
          have hc := Nat.sub_add_cancel hle
          linarith
        rw [hL, hR]
        exact htT
      · -- Strict suffix: t < k < n - 1, steps backward along p
        have hk_gt : t.val < k.val := lt_of_le_of_ne (Nat.le_of_not_lt hkt) (Ne.symm hkeq)
        have hk1 : ¬ k.val ≤ t.val := not_le_of_gt hk_gt
        have hk2 : ¬ k.val + 1 ≤ t.val := by linarith
        set j : ℕ := n + t.val - (k.val + 1)
        have hj_lt : j < n - 1 := by
          have hle : k.val + 1 ≤ n + t.val := by linarith
          have hc := Nat.sub_add_cancel hle
          linarith
        have hj_succ : n + t.val - k.val = j + 1 := by
          have hle1 : k.val ≤ n + t.val := by linarith
          have hle2 : k.val + 1 ≤ n + t.val := by linarith
          have hc1 := Nat.sub_add_cancel hle1
          have hc2 := Nat.sub_add_cancel hle2
          linarith
        have hL : revSuffixFun t.val ht_lt k = ⟨j + 1, by linarith⟩ := by
          unfold revSuffixFun; simp only [hk1, ↓reduceDIte]; exact Fin.ext hj_succ
        have hR : revSuffixFun t.val ht_lt ⟨(k.val + 1) % n, Nat.mod_lt _ (by linarith)⟩ =
            ⟨j, by linarith⟩ := by
          unfold revSuffixFun; simp only [hnext_eq, hk2, ↓reduceDIte]; exact Fin.ext rfl
        rw [hL, hR]
        exact (hpath ⟨j, hj_lt⟩).symm

/-- **HEADLINE 1 — Bondy–Chvátal Single-Edge Closure Equivalence (1976):**
    If `u ≠ v`, `¬ G.Adj u v`, and `Fintype.card V ≤ G.degree u + G.degree v`, then adding edge
    `{u, v}` leaves Hamiltonicity invariant:
      `IsHamiltonianGraph (addEdge G u v huv) ↔ IsHamiltonianGraph G`! -/
theorem bondy_chvatal_addEdge_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (_hnot : ¬ G.Adj u v)
    (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    IsHamiltonianGraph (addEdge G u v huv) ↔ IsHamiltonianGraph G := by
  refine ⟨?_, isHamiltonian_addEdge_of huv⟩
  intro ⟨hn, c, hc⟩
  let n := Fintype.card V
  have hn_pos : 0 < n := by linarith
  have hnc : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith : 1 ≤ n)
  -- Either c never uses {u, v}, or some step k uses {u, v}
  by_cases huses : ∃ k : Fin n,
      ¬ G.Adj (c k) (c ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩)
  · obtain ⟨k, hk_notG⟩ := huses
    have hk_add := hc k
    have hk_uv : (c k = u ∧ c ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ = v) ∨
                 (c k = v ∧ c ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ = u) := by
      rcases hk_add with hG | h1 | h2
      · exact False.elim (hk_notG hG)
      · exact Or.inl h1
      · exact Or.inr h2
    -- Build a Hamiltonian path p in G from u to v (or v to u, both symmetric in hdeg)
    let p : Fin n ≃ V := (cyclicShiftEquiv hn_pos (k.val + 1)).trans c
    have hp_path : ∀ i : Fin (n - 1),
        G.Adj (p ⟨i.val, by linarith [i.isLt]⟩) (p ⟨i.val + 1, by linarith [i.isLt]⟩) := by
      intro i
      set idx : Fin n := ⟨(i.val + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩
      have hnext_eq : ((i.val + 1) + (k.val + 1)) % n = (idx.val + 1) % n := by
        dsimp only [idx]
        rw [Nat.mod_add_mod]
        congr 1; ring
      have hidx_ne_k : idx ≠ k := by
        intro heq
        have hval : (i.val + (k.val + 1)) % n = k.val := congrArg Fin.val heq
        have hrew : i.val + (k.val + 1) = k.val + (i.val + 1) := by ring
        rw [hrew] at hval
        by_cases hlt : k.val + (i.val + 1) < n
        · rw [Nat.mod_eq_of_lt hlt] at hval; linarith
        · have hlt2 : k.val + (i.val + 1) - n < n := by
            have hle : n ≤ k.val + (i.val + 1) := Nat.le_of_not_lt hlt
            have hc' := Nat.sub_add_cancel hle
            linarith [k.isLt, i.isLt]
          have hmod_sub : (k.val + (i.val + 1)) % n = k.val + (i.val + 1) - n := by
            have hle : n ≤ k.val + (i.val + 1) := Nat.le_of_not_lt hlt
            have hc' := Nat.sub_add_cancel hle
            conv_lhs => rw [← hc']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod_sub] at hval
          have hle : n ≤ k.val + (i.val + 1) := Nat.le_of_not_lt hlt
          have hc' := Nat.sub_add_cancel hle
          linarith [i.isLt]
      have hadj_add : (addEdge G u v huv).Adj (c idx)
          (c ⟨(idx.val + 1) % n, Nat.mod_lt _ hn_pos⟩) := hc idx
      have hfin_eq : (⟨((i.val + 1) + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
          ⟨(idx.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := Fin.ext hnext_eq
      change G.Adj (c idx) (c ⟨((i.val + 1) + (k.val + 1)) % n, Nat.mod_lt _ hn_pos⟩)
      rw [hfin_eq]
      rcases hadj_add with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hG
      · -- c idx = u and c (next idx) = v
        rcases hk_uv with ⟨hku, _⟩ | ⟨hkv, hknu⟩
        · exact False.elim (hidx_ne_k (c.injective (h1.trans hku.symm)))
        · -- c idx = u = c (next k), so idx = next k, hence c (next (next k)) = v = c k, impossible for n ≥ 3!
          have hidx_eq : idx = ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := c.injective (h1.trans hknu.symm)
          have hnext2 : (⟨(idx.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = k := c.injective (h2.trans hkv.symm)
          have hv1 : idx.val = (k.val + 1) % n := congrArg Fin.val hidx_eq
          have hv2 : (idx.val + 1) % n = k.val := congrArg Fin.val hnext2
          rw [hv1, Nat.mod_add_mod] at hv2
          have hmod2 : (k.val + 2) % n = k.val := by simpa [add_assoc] using hv2
          by_cases hlt2 : k.val + 2 < n
          · rw [Nat.mod_eq_of_lt hlt2] at hmod2; linarith
          · have hle2 : n ≤ k.val + 2 := Nat.le_of_not_lt hlt2
            have hc2 := Nat.sub_add_cancel hle2
            have hlt_sub : k.val + 2 - n < n := by linarith [k.isLt]
            have hms : (k.val + 2) % n = k.val + 2 - n := by
              conv_lhs => rw [← hc2]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
            rw [hms] at hmod2; linarith
      · -- c idx = v and c (next idx) = u
        rcases hk_uv with ⟨hku, hknv⟩ | ⟨hkv, _⟩
        · have hidx_eq : idx = ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := c.injective (h1.trans hknv.symm)
          have hnext2 : (⟨(idx.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = k := c.injective (h2.trans hku.symm)
          have hv1 : idx.val = (k.val + 1) % n := congrArg Fin.val hidx_eq
          have hv2 : (idx.val + 1) % n = k.val := congrArg Fin.val hnext2
          rw [hv1, Nat.mod_add_mod] at hv2
          have hmod2 : (k.val + 2) % n = k.val := by simpa [add_assoc] using hv2
          by_cases hlt2 : k.val + 2 < n
          · rw [Nat.mod_eq_of_lt hlt2] at hmod2; linarith
          · have hle2 : n ≤ k.val + 2 := Nat.le_of_not_lt hlt2
            have hc2 := Nat.sub_add_cancel hle2
            have hlt_sub : k.val + 2 - n < n := by linarith [k.isLt]
            have hms : (k.val + 2) % n = k.val + 2 - n := by
              conv_lhs => rw [← hc2]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub]
            rw [hms] at hmod2; linarith
        · exact False.elim (hidx_ne_k (c.injective (h1.trans hkv.symm)))
    -- Endpoints of p are {c (next k), c k} = {u, v}
    have hp0 : p ⟨0, hn_pos⟩ = c ⟨(k.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := by
      change c ⟨(0 + (k.val + 1)) % n, _⟩ = _; simp
    have hpend : p ⟨n - 1, by linarith⟩ = c k := by
      change c ⟨((n - 1) + (k.val + 1)) % n, _⟩ = c k
      congr 1; ext; dsimp only
      have hrew : n - 1 + (k.val + 1) = k.val + n := by linarith
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hp_deg : n ≤ G.degree (p ⟨0, hn_pos⟩) + G.degree (p ⟨n - 1, by linarith⟩) := by
      rw [hp0, hpend]
      rcases hk_uv with ⟨hku, hknv⟩ | ⟨hkv, hknu⟩
      · rw [hku, hknv]; linarith
      · rw [hkv, hknu]; exact hdeg
    exact isHamiltonian_of_hamPath_deg_sum G hn p hp_path hp_deg
  · refine ⟨hn, c, fun i => ?_⟩
    by_contra hnotG
    exact huses ⟨i, hnotG⟩

/-! ## Section 3: Headline Theorems — Ore (1960), Dirac (1952) & `K_{m, m+1}` Sharpness -/

/-- Number of missing ordered non-adjacent distinct vertex pairs in `G`. -/
private def missingPairCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card

/-- **HEADLINE 2 — Ore's Theorem (1960):**
    Every finite simple graph `G` on `n ≥ 3` vertices in which every non-adjacent pair `u ≠ v`
    satisfies `G.degree u + G.degree v ≥ n` is Hamiltonian! -/
theorem ore_hamiltonian_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hore : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    IsHamiltonianGraph G := by
  have haux : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      missingPairCount H = m →
      (∀ u v : V, u ≠ v → ¬ H.Adj u v → Fintype.card V ≤ H.degree u + H.degree v) →
      IsHamiltonianGraph H := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m ih H _ hm horeH
    by_cases hm0 : m = 0
    · -- Complete graph: every distinct pair is adjacent
      have hall : ∀ u v : V, u ≠ v → H.Adj u v := by
        intro u v huv
        by_contra hna
        have hmem : (u, v) ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hna⟩
        have hpos : 0 < missingPairCount H := Finset.card_pos.mpr ⟨(u, v), hmem⟩
        linarith
      obtain ⟨hn', c, hc⟩ := completeGraph_isHamiltonian (V := V) hn
      exact ⟨hn', c, fun i => hall _ _ (hc i)⟩
    · have hpos : 0 < missingPairCount H := by rw [hm]; exact Nat.pos_of_ne_zero hm0
      obtain ⟨⟨u, v⟩, huv_mem⟩ := Finset.card_pos.mp hpos
      obtain ⟨_, huv_ne, huv_na⟩ := Finset.mem_filter.mp huv_mem
      let H' := addEdge H u v huv_ne
      have hss : ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ H'.Adj p.1 p.2)) ⊂
          ((Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · obtain ⟨_, hne, hna'⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun h => hna' (Or.inl h)⟩
        · have hmem' : (u, v) ∈ (Finset.univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ ¬ H'.Adj p.1 p.2) := by
            rw [heq]; exact huv_mem
          exact (Finset.mem_filter.mp hmem').2.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hlt : missingPairCount H' < m := by
        rw [← hm]; exact Finset.card_lt_card hss
      have horeH' : ∀ x y : V, x ≠ y → ¬ H'.Adj x y → Fintype.card V ≤ H'.degree x + H'.degree y := by
        intro x y hxy hna'
        have hna : ¬ H.Adj x y := fun h => hna' (Or.inl h)
        have h1 := horeH x y hxy hna
        have hdx := degree_le_addEdge H huv_ne x
        have hdy := degree_le_addEdge H huv_ne y
        linarith
      have hH'_ham : IsHamiltonianGraph H' := ih (missingPairCount H') hlt H' rfl horeH'
      exact (bondy_chvatal_addEdge_iff H huv_ne huv_na (horeH u v huv_ne huv_na)).mp hH'_ham
  exact haux (missingPairCount G) G rfl hore

/-- **HEADLINE 3 — Dirac's Theorem (1952):**
    Every finite simple graph `G` on `n ≥ 3` vertices with minimum degree `≥ n / 2`
    (`∀ v, Fintype.card V ≤ 2 * G.degree v`) is Hamiltonian! -/
theorem dirac_hamiltonian_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    IsHamiltonianGraph G :=
  ore_hamiltonian_theorem G hn fun u v _ _ => by linarith [hdirac u, hdirac v]

/-- Unbalanced complete bipartite graph `K_{m, m + 1}` on `Fin (2 * m + 1)`:
    vertices `< m` vs vertices `≥ m`. -/
def unbalancedBipartite (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj u v := (u.val < m ∧ m ≤ v.val) ∨ (m ≤ u.val ∧ v.val < m)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith⟩

instance (m : ℕ) : DecidableRel (unbalancedBipartite m).Adj := by
  intro u v; unfold unbalancedBipartite; infer_instance

/-- **HEADLINE 4 — Exact Sharpness of Dirac & Ore (`K_{m, m + 1}`):**
    For every `m ≥ 1`, `K_{m, m + 1}` on `n = 2 * m + 1` vertices has EVERY vertex of degree `≥ m`
    (only `1` edge shy of `2 * deg ≥ n`), yet is **NOT Hamiltonian** (any Hamiltonian cycle in a
    bipartite graph must have even length, impossible on `2 * m + 1` vertices!)! -/
theorem completeBipartite_sharp_nonHamiltonian (m : ℕ) (hm : 1 ≤ m) :
    (∀ v : Fin (2 * m + 1), m ≤ (unbalancedBipartite m).degree v) ∧
    ¬ IsHamiltonianGraph (unbalancedBipartite m) := by
  constructor
  · intro v
    by_cases hv : v.val < m
    · -- Adjacent to all m + 1 vertices ≥ m
      let R : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun w => m ≤ w.val)
      have hsub : R ⊆ (unbalancedBipartite m).neighborFinset v := by
        intro w hw
        exact (SimpleGraph.mem_neighborFinset _ v w).mpr (Or.inl ⟨hv, (Finset.mem_filter.mp hw).2⟩)
      have hRcard : R.card = m + 1 := by
        have hbij : R.card = (Finset.range (m + 1)).card := by
          refine Finset.card_nbij (fun w => w.val - m) ?_ ?_ ?_
          · intro w hw
            have hge : m ≤ w.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
            have hc := Nat.sub_add_cancel hge
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by linarith [w.isLt]))
          · intro w₁ hw₁ w₂ hw₂ heq
            have h1 := Nat.sub_add_cancel (Finset.mem_filter.mp hw₁).2
            have h2 := Nat.sub_add_cancel (Finset.mem_filter.mp hw₂).2
            exact Fin.ext (by linarith)
          · intro k hk
            have hk_lt : k < m + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hk)
            refine ⟨⟨m + k, by linarith⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.le_add_right m k⟩), Nat.add_sub_cancel_left m k⟩
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      rw [hRcard] at hle
      exact le_trans (Nat.le_succ m) hle
    · -- Adjacent to all m vertices < m
      have hv_ge : m ≤ v.val := Nat.le_of_not_lt hv
      let L : Finset (Fin (2 * m + 1)) := Finset.univ.filter (fun w => w.val < m)
      have hsub : L ⊆ (unbalancedBipartite m).neighborFinset v := by
        intro w hw
        exact (SimpleGraph.mem_neighborFinset _ v w).mpr (Or.inr ⟨hv_ge, (Finset.mem_filter.mp hw).2⟩)
      have hLcard : L.card = m := by
        have hbij : L.card = (Finset.range m).card := by
          refine Finset.card_nbij (fun w => w.val) ?_ ?_ ?_
          · intro w hw
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2)
          · intro w₁ _ w₂ _ heq; exact Fin.ext heq
          · intro k hk
            have hk_lt : k < m := Finset.mem_range.mp (Finset.mem_coe.mp hk)
            exact ⟨⟨k, by linarith⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩), rfl⟩
        rw [hbij, Finset.card_range]
      have hle := Finset.card_le_card hsub
      rwa [hLcard] at hle
  · rintro ⟨hn, c, hc⟩
    -- Bipartite 2-coloring parity must flip at every step of the cycle, impossible for odd n = 2*m + 1!
    have hcard_eq : Fintype.card (Fin (2 * m + 1)) = 2 * m + 1 := Fintype.card_fin (2 * m + 1)
    let side : Fin (Fintype.card (Fin (2 * m + 1))) → Bool := fun i =>
      if (c i).val < m then true else false
    have hflip : ∀ i : Fin (Fintype.card (Fin (2 * m + 1))),
        side ⟨(i.val + 1) % Fintype.card (Fin (2 * m + 1)), Nat.mod_lt _ (by linarith)⟩ = !(side i) := by
      intro i
      have hadj := hc i
      unfold unbalancedBipartite at hadj
      dsimp only [side]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnot : ¬ (c ⟨(i.val + 1) % Fintype.card (Fin (2 * m + 1)), Nat.mod_lt _ (by linarith)⟩).val < m :=
          not_lt_of_ge h2
        simp only [h1, hnot, ↓reduceIte, Bool.not_true]
      · have hnot : ¬ (c i).val < m := not_lt_of_ge h1
        simp only [hnot, h2, ↓reduceIte, Bool.not_false]
    -- By induction on k ≤ 2*m: side k = if k % 2 = 0 then side 0 else !(side 0)
    have hpar : ∀ k : ℕ, (hk : k < Fintype.card (Fin (2 * m + 1))) →
        side ⟨k, hk⟩ = if k % 2 = 0 then side ⟨0, by linarith⟩ else !(side ⟨0, by linarith⟩) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hr' : r < Fintype.card (Fin (2 * m + 1)) := by linarith
        have hf := hflip ⟨r, hr'⟩
        have hmod : (r + 1) % Fintype.card (Fin (2 * m + 1)) = r + 1 := Nat.mod_eq_of_lt hr
        have hfeq : (⟨(r + 1) % Fintype.card (Fin (2 * m + 1)), Nat.mod_lt _ (by linarith)⟩ :
            Fin (Fintype.card (Fin (2 * m + 1)))) = ⟨r + 1, hr⟩ := Fin.ext hmod
        rw [hfeq, ih hr'] at hf
        rw [hf]
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · have hsucc1 : (r + 1) % 2 = 1 := by rw [Nat.add_mod, h0]
          simp [h0, hsucc1]
        · have hsucc0 : (r + 1) % 2 = 0 := by rw [Nat.add_mod, h1]
          simp [h1, hsucc0]
    -- Apply hpar at k = 2 * m (even!) and hflip at k = 2 * m → 0
    have h2m_lt : 2 * m < Fintype.card (Fin (2 * m + 1)) := by linarith
    have hlast_eq : side ⟨2 * m, h2m_lt⟩ = side ⟨0, by linarith⟩ := by
      have hp := hpar (2 * m) h2m_lt
      have hev : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
      simpa [hev] using hp
    have hwrap := hflip ⟨2 * m, h2m_lt⟩
    have hmod0 : (2 * m + 1) % Fintype.card (Fin (2 * m + 1)) = 0 := by
      rw [hcard_eq, Nat.mod_self]
    have hweq : (⟨(2 * m + 1) % Fintype.card (Fin (2 * m + 1)), Nat.mod_lt _ (by linarith)⟩ :
        Fin (Fintype.card (Fin (2 * m + 1)))) = ⟨0, by linarith⟩ := Fin.ext hmod0
    rw [hweq, hlast_eq] at hwrap
    cases hb : side ⟨0, by linarith⟩ <;> simp at hwrap

end

end ExactFlickerTheorem.Research.PegBoardSprint36
