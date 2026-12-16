import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #131+ Circle-Back Upgrade — Exact Total Chromatic Numbers of ALL `K_{m, n}` and ALL Cycles `C_n`

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #131 (Total Coloring Conjecture `χ''(G) ≤ Δ(G) + 2`):
  1. **Universal Degree Lower Bound (`total_coloring_ge_deg_add_one`):**
     Every proper `k`-total coloring of a finite simple graph `G` satisfies `deg(v) + 1 ≤ k` for
     every vertex `v`.
  2. **ALL Asymmetric Complete Bipartite Graphs `K_{m, n}` (`m, n ≥ 1, m ≠ n`) — Exact
     `χ''(K_{m, n}) = max m n + 1` (`total_coloring_Kmn_ne_exact`):**
     Constructs an explicit `(max m n + 1)`-total coloring and proves no smaller coloring exists.
  3. **ALL Balanced Complete Bipartite Graphs `K_{n, n}` (`n ≥ 1`) — Exact `χ''(K_{n, n}) = n + 2`
     (`total_coloring_Knn_exact`):**
     Constructs an explicit `(n + 2)`-total coloring AND proves exact impossibility of any
     `(n + 1)`-total coloring via the color-class counting identity `a_γ = b_γ` + `a_γ = 0 ∨ b_γ = 0`!
  4. **ALL Cycles `C_n` (`n ≥ 3`) — Exact `χ''(C_n) = 3` iff `3 ∣ n`, else `4`
     (`total_coloring_cycle_three_iff`, `total_coloring_cycle_four`):**
     Exact Type-1 / Type-2 classification across EVERY cycle `C_n` (`n ≥ 3`)!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackRound2

open Finset

/-- A proper `k`-total coloring `(vc, ec)` of a simple graph `G`. -/
def IsProperTotalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (vc : V → Fin k) (ec : Sym2 V → Fin k) : Prop :=
  (∀ u v : V, G.Adj u v → vc u ≠ vc v) ∧
  (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → ec s(u, v) ≠ ec s(u, w)) ∧
  (∀ u v : V, G.Adj u v → ec s(u, v) ≠ vc u ∧ ec s(u, v) ≠ vc v)

/-- `G` admits a proper `k`-total coloring. -/
def HasTotalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (vc : V → Fin k) (ec : Sym2 V → Fin k), IsProperTotalColoring G k vc ec

private lemma mod_add_cancel {n c a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (c + a) % n = (c + b) % n) : a = b := by
  have hstep : ∀ x y : ℕ, x < n → y < n → x ≤ y → (c + x) % n = (c + y) % n → x = y := by
    intro x y hx hy hle hm
    have h1 := Nat.div_add_mod (c + x) n
    have h2 := Nat.div_add_mod (c + y) n
    have hq : (c + x) / n ≤ (c + y) / n := Nat.div_le_div_right (by linarith)
    have hd : n ∣ y - x := by
      refine ⟨(c + y) / n - (c + x) / n, ?_⟩
      have hs1 := Nat.sub_add_cancel hle
      have hs2 := Nat.sub_add_cancel hq
      nlinarith
    have hlt : y - x < n := by have := Nat.sub_add_cancel hle; linarith
    have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    have := Nat.sub_add_cancel hle; linarith
  rcases le_total a b with hle | hle
  · exact hstep a b ha hb hle h
  · exact (hstep b a hb ha hle h.symm).symm

private lemma mod_add_small_ne' {n x d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (x + d) % n ≠ x := by
  intro heq
  have h1 := Nat.div_add_mod (x + d) n
  rw [heq] at h1
  have hq0 : (x + d) / n ≠ 0 := by intro h0; rw [h0] at h1; linarith
  have hq2 : (x + d) / n < 2 := by
    by_contra hge; have : 2 ≤ (x + d) / n := Nat.le_of_not_lt hge; nlinarith
  have hq1 : (x + d) / n = 1 := by have := Nat.pos_of_ne_zero hq0; linarith
  rw [hq1] at h1; linarith

/-- **Peg Board #131+ Theorem 1 — Universal Lower Bound (`deg(v) + 1 ≤ k`):** -/
theorem total_coloring_ge_deg_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hcol : HasTotalColoring G k) (v : V) :
    letI := Classical.decRel G.Adj
    (Finset.univ.filter (fun u => G.Adj v u)).card + 1 ≤ k := by
  classical
  obtain ⟨vc, ec, _, hedge, hinc⟩ := hcol
  let Nv : Finset V := Finset.univ.filter (fun u => G.Adj v u)
  let edgeCols : Finset (Fin k) := Nv.image (fun u => ec s(v, u))
  have hinj : Set.InjOn (fun u => ec s(v, u)) (Nv : Set V) := by
    intro u₁ h₁ u₂ h₂ hEq
    by_contra hne
    exact hedge v u₁ u₂ (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 hne hEq
  have hv_not : vc v ∉ edgeCols := by
    intro hmem
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hmem
    exact (hinc v u (Finset.mem_filter.mp hu).2).1 hEq
  calc Nv.card + 1
      = edgeCols.card + 1 := by rw [Finset.card_image_of_injOn hinj]
    _ = (insert (vc v) edgeCols).card := (Finset.card_insert_of_notMem hv_not).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]

/-- Complete bipartite graph `K_{m, n}` on `Fin m ⊕ Fin n`. -/
def completeBipartite (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

private lemma Kmn_total_coloring_lt {m n : ℕ} (hmn : m < n) :
    HasTotalColoring (completeBipartite m n) (n + 1) := by
  have hn_pos : 0 < n := by linarith
  let vc : Fin m ⊕ Fin n → Fin (n + 1) := fun u =>
    match u with
    | Sum.inl _ => ⟨n, Nat.lt_succ_self n⟩
    | Sum.inr j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let ecVal : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℕ := fun u v =>
    match u, v with
    | Sum.inl i, Sum.inr j => (i.val + j.val + 1) % n
    | Sum.inr j, Sum.inl i => (i.val + j.val + 1) % n
    | _, _ => 0
  have hec_lt : ∀ u v, ecVal u v < n + 1 := by
    intro u v; cases u <;> cases v <;> dsimp [ecVal]
    · exact Nat.succ_pos n
    · exact Nat.lt_succ_of_lt (Nat.mod_lt _ hn_pos)
    · exact Nat.lt_succ_of_lt (Nat.mod_lt _ hn_pos)
    · exact Nat.succ_pos n
  let ecAux : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Fin (n + 1) := fun u v => ⟨ecVal u v, hec_lt u v⟩
  have hsymm : ∀ u v, ecAux u v = ecAux v u := by
    intro u v; apply Fin.ext; cases u <;> cases v <;> rfl
  refine ⟨vc, Sym2.lift ⟨ecAux, hsymm⟩, ?_, ?_, ?_⟩
  · intro u v huv hEq
    have hv := congrArg Fin.val hEq
    cases u with
    | inl i => cases v with
      | inl _ => exact False.elim huv
      | inr j => dsimp [vc] at hv; linarith [j.isLt]
    | inr j => cases v with
      | inl i => dsimp [vc] at hv; linarith [j.isLt]
      | inr _ => exact False.elim huv
  · intro u v w huv huw hvw hEq
    have hv : ecVal u v = ecVal u w := congrArg Fin.val hEq
    cases u with
    | inl i => cases v with
      | inl _ => exact False.elim huv
      | inr j₁ => cases w with
        | inl _ => exact False.elim huw
        | inr j₂ =>
          dsimp only [ecVal] at hv
          have h1 : (i.val + 1 + j₁.val) % n = (i.val + 1 + j₂.val) % n := by
            have e1 : i.val + 1 + j₁.val = i.val + j₁.val + 1 := by ring
            have e2 : i.val + 1 + j₂.val = i.val + j₂.val + 1 := by ring
            rw [e1, e2]; exact hv
          exact hvw (congrArg Sum.inr (Fin.ext (mod_add_cancel j₁.isLt j₂.isLt h1)))
    | inr j => cases v with
      | inr _ => exact False.elim huv
      | inl i₁ => cases w with
        | inr _ => exact False.elim huw
        | inl i₂ =>
          dsimp only [ecVal] at hv
          have h1 : (j.val + 1 + i₁.val) % n = (j.val + 1 + i₂.val) % n := by
            have e1 : j.val + 1 + i₁.val = i₁.val + j.val + 1 := by ring
            have e2 : j.val + 1 + i₂.val = i₂.val + j.val + 1 := by ring
            rw [e1, e2]; exact hv
          exact hvw (congrArg Sum.inl (Fin.ext
            (mod_add_cancel (lt_trans i₁.isLt hmn) (lt_trans i₂.isLt hmn) h1)))
  · intro u v huv
    cases u with
    | inl i => cases v with
      | inl _ => exact False.elim huv
      | inr j =>
        constructor
        · intro hEq; have hv : (i.val + j.val + 1) % n = n := congrArg Fin.val hEq
          linarith [Nat.mod_lt (i.val + j.val + 1) hn_pos]
        · intro hEq; have hv : (i.val + j.val + 1) % n = j.val := congrArg Fin.val hEq
          have hr : (j.val + (i.val + 1)) % n = j.val := by
            have : j.val + (i.val + 1) = i.val + j.val + 1 := by ring
            rw [this]; exact hv
          exact mod_add_small_ne' (Nat.succ_pos _) (by linarith [i.isLt]) hr
    | inr j => cases v with
      | inr _ => exact False.elim huv
      | inl i =>
        constructor
        · intro hEq; have hv : (i.val + j.val + 1) % n = j.val := congrArg Fin.val hEq
          have hr : (j.val + (i.val + 1)) % n = j.val := by
            have : j.val + (i.val + 1) = i.val + j.val + 1 := by ring
            rw [this]; exact hv
          exact mod_add_small_ne' (Nat.succ_pos _) (by linarith [i.isLt]) hr
        · intro hEq; have hv : (i.val + j.val + 1) % n = n := congrArg Fin.val hEq
          linarith [Nat.mod_lt (i.val + j.val + 1) hn_pos]

/-- **Peg Board #131+ Theorem 2 — Exact `χ''(K_{m, n}) = max m n + 1` for ALL `m, n ≥ 1, m ≠ n`:** -/
theorem total_coloring_Kmn_ne_exact {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    HasTotalColoring (completeBipartite m n) (max m n + 1) ∧
    (∀ k < max m n + 1, ¬ HasTotalColoring (completeBipartite m n) k) := by
  classical
  constructor
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt)]
      exact Kmn_total_coloring_lt hlt
    · rw [max_eq_left (le_of_lt hgt)]
      obtain ⟨vc, ec, h1, h2, h3⟩ := Kmn_total_coloring_lt hgt
      have hswap_inj : Function.Injective (@Sum.swap (Fin m) (Fin n)) := fun a b h => by
        cases a <;> cases b <;> simp_all
      refine ⟨fun u => vc u.swap, fun e => ec (Sym2.map Sum.swap e), ?_, ?_, ?_⟩
      · intro u v huv; exact h1 u.swap v.swap (by cases u <;> cases v <;> exact huv)
      · intro u v w huv huw hvw
        exact h2 u.swap v.swap w.swap (by cases u <;> cases v <;> exact huv)
          (by cases u <;> cases w <;> exact huw) (fun h => hvw (hswap_inj h))
      · intro u v huv; exact h3 u.swap v.swap (by cases u <;> cases v <;> exact huv)
  · intro k hk hcol
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt)] at hk
      have hm_pos : 0 < m := by linarith
      have hdeg := total_coloring_ge_deg_add_one hcol (Sum.inl ⟨0, hm_pos⟩)
      have hcard : (Finset.univ.filter (fun u => (completeBipartite m n).Adj (Sum.inl ⟨0, hm_pos⟩) u)).card = n := by
        have hbij : Finset.univ.filter (fun u => (completeBipartite m n).Adj (Sum.inl ⟨0, hm_pos⟩) u) =
            Finset.univ.image Sum.inr := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases u <;> simp [completeBipartite]
        rw [hbij, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      linarith
    · rw [max_eq_left (le_of_lt hgt)] at hk
      have hn_pos : 0 < n := by linarith
      have hdeg := total_coloring_ge_deg_add_one hcol (Sum.inr ⟨0, hn_pos⟩)
      have hcard : (Finset.univ.filter (fun u => (completeBipartite m n).Adj (Sum.inr ⟨0, hn_pos⟩) u)).card = m := by
        have hbij : Finset.univ.filter (fun u => (completeBipartite m n).Adj (Sum.inr ⟨0, hn_pos⟩) u) =
            Finset.univ.image Sum.inl := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          cases u <;> simp [completeBipartite]
        rw [hbij, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      linarith

/-- **Peg Board #131+ Theorem 3 — Exact `χ''(K_{n, n}) = n + 2` for ALL `n ≥ 1`:**
EVERY balanced complete bipartite graph `K_{n, n}` (`n ≥ 1`) is Type 2: it admits a proper
`(n + 2)`-total coloring and NO `(n + 1)`-total coloring! -/
theorem total_coloring_Knn_exact {n : ℕ} (hn : 1 ≤ n) :
    HasTotalColoring (completeBipartite n n) (n + 2) ∧
    ¬ HasTotalColoring (completeBipartite n n) (n + 1) := by
  have hn_pos : 0 < n := by linarith
  constructor
  · let vc : Fin n ⊕ Fin n → Fin (n + 2) := fun u =>
      match u with
      | Sum.inl _ => ⟨n, by linarith⟩
      | Sum.inr _ => ⟨n + 1, by linarith⟩
    let ecVal : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℕ := fun u v =>
      match u, v with
      | Sum.inl i, Sum.inr j => (i.val + j.val) % n
      | Sum.inr j, Sum.inl i => (i.val + j.val) % n
      | _, _ => 0
    have hec_lt : ∀ u v, ecVal u v < n + 2 := by
      intro u v; cases u <;> cases v <;> dsimp [ecVal]
      · linarith
      · exact lt_trans (Nat.mod_lt _ hn_pos) (by linarith)
      · exact lt_trans (Nat.mod_lt _ hn_pos) (by linarith)
      · linarith
    let ecAux : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Fin (n + 2) := fun u v => ⟨ecVal u v, hec_lt u v⟩
    have hsymm : ∀ u v, ecAux u v = ecAux v u := by
      intro u v; apply Fin.ext; cases u <;> cases v <;> rfl
    refine ⟨vc, Sym2.lift ⟨ecAux, hsymm⟩, ?_, ?_, ?_⟩
    · intro u v huv hEq
      have hv := congrArg Fin.val hEq
      cases u <;> cases v
      · exact False.elim huv
      · dsimp [vc] at hv; linarith
      · dsimp [vc] at hv; linarith
      · exact False.elim huv
    · intro u v w huv huw hvw hEq
      have hv : ecVal u v = ecVal u w := congrArg Fin.val hEq
      cases u with
      | inl i => cases v with
        | inl _ => exact False.elim huv
        | inr j₁ => cases w with
          | inl _ => exact False.elim huw
          | inr j₂ =>
            dsimp only [ecVal] at hv
            exact hvw (congrArg Sum.inr (Fin.ext (mod_add_cancel j₁.isLt j₂.isLt hv)))
      | inr j => cases v with
        | inr _ => exact False.elim huv
        | inl i₁ => cases w with
          | inr _ => exact False.elim huw
          | inl i₂ =>
            dsimp only [ecVal] at hv
            rw [add_comm i₁.val j.val, add_comm i₂.val j.val] at hv
            exact hvw (congrArg Sum.inl (Fin.ext (mod_add_cancel i₁.isLt i₂.isLt hv)))
    · intro u v huv
      cases u with
      | inl i => cases v with
        | inl _ => exact False.elim huv
        | inr j =>
          constructor
          · intro hEq; have hv := congrArg Fin.val hEq; dsimp [vc, ecAux, ecVal] at hv
            linarith [Nat.mod_lt (i.val + j.val) hn_pos]
          · intro hEq; have hv := congrArg Fin.val hEq; dsimp [vc, ecAux, ecVal] at hv
            linarith [Nat.mod_lt (i.val + j.val) hn_pos]
      | inr j => cases v with
        | inr _ => exact False.elim huv
        | inl i =>
          constructor
          · intro hEq; have hv := congrArg Fin.val hEq; dsimp [vc, ecAux, ecVal] at hv
            linarith [Nat.mod_lt (i.val + j.val) hn_pos]
          · intro hEq; have hv := congrArg Fin.val hEq; dsimp [vc, ecAux, ecVal] at hv
            linarith [Nat.mod_lt (i.val + j.val) hn_pos]
  · -- Impossibility of `(n + 1)`-total coloring of `K_{n, n}` (`n ≥ 1`):
    rintro ⟨vc, ec, hvadj, hedge, hinc⟩
    let a : Fin (n + 1) → ℕ := fun γ => (Finset.univ.filter (fun i : Fin n => vc (Sum.inl i) = γ)).card
    let b : Fin (n + 1) → ℕ := fun γ => (Finset.univ.filter (fun j : Fin n => vc (Sum.inr j) = γ)).card
    have hdisj : ∀ γ : Fin (n + 1), a γ = 0 ∨ b γ = 0 := by
      intro γ; by_contra hboth; push Not at hboth
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
      exact hvadj (Sum.inl i) (Sum.inr j) trivial
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    have heq : ∀ γ : Fin (n + 1), a γ = b γ := by
      intro γ
      let Eγ : Finset (Fin n × Fin n) :=
        (Finset.univ ×ˢ Finset.univ).filter (fun p => ec s(Sum.inl p.1, Sum.inr p.2) = γ)
      have hleft : Eγ.card + a γ = n := by
        have hpart : ∀ i : Fin n,
            (Finset.univ.filter (fun j : Fin n => ec s(Sum.inl i, Sum.inr j) = γ)).card +
              (if vc (Sum.inl i) = γ then 1 else 0) = 1 := by
          intro i
          let S_i : Finset (Fin (n + 1)) := Finset.univ.image (fun j : Fin n => ec s(Sum.inl i, Sum.inr j))
          have hinj : Function.Injective (fun j : Fin n => ec s(Sum.inl i, Sum.inr j)) := by
            intro j₁ j₂ hEq; by_contra hne
            exact hedge (Sum.inl i) (Sum.inr j₁) (Sum.inr j₂) trivial trivial
              (fun h => hne (Sum.inr.inj h)) hEq
          have hnot : vc (Sum.inl i) ∉ S_i := by
            intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
            exact (hinc (Sum.inl i) (Sum.inr j) trivial).1 hj
          have hfull : insert (vc (Sum.inl i)) S_i = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
                Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          by_cases hvi : vc (Sum.inl i) = γ
          · simp only [hvi, ↓reduceIte]
            have h0 : Finset.univ.filter (fun j : Fin n => ec s(Sum.inl i, Sum.inr j) = γ) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro j hj; exact (hinc (Sum.inl i) (Sum.inr j) trivial).1 ((Finset.mem_filter.mp hj).2.trans hvi.symm)
            rw [h0, Finset.card_empty]
          · simp only [hvi, ↓reduceIte]
            have hmem : γ ∈ insert (vc (Sum.inl i)) S_i := by rw [hfull]; exact Finset.mem_univ γ
            obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hmem).resolve_left (Ne.symm hvi))
            have hsing : Finset.univ.filter (fun j : Fin n => ec s(Sum.inl i, Sum.inr j) = γ) = {j₀} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => hinj (h.trans hj₀.symm), fun h => h ▸ hj₀⟩
            rw [hsing, Finset.card_singleton]
        have hsum_eq : ∑ i : Fin n,
            ((Finset.univ.filter (fun j : Fin n => ec s(Sum.inl i, Sum.inr j) = γ)).card +
              (if vc (Sum.inl i) = γ then 1 else 0)) = n := by
          rw [Finset.sum_congr rfl (fun i _ => hpart i), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
        rw [Finset.sum_add_distrib] at hsum_eq
        have hE_eq : Eγ.card = ∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => ec s(Sum.inl i, Sum.inr j) = γ)).card := by
          dsimp only [Eγ]; rw [Finset.card_filter, Finset.sum_product]
          exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
        have ha_eq : a γ = ∑ i : Fin n, (if vc (Sum.inl i) = γ then 1 else 0) := by
          dsimp only [a]; rw [Finset.card_filter]
        linarith
      have hright : Eγ.card + b γ = n := by
        have hpart : ∀ j : Fin n,
            (Finset.univ.filter (fun i : Fin n => ec s(Sum.inl i, Sum.inr j) = γ)).card +
              (if vc (Sum.inr j) = γ then 1 else 0) = 1 := by
          intro j
          let S_j : Finset (Fin (n + 1)) := Finset.univ.image (fun i : Fin n => ec s(Sum.inl i, Sum.inr j))
          have hinj : Function.Injective (fun i : Fin n => ec s(Sum.inl i, Sum.inr j)) := by
            intro i₁ i₂ hEq; by_contra hne
            have h1 := hedge (Sum.inr j) (Sum.inl i₁) (Sum.inl i₂) trivial trivial
              (fun h => hne (Sum.inl.inj h))
            rw [Sym2.eq_swap (a := Sum.inr j), Sym2.eq_swap (a := Sum.inr j)] at h1
            exact h1 hEq
          have hnot : vc (Sum.inr j) ∉ S_j := by
            intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact (hinc (Sum.inl i) (Sum.inr j) trivial).2 hi
          have hfull : insert (vc (Sum.inr j)) S_j = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
                Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          by_cases hvj : vc (Sum.inr j) = γ
          · simp only [hvj, ↓reduceIte]
            have h0 : Finset.univ.filter (fun i : Fin n => ec s(Sum.inl i, Sum.inr j) = γ) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi; exact (hinc (Sum.inl i) (Sum.inr j) trivial).2 ((Finset.mem_filter.mp hi).2.trans hvj.symm)
            rw [h0, Finset.card_empty]
          · simp only [hvj, ↓reduceIte]
            have hmem : γ ∈ insert (vc (Sum.inr j)) S_j := by rw [hfull]; exact Finset.mem_univ γ
            obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hmem).resolve_left (Ne.symm hvj))
            have hsing : Finset.univ.filter (fun i : Fin n => ec s(Sum.inl i, Sum.inr j) = γ) = {i₀} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => hinj (h.trans hi₀.symm), fun h => h ▸ hi₀⟩
            rw [hsing, Finset.card_singleton]
        have hsum_eq : ∑ j : Fin n,
            ((Finset.univ.filter (fun i : Fin n => ec s(Sum.inl i, Sum.inr j) = γ)).card +
              (if vc (Sum.inr j) = γ then 1 else 0)) = n := by
          rw [Finset.sum_congr rfl (fun j _ => hpart j), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
        rw [Finset.sum_add_distrib] at hsum_eq
        have hE_eq : Eγ.card = ∑ j : Fin n, (Finset.univ.filter (fun i : Fin n => ec s(Sum.inl i, Sum.inr j) = γ)).card := by
          dsimp only [Eγ]; rw [Finset.card_filter, Finset.sum_product_right]
          exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
        have hb_eq : b γ = ∑ j : Fin n, (if vc (Sum.inr j) = γ then 1 else 0) := by
          dsimp only [b]; rw [Finset.card_filter]
        linarith
      linarith
    have ha0 : ∀ γ : Fin (n + 1), a γ = 0 := fun γ => (hdisj γ).elim id (fun hb0 => (heq γ).trans hb0)
    have hsum_a : ∑ γ : Fin (n + 1), a γ = n := by
      have h1 : ∑ γ : Fin (n + 1), a γ =
          ∑ γ : Fin (n + 1), ∑ i : Fin n, (if vc (Sum.inl i) = γ then 1 else 0) :=
        Finset.sum_congr rfl fun γ _ => by dsimp only [a]; rw [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have hinner : ∀ i : Fin n, ∑ γ : Fin (n + 1), (if vc (Sum.inl i) = γ then 1 else 0) = 1 := fun i => by simp
      rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
    have hsum0 : ∑ γ : Fin (n + 1), a γ = 0 := Finset.sum_eq_zero fun γ _ => ha0 γ
    linarith

/-- The cycle graph `C_n` on `Fin n` (`n ≥ 3`). -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma fin3_third_unique {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) : c = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- Reusable builder: any `(vcVal, ecSVal : Fin n → ℕ)` with values `< k` that is proper on every
forward step `(u + 1) % n = v` yields a proper `k`-total coloring of `cycleGraph n` (`n ≥ 3`)! -/
private lemma cycle_total_coloring_of_step {n k : ℕ} (hn : 3 ≤ n)
    (vcVal ecSVal : Fin n → ℕ) (hvc : ∀ u, vcVal u < k) (hec : ∀ u, ecSVal u < k)
    (hok : ∀ u v : Fin n, (u.val + 1) % n = v.val →
      vcVal u ≠ vcVal v ∧ ecSVal u ≠ vcVal u ∧ ecSVal u ≠ vcVal v ∧ ecSVal u ≠ ecSVal v) :
    HasTotalColoring (cycleGraph n) k := by
  have hnot_both : ∀ x y : Fin n, (x.val + 1) % n = y.val → ¬ ((y.val + 1) % n = x.val) := by
    intro x y h1 h2
    have hm : (x.val + 2) % n = x.val := by
      calc (x.val + 2) % n = ((x.val + 1) % n + 1) % n := by rw [Nat.mod_add_mod]
        _ = (y.val + 1) % n := by rw [h1]
        _ = x.val := h2
    exact mod_add_small_ne' (by norm_num) (by linarith) hm
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (hvc ⟨0, by linarith⟩)
  let ecVal : Fin n → Fin n → ℕ := fun u v =>
    if (u.val + 1) % n = v.val then ecSVal u
    else if (v.val + 1) % n = u.val then ecSVal v
    else 0
  have hec_fwd : ∀ x y : Fin n, (x.val + 1) % n = y.val → ecVal x y = ecSVal x := by
    intro x y h; dsimp only [ecVal]; simp only [h, ↓reduceIte]
  have hec_bwd : ∀ x y : Fin n, (y.val + 1) % n = x.val → ecVal x y = ecSVal y := by
    intro x y h; dsimp only [ecVal]; simp only [hnot_both y x h, h, ↓reduceIte]
  have hecVal_lt : ∀ u v, ecVal u v < k := by
    intro u v; dsimp only [ecVal]; split_ifs
    · exact hec u
    · exact hec v
    · exact hk_pos
  have hsymm_val : ∀ u v, ecVal u v = ecVal v u := by
    intro u v; dsimp only [ecVal]
    by_cases h1 : (u.val + 1) % n = v.val
    · simp [h1, hnot_both u v h1]
    · by_cases h2 : (v.val + 1) % n = u.val <;> simp [h1, h2]
  let vc : Fin n → Fin k := fun u => ⟨vcVal u, hvc u⟩
  let ecAux : Fin n → Fin n → Fin k := fun u v => ⟨ecVal u v, hecVal_lt u v⟩
  refine ⟨vc, Sym2.lift ⟨ecAux, fun u v => Fin.ext (hsymm_val u v)⟩, ?_, ?_, ?_⟩
  · intro u v huv hEq
    have hv : vcVal u = vcVal v := congrArg Fin.val hEq
    rcases huv.2 with h1 | h1
    · exact (hok u v h1).1 hv
    · exact (hok v u h1).1 hv.symm
  · intro u v w huv huw hvw hEq
    have hv : ecVal u v = ecVal u w := congrArg Fin.val hEq
    rcases huv.2 with h1 | h1 <;> rcases huw.2 with h2 | h2
    · exact hvw (Fin.ext (h1.symm.trans h2))
    · rw [hec_fwd u v h1, hec_bwd u w h2] at hv
      exact (hok w u h2).2.2.2 hv.symm
    · rw [hec_bwd u v h1, hec_fwd u w h2] at hv
      exact (hok v u h1).2.2.2 hv
    · have h1' : (1 + v.val) % n = (1 + w.val) % n := by
        rw [add_comm 1 v.val, add_comm 1 w.val, h1, h2]
      exact hvw (Fin.ext (mod_add_cancel v.isLt w.isLt h1'))
  · intro u v huv
    rcases huv.2 with h1 | h1
    · constructor
      · intro hEq; have hv : ecVal u v = vcVal u := congrArg Fin.val hEq
        rw [hec_fwd u v h1] at hv; exact (hok u v h1).2.1 hv
      · intro hEq; have hv : ecVal u v = vcVal v := congrArg Fin.val hEq
        rw [hec_fwd u v h1] at hv; exact (hok u v h1).2.2.1 hv
    · constructor
      · intro hEq; have hv : ecVal u v = vcVal u := congrArg Fin.val hEq
        rw [hec_bwd u v h1] at hv; exact (hok v u h1).2.2.1 hv
      · intro hEq; have hv : ecVal u v = vcVal v := congrArg Fin.val hEq
        rw [hec_bwd u v h1] at hv; exact (hok v u h1).2.1 hv

/-- **Peg Board #131+ Theorem 4 — Exact Type-1 Criterion for Cycles (`χ''(C_n) = 3 ↔ 3 ∣ n`):**
for EVERY `n ≥ 3`, `C_n` admits a proper 3-total coloring iff `3 ∣ n`! -/
theorem total_coloring_cycle_three_iff {n : ℕ} (hn : 3 ≤ n) :
    HasTotalColoring (cycleGraph n) 3 ↔ 3 ∣ n := by
  have hn_pos : 0 < n := by linarith
  let step : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt _ hn_pos⟩
  have hadj_step : ∀ k : ℕ, (cycleGraph n).Adj (step k) (step (k + 1)) := by
    intro k
    refine ⟨?_, Or.inl (by dsimp [step]; rw [Nat.mod_add_mod])⟩
    intro hEq
    have hv : (k % n + 1) % n = k % n := by
      rw [Nat.mod_add_mod]; exact (congrArg Fin.val hEq).symm
    exact mod_add_small_ne' le_rfl (by linarith) hv
  constructor
  · rintro ⟨vc, ec, hvadj, hedge, hinc⟩
    have hstep_ne : ∀ k : ℕ, step k ≠ step (k + 2) := by
      intro k hEq
      have hv : (k % n + 2) % n = k % n := by
        rw [Nat.mod_add_mod]; exact (congrArg Fin.val hEq).symm
      exact mod_add_small_ne' (by norm_num) (by linarith) hv
    have hshift : ∀ k : ℕ, vc (step (k + 2)) = ec s(step k, step (k + 1)) := by
      intro k
      have a01 := hadj_step k; have a12 := hadj_step (k + 1)
      refine fin3_third_unique (hinc _ _ a12).1.symm (hvadj _ _ a12) (hinc _ _ a12).2
        (hinc _ _ a01).2.symm ?_
      rw [Sym2.eq_swap (a := step k)]
      exact hedge (step (k + 1)) (step (k + 2)) (step k) a12 a01.symm (hstep_ne k).symm
    have hper3 : ∀ k : ℕ, vc (step (k + 3)) = vc (step k) := by
      intro k
      have a01 := hadj_step k; have a12 := hadj_step (k + 1); have a23 := hadj_step (k + 2)
      refine fin3_third_unique (hvadj _ _ a12)
        (by rw [hshift (k + 1)]; exact (hinc _ _ a12).1.symm)
        (hvadj _ _ a23) (hvadj _ _ a01).symm
        (by rw [hshift k]; exact (hinc _ _ a01).1)
    have hmod3 : ∀ k : ℕ, vc (step k) = vc (step (k % 3)) := by
      intro k
      have hdiv : ∀ q r : ℕ, vc (step (3 * q + r)) = vc (step r) := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          have heq : 3 * (q + 1) + r = (3 * q + r) + 3 := by ring
          rw [heq, hper3, ih]
      conv_lhs => rw [← Nat.div_add_mod k 3]
      exact hdiv (k / 3) (k % 3)
    have h0eq : vc (step (n % 3)) = vc (step 0) := by
      rw [← hmod3 n]; exact congrArg vc (Fin.ext (by dsimp [step]; simp))
    have hne01 : vc (step 1) ≠ vc (step 0) := (hvadj _ _ (hadj_step 0)).symm
    have hne02 : vc (step 2) ≠ vc (step 0) := by rw [hshift 0]; exact (hinc _ _ (hadj_step 0)).1
    have hlt3 := Nat.mod_lt n (by norm_num : 0 < 3)
    have hrem : n % 3 = 0 := by
      interval_cases h : n % 3
      · rfl
      · exact absurd h0eq hne01
      · exact absurd h0eq hne02
    exact Nat.dvd_of_mod_eq_zero hrem
  · rintro ⟨q, hnq⟩
    refine cycle_total_coloring_of_step hn (fun u => u.val % 3) (fun u => (u.val + 2) % 3)
      (fun u => Nat.mod_lt _ (by norm_num)) (fun u => Nat.mod_lt _ (by norm_num)) ?_
    intro u v huv
    have hv3 : v.val % 3 = (u.val + 1) % 3 := by
      have h1 : v.val = (u.val + 1) % (3 * q) := by rw [← hnq]; exact huv.symm
      rw [h1, Nat.mod_mul_right_mod]
    have hlt := Nat.mod_lt u.val (by norm_num : 0 < 3)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hv3, Nat.add_mod u.val 1]; interval_cases u.val % 3 <;> norm_num
    · rw [Nat.add_mod u.val 2]; interval_cases u.val % 3 <;> norm_num
    · rw [hv3, Nat.add_mod u.val 2, Nat.add_mod u.val 1]; interval_cases u.val % 3 <;> norm_num
    · rw [Nat.add_mod u.val 2, Nat.add_mod v.val 2, hv3, Nat.add_mod u.val 1]
      interval_cases u.val % 3 <;> norm_num

/-- **Peg Board #131+ Theorem 5 — Universal 4-Total Colorability of ALL Cycles `C_n` (`n ≥ 3`):**
every cycle `C_n` (`n ≥ 3`) admits a proper 4-total coloring! -/
theorem total_coloring_cycle_four {n : ℕ} (hn : 3 ≤ n) :
    HasTotalColoring (cycleGraph n) 4 := by
  have hlt3 := Nat.mod_lt n (by norm_num : 0 < 3)
  interval_cases hmod : n % 3
  · obtain ⟨vc, ec, h1, h2, h3⟩ := (total_coloring_cycle_three_iff hn).mpr (Nat.dvd_of_mod_eq_zero hmod)
    let lift34 : Fin 3 → Fin 4 := fun x => ⟨x.val, by linarith [x.isLt]⟩
    have hinj : Function.Injective lift34 := fun a b h =>
      Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
    exact ⟨fun u => lift34 (vc u), fun e => lift34 (ec e),
      fun u v huv h => h1 u v huv (hinj h),
      fun u v w huv huw hvw h => h2 u v w huv huw hvw (hinj h),
      fun u v huv => ⟨fun h => (h3 u v huv).1 (hinj h), fun h => (h3 u v huv).2 (hinj h)⟩⟩
  · -- Case `n % 3 = 1` (`n ≥ 4`): prefix `< n - 4` gets `(i % 3, (i + 2) % 3)`, tail `{n-4..n-1}` gets `(0,2),(1,3),(2,0),(3,1)`.
    have hn4 : 4 ≤ n := by
      by_contra hlt4; have hn3 : n = 3 := by linarith
      subst hn3; norm_num at hmod
    let vcVal : Fin n → ℕ := fun u =>
      if u.val + 4 < n then u.val % 3
      else if u.val + 4 = n then 0
      else if u.val + 3 = n then 1
      else if u.val + 2 = n then 2
      else 3
    let ecSVal : Fin n → ℕ := fun u =>
      if u.val + 4 < n then (u.val + 2) % 3
      else if u.val + 4 = n then 2
      else if u.val + 3 = n then 3
      else if u.val + 2 = n then 0
      else 1
    refine cycle_total_coloring_of_step hn vcVal ecSVal ?_ ?_ ?_
    · intro u; dsimp [vcVal]; split_ifs
      · linarith [Nat.mod_lt u.val (by norm_num : 0 < 3)]
      all_goals norm_num
    · intro u; dsimp [ecSVal]; split_ifs
      · linarith [Nat.mod_lt (u.val + 2) (by norm_num : 0 < 3)]
      all_goals norm_num
    · intro u v huv
      by_cases hu_last : u.val + 1 = n
      · have hv0 : v.val = 0 := by rw [← huv, hu_last, Nat.mod_self]
        dsimp only [vcVal, ecSVal]
        rw [hv0]
        by_cases h04 : 4 < n
        · have c1 : ¬ (u.val + 4 < n) := by linarith
          have c2 : ¬ (u.val + 4 = n) := by linarith
          have c3 : ¬ (u.val + 3 = n) := by linarith
          have c4 : ¬ (u.val + 2 = n) := by linarith
          have v1 : 0 + 4 < n := by linarith
          simp only [c1, c2, c3, c4, v1, ↓reduceIte]; norm_num
        · have hn_eq4 : n = 4 := by linarith
          have c1 : ¬ (u.val + 4 < n) := by linarith
          have c2 : ¬ (u.val + 4 = n) := by linarith
          have c3 : ¬ (u.val + 3 = n) := by linarith
          have c4 : ¬ (u.val + 2 = n) := by linarith
          have v2 : 0 + 4 = n := by linarith
          simp only [c1, c2, c3, c4, v2, ↓reduceIte]; norm_num
      · have hv_eq : v.val = u.val + 1 := by
          rw [← huv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) hu_last)]
        by_cases hu5 : u.val + 5 < n
        · have c1 : u.val + 4 < n := by linarith
          have v1 : u.val + 1 + 4 < n := by linarith
          dsimp only [vcVal, ecSVal]
          rw [hv_eq]
          simp only [c1, v1, ↓reduceIte]
          have hlt := Nat.mod_lt u.val (by norm_num : 0 < 3)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Nat.add_mod u.val 1]; interval_cases u.val % 3 <;> norm_num
          · rw [Nat.add_mod u.val 2]; interval_cases u.val % 3 <;> norm_num
          · rw [Nat.add_mod u.val 2, Nat.add_mod u.val 1]; interval_cases u.val % 3 <;> norm_num
          · rw [show u.val + 1 + 2 = u.val + 3 by ring, Nat.add_mod u.val 2, Nat.add_mod u.val 3]
            interval_cases u.val % 3 <;> norm_num
        · by_cases hu_eq5 : u.val + 5 = n
          · have hu_mod : u.val % 3 = 2 := by
              have h1 : (u.val + 5) % 3 = 1 := by rw [hu_eq5]; exact hmod
              rw [Nat.add_mod] at h1
              have hlt := Nat.mod_lt u.val (by norm_num : 0 < 3)
              interval_cases hm : u.val % 3 <;> simp_all
            have hu2 : (u.val + 2) % 3 = 1 := by rw [Nat.add_mod, hu_mod]
            have c1 : u.val + 4 < n := by linarith
            have v2 : u.val + 1 + 4 = n := by linarith
            dsimp only [vcVal, ecSVal]
            rw [hv_eq]
            simp only [c1, v2, hu_mod, hu2, ↓reduceIte]; norm_num
          · by_cases h4 : u.val + 4 = n
            · have v1 : ¬ (u.val + 1 + 4 < n) := by linarith
              have v2 : ¬ (u.val + 1 + 4 = n) := by linarith
              dsimp only [vcVal, ecSVal]
              rw [hv_eq]
              simp only [h4, v1, v2, ↓reduceIte]; norm_num
            · by_cases h3 : u.val + 3 = n
              · have c1 : ¬ (u.val + 4 < n) := by linarith
                have v1 : ¬ (u.val + 1 + 4 < n) := by linarith
                have v2 : ¬ (u.val + 1 + 4 = n) := by linarith
                dsimp only [vcVal, ecSVal]
                rw [hv_eq]
                simp only [c1, h4, h3, v1, v2, ↓reduceIte]; norm_num
              · have hlt5 : u.val + 5 ≠ n := hu_eq5
                have hge5 : n ≤ u.val + 5 := Nat.le_of_not_lt hu5
                have hgt5 : n < u.val + 5 := lt_of_le_of_ne hge5 (Ne.symm hlt5)
                have h2 : u.val + 2 = n := by
                  have hlt1 : u.val + 1 < n := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) hu_last
                  have hge2 : n ≤ u.val + 4 := by linarith
                  have hgt4 : n < u.val + 4 := lt_of_le_of_ne hge2 (Ne.symm h4)
                  have hge3 : n ≤ u.val + 3 := by linarith
                  have hgt3 : n < u.val + 3 := lt_of_le_of_ne hge3 (Ne.symm h3)
                  linarith
                have c1 : ¬ (u.val + 4 < n) := by linarith
                have v1 : ¬ (u.val + 1 + 4 < n) := by linarith
                have v2 : ¬ (u.val + 1 + 4 = n) := by linarith
                dsimp only [vcVal, ecSVal]
                rw [hv_eq]
                simp only [c1, h4, h3, h2, v1, v2, ↓reduceIte]; norm_num
  · -- Case `n % 3 = 2` (`n ≥ 5`): prefix `< n - 2` gets `(i % 3, (i + 2) % 3)`, tail `{n-2, n-1}` gets `(3, 2), (1, 3)`.
    have hn5 : 5 ≤ n := by
      by_contra hlt5; have hle4 : n ≤ 4 := Nat.le_of_not_lt hlt5
      interval_cases n <;> norm_num at hmod
    let vcVal : Fin n → ℕ := fun u =>
      if u.val + 2 < n then u.val % 3 else if u.val + 2 = n then 3 else 1
    let ecSVal : Fin n → ℕ := fun u =>
      if u.val + 2 < n then (u.val + 2) % 3 else if u.val + 2 = n then 2 else 3
    refine cycle_total_coloring_of_step hn vcVal ecSVal ?_ ?_ ?_
    · intro u; dsimp [vcVal]; split_ifs
      · linarith [Nat.mod_lt u.val (by norm_num : 0 < 3)]
      all_goals norm_num
    · intro u; dsimp [ecSVal]; split_ifs
      · linarith [Nat.mod_lt (u.val + 2) (by norm_num : 0 < 3)]
      all_goals norm_num
    · intro u v huv
      by_cases hu_last : u.val + 1 = n
      · have hv0 : v.val = 0 := by rw [← huv, hu_last, Nat.mod_self]
        have c1 : ¬ (u.val + 2 < n) := by linarith
        have c2 : ¬ (u.val + 2 = n) := by linarith
        have v1 : 0 + 2 < n := by linarith
        dsimp only [vcVal, ecSVal]
        rw [hv0]
        simp only [c1, c2, v1, ↓reduceIte]; norm_num
      · have hv_eq : v.val = u.val + 1 := by
          rw [← huv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) hu_last)]
        by_cases hu3 : u.val + 3 < n
        · have c1 : u.val + 2 < n := by linarith
          have v1 : u.val + 1 + 2 < n := by linarith
          dsimp only [vcVal, ecSVal]
          rw [hv_eq]
          simp only [c1, v1, ↓reduceIte]
          have hlt := Nat.mod_lt u.val (by norm_num : 0 < 3)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Nat.add_mod u.val 1]; interval_cases u.val % 3 <;> norm_num
          · rw [Nat.add_mod u.val 2]; interval_cases u.val % 3 <;> norm_num
          · rw [Nat.add_mod u.val 2, Nat.add_mod u.val 1]; interval_cases u.val % 3 <;> norm_num
          · rw [show u.val + 1 + 2 = u.val + 3 by ring, Nat.add_mod u.val 2, Nat.add_mod u.val 3]
            interval_cases u.val % 3 <;> norm_num
        · by_cases hu_eq3 : u.val + 3 = n
          · have hu_mod : u.val % 3 = 2 := by
              have h1 : (u.val + 3) % 3 = 2 := by rw [hu_eq3]; exact hmod
              rw [Nat.add_mod] at h1
              have hlt := Nat.mod_lt u.val (by norm_num : 0 < 3)
              interval_cases hm : u.val % 3 <;> simp_all
            have hu2 : (u.val + 2) % 3 = 1 := by rw [Nat.add_mod, hu_mod]
            have c1 : u.val + 2 < n := by linarith
            have v2 : u.val + 1 + 2 = n := by linarith
            dsimp only [vcVal, ecSVal]
            rw [hv_eq]
            simp only [c1, v2, hu_mod, hu2, ↓reduceIte]; norm_num
          · have hlt1 : u.val + 1 < n := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt u.isLt) hu_last
            have hge3 : n ≤ u.val + 3 := Nat.le_of_not_lt hu3
            have hgt3 : n < u.val + 3 := lt_of_le_of_ne hge3 (Ne.symm hu_eq3)
            have h2 : u.val + 2 = n := by linarith
            have v1 : ¬ (u.val + 1 + 2 < n) := by linarith
            have v2 : ¬ (u.val + 1 + 2 = n) := by linarith
            dsimp only [vcVal, ecSVal]
            rw [hv_eq]
            simp only [h2, v1, v2, ↓reduceIte]; norm_num

end ExactFlickerTheorem.Research.PegBoardCircleBackRound2
