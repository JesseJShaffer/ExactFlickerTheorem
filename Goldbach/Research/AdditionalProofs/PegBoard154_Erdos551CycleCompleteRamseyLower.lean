import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Peg Board #154 — Erdős Problem #551 (`R(C_k, K_n) ≥ (k - 1)(n - 1) + 1`, Bondy–Erdős 1973)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room formalization of
the Bondy–Erdős / Chvátal–Harary cycle-complete Ramsey lower bound (`FormalConjectures/ErdosProblems/551.lean`):
  1. **Explicit Extremal Graph (`bondyErdosGraph k n`):**
     Disjoint union of `n - 1` cliques `K_{k - 1}` on `Fin (n - 1) × Fin (k - 1)`, having exact
     vertex count `(n - 1) * (k - 1)`.
  2. **Zero `C_k` Subgraph (`bondyErdosGraph_no_cycle`):**
     Every injective cycle of length `k ≥ 3` stays inside one connected clique block of size
     `k - 1`, contradicting pigeonhole!
  3. **Zero `n`-Independent Set (`bondyErdosGraph_no_indep`):**
     Any `n` vertices must place two vertices in the same block of `Fin (n - 1)`, which are
     adjacent!
  4. **Exact Base Case `R(C_k, K_2) = k` (`ramsey_cycle_K2_exact`):**
     Every graph on `k ≥ 3` vertices either has a `C_k` (when complete) or a `2`-independent set!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint30

open Finset

/-- A graph `G` contains an injective `k`-cycle if there is an injective map `f : Fin k → V`
with `G.Adj (f i) (f ((i + 1) % k))` for every `i : Fin k`. -/
def HasInjectiveCycle {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧
    ∀ (i : Fin k) (hk : 0 < k), G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)

/-- A graph `G` contains an independent set of size `n` if there is an injective map
`g : Fin n → V` whose image has no edges. -/
def HasIndepOfSize {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ g : Fin n → V, Function.Injective g ∧ ∀ i j : Fin n, ¬ G.Adj (g i) (g j)

/-- Bondy–Erdős extremal graph `(n - 1) K_{k - 1}` on `Fin (n - 1) × Fin (k - 1)`:
two vertices are adjacent iff they lie in the same block and have distinct indices. -/
def bondyErdosGraph (k n : ℕ) : SimpleGraph (Fin (n - 1) × Fin (k - 1)) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

/-- Exact vertex count of `bondyErdosGraph k n`: `(k - 1) * (n - 1)`. -/
theorem bondyErdosGraph_card (k n : ℕ) :
    Fintype.card (Fin (n - 1) × Fin (k - 1)) = (k - 1) * (n - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- **No `k`-Cycle Theorem:**
for every `k ≥ 3` and `n : ℕ`, `bondyErdosGraph k n` contains NO injective `k`-cycle! -/
theorem bondyErdosGraph_no_cycle {k n : ℕ} (hk : 3 ≤ k) :
    ¬ HasInjectiveCycle (bondyErdosGraph k n) k := by
  rintro ⟨f, hinj, hadj⟩
  have hk_pos : 0 < k := by linarith
  -- Every vertex on the cycle stays in the same block `(f ⟨0, hk_pos⟩).1`!
  have hsame : ∀ t (ht : t < k), (f ⟨t, ht⟩).1 = (f ⟨0, hk_pos⟩).1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht_lt : t < k := Nat.lt_of_succ_lt ht
      have hstep := (hadj ⟨t, ht_lt⟩ hk_pos).1
      have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt ht
      have hfin : (⟨(t + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨t + 1, ht⟩ := Fin.ext hmod
      rw [hfin] at hstep
      exact hstep.symm.trans (ih ht_lt)
  -- Therefore the second coordinate `i ↦ (f i).2` is an injective map `Fin k → Fin (k - 1)`!
  have hproj_inj : Function.Injective (fun i : Fin k => (f i).2) := by
    intro i j hij
    apply hinj
    apply Prod.ext
    · exact (hsame i.val i.isLt).trans (hsame j.val j.isLt).symm
    · exact hij
  have hcard_le : Fintype.card (Fin k) ≤ Fintype.card (Fin (k - 1)) :=
    Fintype.card_le_of_injective _ hproj_inj
  rw [Fintype.card_fin, Fintype.card_fin] at hcard_le
  have := Nat.sub_add_cancel (show 1 ≤ k by linarith)
  linarith

/-- **No `n`-Independent Set Theorem:**
for every `k : ℕ` and `n ≥ 1`, `bondyErdosGraph k n` contains NO independent set of size `n`! -/
theorem bondyErdosGraph_no_indep {k n : ℕ} (hn : 1 ≤ n) :
    ¬ HasIndepOfSize (bondyErdosGraph k n) n := by
  rintro ⟨g, hinj, hind⟩
  have hnot_inj : ¬ Function.Injective (fun i : Fin n => (g i).1) := by
    intro hfst
    have hle := Fintype.card_le_of_injective _ hfst
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    have := Nat.sub_add_cancel hn
    linarith
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hfst_eq, hij_ne⟩ := hnot_inj
  have hsnd_ne : (g i).2 ≠ (g j).2 := by
    intro hsnd_eq
    exact hij_ne (hinj (Prod.ext hfst_eq hsnd_eq))
  exact hind i j ⟨hfst_eq, hsnd_ne⟩

/-- **Peg Board #154 Main Theorem (`Erdős Problem #551`, Bondy–Erdős 1973 Lower Bound):**
for all `k ≥ 3` and `n ≥ 1`, there exists a finite simple graph on `(k - 1) * (n - 1)` vertices
with neither an injective `k`-cycle nor an independent set of size `n`
(`R(C_k, K_n) ≥ (k - 1) * (n - 1) + 1`). -/
theorem erdos_551_cycle_complete_ramsey_lower {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = (k - 1) * (n - 1) ∧ ¬ HasInjectiveCycle G k ∧ ¬ HasIndepOfSize G n :=
  ⟨Fin (n - 1) × Fin (k - 1), inferInstance, bondyErdosGraph k n,
    bondyErdosGraph_card k n, bondyErdosGraph_no_cycle hk, bondyErdosGraph_no_indep hn⟩

/-- **Exact Base Case `R(C_k, K_2) = k`:**
every simple graph `G` on `Fin k` (`k ≥ 3`) contains either an injective `k`-cycle or a
`2`-independent set! -/
theorem erdos_551_ramsey_cycle_K2_upper {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) :
    HasInjectiveCycle G k ∨ HasIndepOfSize G 2 := by
  by_cases hcomp : ∀ u v : Fin k, u ≠ v → G.Adj u v
  · left
    refine ⟨id, Function.injective_id, fun i hk_pos => ?_⟩
    apply hcomp
    intro hEq
    have hval : i.val = (i.val + 1) % k := congrArg Fin.val hEq
    by_cases hlast : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hval; linarith
    · have hi_eq : i.val + 1 = k := by
        have := i.isLt
        linarith
      rw [hi_eq, Nat.mod_self] at hval
      linarith
  · right
    push Not at hcomp
    obtain ⟨u, v, huv_ne, hnot_adj⟩ := hcomp
    refine ⟨fun i => if i.val = 0 then u else v, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (by linarith)
      · simp only [hi, hj, ↓reduceIte] at hij
        exact (huv_ne hij).elim
      · simp only [hi, hj, ↓reduceIte] at hij
        exact (huv_ne hij.symm).elim
      · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi
        have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj
        have hi2 := i.isLt
        have hj2 := j.isLt
        exact Fin.ext (by linarith)
    · intro i j
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte]
      · exact G.loopless.1 u
      · exact hnot_adj
      · exact fun h => hnot_adj (G.symm.1 _ _ h)
      · exact G.loopless.1 v

end ExactFlickerTheorem.Research.PegBoardSprint30
