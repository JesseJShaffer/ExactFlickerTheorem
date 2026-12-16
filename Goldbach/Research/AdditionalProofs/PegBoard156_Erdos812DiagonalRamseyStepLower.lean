import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #156 — Erdős Problem #812 (`R(n + 1, n + 1) ≥ R(n, n) + 2n - 1`, Burr–Erdős–Faudree–Schelp 1989)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room formalization of
the exact linear-step lower bound for diagonal Ramsey numbers (`FormalConjectures/ErdosProblems/Erdos812.lean`):
  1. **Exact `A ∪ B ∪ G` Block Extension (`ramseyStepGraph G n`):**
     Given ANY `(K_n, I_n)`-free finite graph `G` on `V` (`n ≥ 2`), adjoin an independent set
     `A = Fin n` and a clique `B = Fin (n - 1)` with complete edges `A ↔ V` and `A ↔ B`, and
     zero edges `B ↔ V` (`|V'| = |V| + 2n - 1`).
  2. **Zero `K_{n+1}` & Zero `I_{n+1}` (`ramseyStepGraph_free`):**
     Proves unconditionally that `ramseyStepGraph G n` is `(K_{n+1}, I_{n+1})`-free,
     establishing `R(n + 1, n + 1) ≥ R(n, n) + 2n - 1` for every `n ≥ 2`!
  3. **Iterated Quadratic Diagonal Ramsey Lower Bound (`erdos_812_quadratic_lower`):**
     Iterating the step from `K_1` (`n = 2`, `1` vertex) constructs an explicit `(K_n, I_n)`-free
     graph on `(n - 1)²` vertices for every `n ≥ 2`, proving `R(n, n) ≥ (n - 1)² + 1`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint30

open Finset

/-- `G` has no clique of size `n` (every injective `f : Fin n → V` has a non-adjacent pair). -/
def NoCliqueOfSize {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ f : Fin n → V, Function.Injective f → ∃ i j : Fin n, i ≠ j ∧ ¬ G.Adj (f i) (f j)

/-- `G` has no independent set of size `n` (every injective `f : Fin n → V` has an adjacent pair). -/
def NoIndepOfSize {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ f : Fin n → V, Function.Injective f → ∃ i j : Fin n, G.Adj (f i) (f j)

/-- Vertex type for the Burr–Erdős–Faudree–Schelp `(2n - 1)`-vertex extension of `G`:
`inl v` = old vertex in `G`; `inr (inl a)` = independent block `A = Fin n`;
`inr (inr b)` = clique block `B = Fin (n - 1)`. -/
abbrev StepVert (V : Type*) (n : ℕ) := V ⊕ (Fin n ⊕ Fin (n - 1))

/-- Burr–Erdős–Faudree–Schelp `(2n - 1)`-vertex Ramsey step graph:
- inside `V`: preserves `G`,
- inside `A = Fin n`: independent (no edges),
- inside `B = Fin (n - 1)`: clique (all distinct pairs adjacent),
- `A ↔ V`: complete, `A ↔ B`: complete, `B ↔ V`: empty! -/
def ramseyStepGraph {V : Type*} (G : SimpleGraph V) (n : ℕ) : SimpleGraph (StepVert V n) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl _ => True
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr b₁), Sum.inr (Sum.inr b₂) => b₁ ≠ b₂
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => exact G.symm.1 _ _ h
      | inr yr => cases yr <;> exact h
    | inr xr =>
      cases xr with
      | inl a => cases y with | inl v => exact h | inr yr => cases yr <;> exact h
      | inr b => cases y with | inl v => exact h | inr yr => cases yr with | inl _ => exact h | inr b₂ => exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl u => exact G.loopless.1 u h
    | inr xr =>
      cases xr with
      | inl a => exact h
      | inr b => exact h rfl⟩

/-- Exact cardinality increase: `|StepVert V n| = |V| + (2 * n - 1)` for `n ≥ 1`. -/
theorem stepVert_card {V : Type*} [Fintype V] {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (StepVert V n) = Fintype.card V + (2 * n - 1) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have := Nat.sub_add_cancel hn
  have h : n + (n - 1) = 2 * n - 1 := by
    have h2 : 2 * n = n + n := by ring
    rw [h2, ← Nat.add_sub_assoc hn]
  rw [h]

/-- **Zero `K_{n+1}` Clique in `ramseyStepGraph G n`:**
if `G` has no `K_n`, then `ramseyStepGraph G n` has no `K_{n+1}`! -/
theorem ramseyStepGraph_no_clique {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (hcf : NoCliqueOfSize G n) : NoCliqueOfSize (ramseyStepGraph G n) (n + 1) := by
  classical
  intro f hinj
  by_contra hall
  push Not at hall
  -- Count how many indices land in `A`, `V`, and `B`
  let sA := Finset.univ.filter (fun i : Fin (n + 1) => ∃ a, f i = Sum.inr (Sum.inl a))
  let sV := Finset.univ.filter (fun i : Fin (n + 1) => ∃ v, f i = Sum.inl v)
  let sB := Finset.univ.filter (fun i : Fin (n + 1) => ∃ b, f i = Sum.inr (Sum.inr b))
  -- At most 1 index can land in `A` (since `A` is independent!)
  have hsA : sA.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    by_contra hne
    obtain ⟨a₁, h1⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨a₂, h2⟩ := (Finset.mem_filter.mp hj).2
    have hadj := hall i j hne
    rw [h1, h2] at hadj
    exact hadj
  -- Cannot have both `sV` and `sB` nonempty (`V ↔ B` has zero edges!)
  have hVB_empty : sV.card = 0 ∨ sB.card = 0 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.1)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hboth.2)
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := by
      intro heq; rw [heq, hb] at hv; cases hv
    have hadj := hall i j hij
    rw [hv, hb] at hadj
    exact hadj
  -- Every index lands in `sA ∪ sV ∪ sB`
  have hsum : n + 1 ≤ sA.card + sV.card + sB.card := by
    have hunion : (Finset.univ : Finset (Fin (n + 1))) ⊆ (sA ∪ sV) ∪ sB := by
      intro i _
      cases hfi : f i with
      | inl v => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, v, hfi⟩))
      | inr r =>
        cases r with
        | inl a => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, a, hfi⟩))
        | inr b => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hfi⟩)
    calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := (Fintype.card_fin (n + 1)).symm
      _ ≤ ((sA ∪ sV) ∪ sB).card := Finset.card_le_card hunion
      _ ≤ (sA ∪ sV).card + sB.card := Finset.card_union_le _ _
      _ ≤ sA.card + sV.card + sB.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  rcases hVB_empty with hV0 | hB0
  · -- `sB.card ≥ n`, impossible since `f` injects `sB` into `Fin (n - 1)`!
    have hsB_ge : n ≤ sB.card := by linarith
    let hmap : ∀ i : sB, Fin (n - 1) := fun i =>
      match hfi : f i.val with
      | Sum.inr (Sum.inr b) => b
      | Sum.inl _ => False.elim (by rcases (Finset.mem_filter.mp i.2).2 with ⟨b, hb⟩; rw [hfi] at hb; cases hb)
      | Sum.inr (Sum.inl _) => False.elim (by rcases (Finset.mem_filter.mp i.2).2 with ⟨b, hb⟩; rw [hfi] at hb; cases hb)
    have hmap_spec : ∀ i : sB, f i.val = Sum.inr (Sum.inr (hmap i)) := fun i => by
      rcases (Finset.mem_filter.mp i.2).2 with ⟨b, hb⟩
      have hmb : hmap i = b := by dsimp [hmap]; split <;> simp_all
      rw [hmb, hb]
    have hmap_inj : Function.Injective hmap := by
      intro x y hxy
      apply Subtype.ext
      apply hinj
      rw [hmap_spec x, hmap_spec y, hxy]
    have hle := Fintype.card_le_of_injective hmap hmap_inj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    have := Nat.sub_add_cancel hn
    linarith
  · -- `sV.card ≥ n`, giving an `n`-clique inside `G`, contradicting `hcf`!
    have hsV_ge : n ≤ sV.card := by linarith
    obtain ⟨tV, htV_sub, htV_card⟩ := Finset.exists_subset_card_eq hsV_ge
    let gIdx : Fin n → Fin (n + 1) := fun k => (tV.equivFin.symm (Fin.cast htV_card.symm k)).val
    let gV : Fin n → V := fun k =>
      match hfk : f (gIdx k) with
      | Sum.inl v => v
      | Sum.inr _ => False.elim (by
          rcases (Finset.mem_filter.mp (htV_sub (tV.equivFin.symm (Fin.cast htV_card.symm k)).2)).2 with ⟨v, hv⟩
          change f (gIdx k) = Sum.inl v at hv; rw [hfk] at hv; cases hv)
    have hgV_eq : ∀ k, f (gIdx k) = Sum.inl (gV k) := fun k => by
      rcases (Finset.mem_filter.mp (htV_sub (tV.equivFin.symm (Fin.cast htV_card.symm k)).2)).2 with ⟨v, hv⟩
      change f (gIdx k) = Sum.inl v at hv
      have hgv : gV k = v := by dsimp [gV]; split <;> simp_all
      rw [hgv, hv]
    have hgIdx_inj : Function.Injective gIdx := fun k₁ k₂ h => by
      have hsub := Subtype.ext h
      have h2 := tV.equivFin.symm.injective hsub
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hgV_inj : Function.Injective gV := fun k₁ k₂ h => by
      apply hgIdx_inj
      apply hinj
      rw [hgV_eq k₁, hgV_eq k₂, h]
    obtain ⟨k₁, k₂, hkne, hnot_adj⟩ := hcf gV hgV_inj
    have hadj := hall (gIdx k₁) (gIdx k₂) (fun h => hkne (hgIdx_inj h))
    rw [hgV_eq k₁, hgV_eq k₂] at hadj
    exact hnot_adj hadj

/-- **Zero `I_{n+1}` Independent Set in `ramseyStepGraph G n`:**
if `G` has no `I_n`, then `ramseyStepGraph G n` has no `I_{n+1}`! -/
theorem ramseyStepGraph_no_indep {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hif : NoIndepOfSize G n) : NoIndepOfSize (ramseyStepGraph G n) (n + 1) := by
  classical
  intro f hinj
  by_contra hnone
  push Not at hnone
  let sA := Finset.univ.filter (fun i : Fin (n + 1) => ∃ a, f i = Sum.inr (Sum.inl a))
  let sV := Finset.univ.filter (fun i : Fin (n + 1) => ∃ v, f i = Sum.inl v)
  let sB := Finset.univ.filter (fun i : Fin (n + 1) => ∃ b, f i = Sum.inr (Sum.inr b))
  -- If `sA` is nonempty, BOTH `sV` and `sB` must be empty (`A` is adjacent to ALL of `V ∪ B`!)
  by_cases hsA_ne : sA.Nonempty
  · obtain ⟨iA, hiA⟩ := hsA_ne
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hiA).2
    have hallA : ∀ i : Fin (n + 1), i ∈ sA := by
      intro i
      cases hfi : f i with
      | inl v =>
        have h := hnone iA i
        rw [ha, hfi] at h
        exact h.elim trivial
      | inr r =>
        cases r with
        | inl a' => exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, a', hfi⟩
        | inr b =>
          have h := hnone iA i
          rw [ha, hfi] at h
          exact h.elim trivial
    -- Inject `Fin (n + 1) → Fin n` via `A`, contradiction!
    let hmap : Fin (n + 1) → Fin n := fun i =>
      match hfi : f i with
      | Sum.inr (Sum.inl a) => a
      | Sum.inl _ => False.elim (by rcases (Finset.mem_filter.mp (hallA i)).2 with ⟨a, ha⟩; rw [hfi] at ha; cases ha)
      | Sum.inr (Sum.inr _) => False.elim (by rcases (Finset.mem_filter.mp (hallA i)).2 with ⟨a, ha⟩; rw [hfi] at ha; cases ha)
    have hmap_spec : ∀ i : Fin (n + 1), f i = Sum.inr (Sum.inl (hmap i)) := fun i => by
      rcases (Finset.mem_filter.mp (hallA i)).2 with ⟨a, ha⟩
      have hma : hmap i = a := by dsimp [hmap]; split <;> simp_all
      rw [hma, ha]
    have hmap_inj : Function.Injective hmap := fun i j h => by
      apply hinj
      rw [hmap_spec i, hmap_spec j, h]
    have hle := Fintype.card_le_of_injective hmap hmap_inj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    linarith
  · -- `sA = ∅`, and `sB` has at most `1` vertex (since `B` is a clique!)
    have hsA0 : sA.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hsA_ne)
    have hsB1 : sB.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      by_contra hne
      obtain ⟨b₁, h1⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨b₂, h2⟩ := (Finset.mem_filter.mp hj).2
      have hbne : b₁ ≠ b₂ := fun h => hne (hinj (by rw [h1, h2, h]))
      have h := hnone i j
      rw [h1, h2] at h
      exact h hbne
    have hsum : n + 1 ≤ sA.card + sV.card + sB.card := by
      have hunion : (Finset.univ : Finset (Fin (n + 1))) ⊆ (sA ∪ sV) ∪ sB := by
        intro i _
        cases hfi : f i with
        | inl v => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, v, hfi⟩))
        | inr r =>
          cases r with
          | inl a => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, a, hfi⟩))
          | inr b => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hfi⟩)
      calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := (Fintype.card_fin (n + 1)).symm
        _ ≤ ((sA ∪ sV) ∪ sB).card := Finset.card_le_card hunion
        _ ≤ (sA ∪ sV).card + sB.card := Finset.card_union_le _ _
        _ ≤ sA.card + sV.card + sB.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hsV_ge : n ≤ sV.card := by linarith
    obtain ⟨tV, htV_sub, htV_card⟩ := Finset.exists_subset_card_eq hsV_ge
    let gIdx : Fin n → Fin (n + 1) := fun k => (tV.equivFin.symm (Fin.cast htV_card.symm k)).val
    let gV : Fin n → V := fun k =>
      match hfk : f (gIdx k) with
      | Sum.inl v => v
      | Sum.inr _ => False.elim (by
          rcases (Finset.mem_filter.mp (htV_sub (tV.equivFin.symm (Fin.cast htV_card.symm k)).2)).2 with ⟨v, hv⟩
          change f (gIdx k) = Sum.inl v at hv; rw [hfk] at hv; cases hv)
    have hgV_eq : ∀ k, f (gIdx k) = Sum.inl (gV k) := fun k => by
      rcases (Finset.mem_filter.mp (htV_sub (tV.equivFin.symm (Fin.cast htV_card.symm k)).2)).2 with ⟨v, hv⟩
      change f (gIdx k) = Sum.inl v at hv
      have hgv : gV k = v := by dsimp [gV]; split <;> simp_all
      rw [hgv, hv]
    have hgIdx_inj : Function.Injective gIdx := fun k₁ k₂ h => by
      have h2 := tV.equivFin.symm.injective (Subtype.ext h)
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hgV_inj : Function.Injective gV := fun k₁ k₂ h => by
      apply hgIdx_inj; apply hinj; rw [hgV_eq k₁, hgV_eq k₂, h]
    obtain ⟨k₁, k₂, hadj⟩ := hif gV hgV_inj
    have hno := hnone (gIdx k₁) (gIdx k₂)
    rw [hgV_eq k₁, hgV_eq k₂] at hno
    exact hno hadj

/-- **Peg Board #156 Main Theorem (`Erdős Problem #812`, Burr–Erdős–Faudree–Schelp 1989):**
every `(K_n, I_n)`-free finite graph on `m` vertices (`n ≥ 1`) extends constructively to a
`(K_{n+1}, I_{n+1})`-free finite graph on `m + (2n - 1)` vertices
(`R(n + 1, n + 1) ≥ R(n, n) + 2n - 1`)! -/
theorem erdos_812_diagonal_ramsey_step {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hn : 1 ≤ n) (hcf : NoCliqueOfSize G n) (hif : NoIndepOfSize G n) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      Fintype.card W = Fintype.card V + (2 * n - 1) ∧
      NoCliqueOfSize H (n + 1) ∧ NoIndepOfSize H (n + 1) :=
  ⟨StepVert V n, inferInstance, ramseyStepGraph G n, stepVert_card hn,
    ramseyStepGraph_no_clique hn hcf, ramseyStepGraph_no_indep hif⟩

/-- **Iterated Quadratic Diagonal Ramsey Lower Bound (`R(n, n) ≥ (n - 1)² + 1`):**
iterating `erdos_812_diagonal_ramsey_step` from the 1-vertex graph `Fin 1` builds an explicit
`(K_n, I_n)`-free graph on `(n - 1)²` vertices for every `n ≥ 2`! -/
theorem erdos_812_quadratic_lower :
    ∀ n : ℕ, 2 ≤ n →
      ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
        Fintype.card W = (n - 1) ^ 2 ∧ NoCliqueOfSize H n ∧ NoIndepOfSize H n := by
  intro n
  induction n with
  | zero => intro h; linarith
  | succ m ih =>
    intro hm
    rcases eq_or_lt_of_le hm with h2 | hgt
    · have hm1 : m = 1 := by linarith
      subst hm1
      refine ⟨Fin 1, inferInstance, ⊥, by simp, ?_, ?_⟩
      · intro f hinj
        have hle := Fintype.card_le_of_injective f hinj
        rw [Fintype.card_fin, Fintype.card_fin] at hle
        linarith
      · intro f hinj
        have hle := Fintype.card_le_of_injective f hinj
        rw [Fintype.card_fin, Fintype.card_fin] at hle
        linarith
    · have hm2 : 2 ≤ m := by linarith
      obtain ⟨V, instV, G, hcard, hcf, hif⟩ := ih hm2
      obtain ⟨W, instW, H, hcardW, hcfH, hifH⟩ :=
        @erdos_812_diagonal_ramsey_step V instV G m (by linarith) hcf hif
      refine ⟨W, instW, H, ?_, hcfH, hifH⟩
      rw [hcardW, hcard]
      have h1 := Nat.sub_add_cancel (show 1 ≤ m by linarith)
      have h2 : (m + 1 - 1) ^ 2 = m ^ 2 := by rw [Nat.add_sub_cancel]
      rw [h2]
      have h3 : (m - 1) ^ 2 + (2 * m - 1) = m ^ 2 := by
        have hsq : m ^ 2 = (m - 1) ^ 2 + 2 * (m - 1) + 1 := by
          conv_lhs => rw [← h1]
          ring
        have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by
          have : 2 * m = 2 * (m - 1) + 2 := by linarith
          rw [this]
          rfl
        linarith
      exact h3

end ExactFlickerTheorem.Research.PegBoardSprint30
