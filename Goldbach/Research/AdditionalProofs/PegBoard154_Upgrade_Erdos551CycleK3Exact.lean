import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #154+ Circle-Back Upgrade — Exact `R(C_k, K_3) = 2k - 1` for ALL `k ≥ 4` (Faudree–Schelp 1974 / Rosta 1973)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #154 (Erdős Problem #551):
  Upgrades the Bondy–Erdős lower bound `R(C_k, K_n) ≥ (k - 1)(n - 1) + 1` to the **EXACT**
  infinite-family Ramsey number
    `R(C_k, K_3) = 2k - 1` for EVERY `k ≥ 4`!
  1. **Base Case `k = 4` (`ramsey_C4_K3_upper`, `R(C_4, K_3) ≤ 7`):**
     Uses the non-neighbor clique rule (`α(G) ≤ 2`), handshaking parity on `7` vertices to force
     a vertex `v` of degree `≥ 4`, and the 4-neighbor double-hit `C_4` shortcut.
  2. **Inductive Step `k → k + 1` (`ramsey_Ck_K3_step`, `∀ k ≥ 4`):**
     Given a `k`-cycle `C` inside a graph on `≥ 2k + 1` vertices with `α(G) ≤ 2`, either:
       - an outside vertex `w ∈ W` hits two consecutive cycle vertices (1-vertex splice → `C_{k+1}`),
       - `W` (`|W| ≥ k + 1`) is a clique (`K_{k+1} ⊇ C_{k+1}`), or
       - a non-adjacent pair `w₁, w₂ ∈ W` forces `k` even and an alternating partition of `C`,
         where a 3rd vertex `w₃ ∈ W \ {w₁, w₂}` either splices a 2-vertex bridge
         `f i — w₃ — w_a — f ((i + 2) % k)` replacing `f ((i + 1) % k)` (→ `C_{k+1}`), or has
         zero neighbors on `C` forcing `C` to be a clique `K_k` (→ `w₁ + K_k` yields `C_{k+1}`)!
  3. **Exact Equality Capstone (`erdos_551_ramsey_cycle_K3_exact`):**
     Combines the `2k - 2` Bondy–Erdős lower bound with the `2k - 1` Faudree–Schelp upper bound
     for EVERY `k ≥ 4`!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades

open Finset

/-- A simple graph `G` contains an injective `k`-cycle (`f : Fin k → V`). -/
def HasCycle {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧
    ∀ (i : Fin k) (hk : 0 < k), G.Adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩)

/-- A simple graph `G` contains an independent set of size `n` (`g : Fin n → V`). -/
def HasIndep {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ g : Fin n → V, Function.Injective g ∧ ∀ i j : Fin n, ¬ G.Adj (g i) (g j)

/-- Three distinct pairwise non-adjacent vertices yield `HasIndep G 3`. -/
private lemma hasIndep3_of_triple {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) (h3 : ¬ G.Adj b c) : HasIndep G 3 := by
  let g : Fin 3 → V := fun i => if i.val = 0 then a else if i.val = 1 then b else c
  refine ⟨g, fun i j hij => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp only [g, ↓reduceIte] at hij
    all_goals first | exact (hab hij).elim | exact (hab hij.symm).elim |
      exact (hac hij).elim | exact (hac hij.symm).elim | exact (hbc hij).elim |
      exact (hbc hij.symm).elim
  · fin_cases i <;> fin_cases j <;> simp only [g, ↓reduceIte]
    all_goals first | exact G.loopless.1 _ | exact h1 | exact h2 | exact h3 |
      exact fun h => h1 (G.symm.1 _ _ h) | exact fun h => h2 (G.symm.1 _ _ h) |
      exact fun h => h3 (G.symm.1 _ _ h)

/-- Under `¬ HasIndep G 3`, among any three distinct vertices at least one pair is adjacent. -/
private lemma adj_of_no_indep3 {V : Type*} {G : SimpleGraph V} (hno : ¬ HasIndep G 3)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  by_contra h
  push Not at h
  exact hno (hasIndep3_of_triple hab hac hbc h.1 h.2.1 h.2.2)

/-- A 4-cycle from 4 distinct vertices `a — b — c — d — a`. -/
private lemma hasCycle4_of_quad {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    HasCycle G 4 := by
  let f : Fin 4 → V := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  refine ⟨f, fun i j hij => ?_, fun i _ => ?_⟩
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp only [f, ↓reduceIte] at hij
    all_goals first | exact (hab hij).elim | exact (hab hij.symm).elim |
      exact (hac hij).elim | exact (hac hij.symm).elim | exact (had hij).elim |
      exact (had hij.symm).elim | exact (hbc hij).elim | exact (hbc hij.symm).elim |
      exact (hbd hij).elim | exact (hbd hij.symm).elim | exact (hcd hij).elim |
      exact (hcd hij.symm).elim
  · fin_cases i <;> simp only [f, ↓reduceIte]
    · exact e1
    · exact e2
    · exact e3
    · exact e4

/-- Any clique finset `S` of size `≥ m` (`m ≥ 3`) yields an injective `m`-cycle in `G`. -/
private lemma hasCycle_of_clique {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {m : ℕ} (hm : 3 ≤ m) (hcard : m ≤ S.card)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : HasCycle G m := by
  have heq : Fintype.card S = S.card := Fintype.card_coe S
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq heq).symm
  let f : Fin m → V := fun i => (e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩).val
  have hinj : Function.Injective f := by
    intro i j hij
    have hsub : e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ = e ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ :=
      Subtype.ext hij
    have hfin := e.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  refine ⟨f, hinj, fun i hm_pos => ?_⟩
  apply hclique _ (e _).property _ (e _).property
  intro hEq
  have hfin := hinj hEq
  have hval : i.val = (i.val + 1) % m := congrArg Fin.val hfin
  by_cases hlast : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlast] at hval; linarith
  · have hi_eq : i.val + 1 = m := by have := i.isLt; linarith
    rw [hi_eq, Nat.mod_self] at hval; linarith

/-- Handshaking parity: the sum of neighbor counts in any finite simple graph is even! -/
private lemma even_sum_neighbor_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    letI := Classical.decRel G.Adj
    Even (∑ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card) := by
  classical
  let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  have hsum_eq : ∑ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card = E.card := by
    have h1 : E = Finset.univ.biUnion (fun v =>
        (Finset.univ.filter (fun u => G.Adj v u)).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp [E]
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hsum_eq]
  -- Partition `E` by any linear order on `V` into `u < v` and `v < u` (equal cards via swap!)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E₁ : Finset (V × V) := E.filter (fun p => (e p.1).val < (e p.2).val)
  let E₂ : Finset (V × V) := E.filter (fun p => (e p.2).val < (e p.1).val)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [E₁, E₂, Finset.mem_filter] at h1 h2
    linarith
  have hunion : E = E₁ ∪ E₂ := by
    ext ⟨u, v⟩
    simp only [E₁, E₂, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hne : u ≠ v := fun h => G.loopless.1 u (h ▸ hadj)
      have hval_ne : (e u).val ≠ (e v).val := fun hv => hne (e.injective (Fin.ext hv))
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨hadj, hgt⟩
    · rintro (⟨hadj, _⟩ | ⟨hadj, _⟩) <;> exact hadj
  have hcard_eq : E₁.card = E₂.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [E₁, E₂, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨G.symm.1 _ _ hp.1, hp.2⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
      have h := Prod.mk.inj hEq
      exact Prod.ext h.2 h.1
    · intro ⟨u, v⟩ hp
      simp only [E₁, E₂, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(v, u), ⟨G.symm.1 _ _ hp.1, hp.2⟩, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨E₂.card, rfl⟩

/-- **Base Case `k = 4` (`R(C_4, K_3) ≤ 7`):**
every simple graph on `≥ 7` vertices contains either an injective `4`-cycle or a `3`-independent set! -/
theorem ramsey_C4_K3_upper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 7 ≤ Fintype.card V) : HasCycle G 4 ∨ HasIndep G 3 := by
  classical
  by_cases hind : HasIndep G 3
  · exact Or.inr hind
  · left
    let N (v : V) : Finset V := Finset.univ.filter (fun u => G.Adj v u)
    let M (v : V) : Finset V := Finset.univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
    -- Step 1: Every non-neighbor set `M v` is a clique; if any has size ≥ 4 we get `C_4`!
    by_cases hM4 : ∃ v : V, 4 ≤ (M v).card
    · obtain ⟨v, hv4⟩ := hM4
      refine hasCycle_of_clique (by norm_num : 3 ≤ 4) hv4 ?_
      intro x hx y hy hxy
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rcases adj_of_no_indep3 hind hx.1.symm hy.1.symm hxy with h1 | h2 | h3
      · exact (hx.2 h1).elim
      · exact (hy.2 h2).elim
      · exact h3
    · push Not at hM4
      -- Partition `univ = {v} ∪ N v ∪ M v` for every vertex `v`:
      have hpart : ∀ v : V, (N v).card + (M v).card + 1 = Fintype.card V := by
        intro v
        have hd1 : Disjoint (N v) (M v) := by
          rw [Finset.disjoint_left]; intro u hu hm
          simp only [N, M, Finset.mem_filter, Finset.mem_univ, true_and] at hu hm
          exact hm.2 hu
        have hv_not : v ∉ N v ∪ M v := by
          simp only [N, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro (h | ⟨h, _⟩)
          · exact G.loopless.1 v h
          · exact h rfl
        have hall : insert v (N v ∪ M v) = Finset.univ := by
          ext u
          simp only [Finset.mem_insert, Finset.mem_union, N, M, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          by_cases huv : u = v
          · exact Or.inl huv
          · by_cases hadj : G.Adj v u
            · exact Or.inr (Or.inl hadj)
            · exact Or.inr (Or.inr ⟨huv, hadj⟩)
        have hc := congrArg Finset.card hall
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd1,
            Finset.card_univ] at hc
        linarith
      have hdeg3 : ∀ v : V, 3 ≤ (N v).card := fun v => by
        have hm3 : (M v).card ≤ 3 := Nat.le_of_lt_succ (hM4 v)
        linarith [hpart v]
      -- Step 2: Some vertex `v` MUST have `4 ≤ (N v).card` (by handshaking parity if `|V| = 7`)!
      have hdeg4 : ∃ v : V, 4 ≤ (N v).card := by
        by_contra hno4
        push Not at hno4
        have hall3 : ∀ v : V, (N v).card = 3 := fun v => by linarith [hdeg3 v, hno4 v]
        have hsum : ∑ v : V, (N v).card = 3 * Fintype.card V := by simp [hall3, mul_comm]
        have heven := even_sum_neighbor_card G
        change Even (∑ v : V, (N v).card) at heven
        rw [hsum] at heven
        have hV7 : Fintype.card V = 7 := by
          by_contra hne7
          have hge8 : 8 ≤ Fintype.card V := Nat.lt_of_le_of_ne hcard (fun h => hne7 h.symm)
          obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by linarith : 0 < Fintype.card V)
          have hm3 : (M v0).card ≤ 3 := Nat.le_of_lt_succ (hM4 v0)
          linarith [hpart v0, hall3 v0]
        rw [hV7] at heven
        obtain ⟨r, hr⟩ := heven
        rcases le_or_gt r 10 with h | h <;> linarith
      -- Step 3: Extract 4 distinct neighbors `a, b, c, d ∈ N v`!
      obtain ⟨v, hv4⟩ := hdeg4
      have heqN : Fintype.card (N v) = (N v).card := Fintype.card_coe (N v)
      let eN : Fin (N v).card ≃ N v := (Fintype.equivFinOfCardEq heqN).symm
      let pick (j : ℕ) (hj : j < 4) : V := (eN ⟨j, lt_of_lt_of_le hj hv4⟩).val
      have hpick_adj : ∀ j (hj : j < 4), G.Adj v (pick j hj) := fun j hj => by
        have hmem := (eN ⟨j, lt_of_lt_of_le hj hv4⟩).property
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      have hpick_inj : ∀ j₁ (h₁ : j₁ < 4) j₂ (h₂ : j₂ < 4), pick j₁ h₁ = pick j₂ h₂ → j₁ = j₂ :=
        fun j₁ h₁ j₂ h₂ hEq => by
          have hs : eN ⟨j₁, lt_of_lt_of_le h₁ hv4⟩ = eN ⟨j₂, lt_of_lt_of_le h₂ hv4⟩ :=
            Subtype.ext hEq
          exact congrArg Fin.val (eN.injective hs)
      let a := pick 0 (by norm_num)
      let b := pick 1 (by norm_num)
      let c := pick 2 (by norm_num)
      let d := pick 3 (by norm_num)
      have hva : G.Adj v a := hpick_adj 0 (by norm_num)
      have hvb : G.Adj v b := hpick_adj 1 (by norm_num)
      have hvc : G.Adj v c := hpick_adj 2 (by norm_num)
      have hvd : G.Adj v d := hpick_adj 3 (by norm_num)
      have hab : a ≠ b := fun h => by have := hpick_inj 0 (by norm_num) 1 (by norm_num) h; linarith
      have hac : a ≠ c := fun h => by have := hpick_inj 0 (by norm_num) 2 (by norm_num) h; linarith
      have had : a ≠ d := fun h => by have := hpick_inj 0 (by norm_num) 3 (by norm_num) h; linarith
      have hbc : b ≠ c := fun h => by have := hpick_inj 1 (by norm_num) 2 (by norm_num) h; linarith
      have hbd : b ≠ d := fun h => by have := hpick_inj 1 (by norm_num) 3 (by norm_num) h; linarith
      have hcd : c ≠ d := fun h => by have := hpick_inj 2 (by norm_num) 3 (by norm_num) h; linarith
      -- Helper: any vertex `x ≠ v` adjacent to two distinct neighbors of `v` immediately gives `C_4`!
      have mkC4 : ∀ {x u₁ u₂ : V}, x ≠ v → u₁ ≠ u₂ → G.Adj v u₁ → G.Adj v u₂ →
          G.Adj x u₁ → G.Adj x u₂ → HasCycle G 4 := by
        intro x u₁ u₂ hxv hu12 hvu1 hvu2 hxu1 hxu2
        have hvu1_ne : v ≠ u₁ := fun h => G.loopless.1 v (h ▸ hvu1)
        have hvu2_ne : v ≠ u₂ := fun h => G.loopless.1 v (h ▸ hvu2)
        have hxu1_ne : x ≠ u₁ := fun h => G.loopless.1 x (h ▸ hxu1)
        have hxu2_ne : x ≠ u₂ := fun h => G.loopless.1 x (h ▸ hxu2)
        exact hasCycle4_of_quad hvu1_ne hxv.symm hvu2_ne hxu1_ne.symm hu12 hxu2_ne
          hvu1 (G.symm.1 _ _ hxu1) hxu2 (G.symm.1 _ _ hvu2)
      -- Helper: given an adjacent pair `(p₁, p₂)` and complementary pair `(q₁, q₂)` all in `N v`:
      have solve_from_edge : ∀ {p₁ p₂ q₁ q₂ : V},
          G.Adj v p₁ → G.Adj v p₂ → G.Adj v q₁ → G.Adj v q₂ →
          p₁ ≠ p₂ → p₁ ≠ q₁ → p₁ ≠ q₂ → p₂ ≠ q₁ → p₂ ≠ q₂ → q₁ ≠ q₂ →
          G.Adj p₁ p₂ → HasCycle G 4 := by
        intro p₁ p₂ q₁ q₂ hvp1 hvp2 hvq1 hvq2 hp12 hp1q1 hp1q2 hp2q1 hp2q2 hq12 hadj12
        have hne_p1v : p₁ ≠ v := fun h => G.loopless.1 v (h ▸ hvp1)
        have hne_p2v : p₂ ≠ v := fun h => G.loopless.1 v (h ▸ hvp2)
        by_cases h1 : G.Adj p₁ q₁
        · exact mkC4 hne_p1v hp2q1 hvp2 hvq1 hadj12 h1
        · by_cases h2 : G.Adj p₁ q₂
          · exact mkC4 hne_p1v hp2q2 hvp2 hvq2 hadj12 h2
          · by_cases h3 : G.Adj p₂ q₁
            · exact mkC4 hne_p2v hp1q1 hvp1 hvq1 (G.symm.1 _ _ hadj12) h3
            · by_cases h4 : G.Adj p₂ q₂
              · exact mkC4 hne_p2v hp1q2 hvp1 hvq2 (G.symm.1 _ _ hadj12) h4
              · -- Now pick `x ∈ univ \ {v, p₁, p₂, q₁, q₂}` (exists since `|V| ≥ 7 > 5`)!
                let S5 : Finset V := {v, p₁, p₂, q₁, q₂}
                have hS5_le : S5.card ≤ 5 := by
                  calc S5.card ≤ ({p₁, p₂, q₁, q₂} : Finset V).card + 1 := Finset.card_insert_le _ _
                    _ ≤ ({p₂, q₁, q₂} : Finset V).card + 1 + 1 := by
                        linarith [Finset.card_insert_le p₁ ({p₂, q₁, q₂} : Finset V)]
                    _ ≤ ({q₁, q₂} : Finset V).card + 1 + 1 + 1 := by
                        linarith [Finset.card_insert_le p₂ ({q₁, q₂} : Finset V)]
                    _ ≤ ({q₂} : Finset V).card + 1 + 1 + 1 + 1 := by
                        linarith [Finset.card_insert_le q₁ ({q₂} : Finset V)]
                    _ = 5 := by simp
                have hrem : (Finset.univ \ S5).Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]
                  intro hemp
                  have hsub : Finset.univ ⊆ S5 := Finset.sdiff_eq_empty_iff_subset.mp hemp
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_univ] at hle
                  linarith
                obtain ⟨x, hx⟩ := hrem
                simp only [S5, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or] at hx
                obtain ⟨hxv, hxp1, hxp2, hxq1, hxq2⟩ := hx
                -- `x` hits `{p₁, q₁}` (since `¬ G.Adj p₁ q₁`) AND `{p₂, q₂}` (since `¬ G.Adj p₂ q₂`)!
                have hhit1 : G.Adj x p₁ ∨ G.Adj x q₁ := by
                  rcases adj_of_no_indep3 hind hxp1 hxq1 hp1q1 with ha | hb | hc
                  · exact Or.inl ha
                  · exact Or.inr hb
                  · exact (h1 hc).elim
                have hhit2 : G.Adj x p₂ ∨ G.Adj x q₂ := by
                  rcases adj_of_no_indep3 hind hxp2 hxq2 hp2q2 with ha | hb | hc
                  · exact Or.inl ha
                  · exact Or.inr hb
                  · exact (h4 hc).elim
                rcases hhit1 with hx1 | hx1 <;> rcases hhit2 with hx2 | hx2
                · exact mkC4 hxv hp12 hvp1 hvp2 hx1 hx2
                · exact mkC4 hxv hp1q2 hvp1 hvq2 hx1 hx2
                · exact mkC4 hxv hp2q1.symm hvq1 hvp2 hx1 hx2
                · exact mkC4 hxv hq12 hvq1 hvq2 hx1 hx2
      -- By `α(G) ≤ 2` on `{a, b, c}`, one pair is adjacent!
      rcases adj_of_no_indep3 hind hab hac hbc with e_ab | e_ac | e_bc
      · exact solve_from_edge hva hvb hvc hvd hab hac had hbc hbd hcd e_ab
      · exact solve_from_edge hva hvc hvb hvd hac hab had hbc.symm hcd hbd e_ac
      · exact solve_from_edge hvb hvc hva hvd hbc hab.symm hbd hac.symm hcd had e_bc

private lemma dvd_sub_of_mod_eq {k x y : ℕ} (hxy : y ≤ x) (h : x % k = y % k) : k ∣ x - y := by
  have hx := Nat.div_add_mod x k
  have hy := Nat.div_add_mod y k
  have hq : y / k ≤ x / k := Nat.div_le_div_right hxy
  refine ⟨x / k - y / k, ?_⟩
  have h1 : (x - y) + y = x := Nat.sub_add_cancel hxy
  have h2 : k * (x / k - y / k) + k * (y / k) = k * (x / k) := by
    calc k * (x / k - y / k) + k * (y / k) = k * ((x / k - y / k) + y / k) := by ring
      _ = k * (x / k) := by rw [Nat.sub_add_cancel hq]
  linarith

private lemma mod_add_inj {k s a b : ℕ} (ha : a < k) (hb : b < k)
    (hmod : (s + a) % k = (s + b) % k) : a = b := by
  rcases le_total a b with hab | hba
  · have hdvd : k ∣ (s + b) - (s + a) := dvd_sub_of_mod_eq (by linarith) hmod.symm
    have hsub : (s + b) - (s + a) = b - a := by
      exact Nat.sub_eq_of_eq_add' (by have := Nat.add_sub_of_le hab; linarith)
    rw [hsub] at hdvd
    have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by have := Nat.add_sub_of_le hab; linarith)
    have := Nat.add_sub_of_le hab; linarith
  · have hdvd : k ∣ (s + a) - (s + b) := dvd_sub_of_mod_eq (by linarith) hmod
    have hsub : (s + a) - (s + b) = a - b := by
      exact Nat.sub_eq_of_eq_add' (by have := Nat.add_sub_of_le hba; linarith)
    rw [hsub] at hdvd
    have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by have := Nat.add_sub_of_le hba; linarith)
    have := Nat.add_sub_of_le hba; linarith

/-- Splicing ONE outside vertex `w ∉ range f` between `f i` and `f ((i + 1) % k)` yields a
`(k + 1)`-cycle! -/
private lemma splice_one_vertex {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    {f : Fin k → V} (hinj : Function.Injective f)
    (hadj : ∀ (j : Fin k) (hk_pos : 0 < k), G.Adj (f j) (f ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩))
    {w : V} (hw : ∀ j : Fin k, f j ≠ w) (i : Fin k)
    (h1 : G.Adj w (f i)) (h2 : G.Adj w (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by linarith)⟩)) :
    HasCycle G (k + 1) := by
  have hk_pos : 0 < k := by linarith
  let rot (t : ℕ) : Fin k := ⟨(i.val + 1 + t) % k, Nat.mod_lt _ hk_pos⟩
  let g : Fin (k + 1) → V := fun j => if j.val < k then f (rot j.val) else w
  have hrot_inj : ∀ a b : ℕ, a < k → b < k → rot a = rot b → a = b :=
    fun a b ha hb hEq => mod_add_inj ha hb (congrArg Fin.val hEq)
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact Fin.ext (hrot_inj a.val b.val ha hb (hinj hab))
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact (hw _ hab).elim
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact (hw _ hab.symm).elim
    · have ha_eq : a.val = k := by have := a.isLt; linarith
      have hb_eq : b.val = k := by have := b.isLt; linarith
      exact Fin.ext (by linarith)
  · intro j _
    by_cases hj_last : j.val = k
    · have hnext : (j.val + 1) % (k + 1) = 0 := by rw [hj_last, Nat.mod_self]
      have hnot : ¬ (j.val < k) := by linarith
      simp only [g, hnot, hnext, hk_pos, ↓reduceIte, rot, add_zero]
      exact h2
    · have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj_last
      have hnext_val : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by linarith)
      by_cases hj_pen : j.val + 1 = k
      · have hnot2 : ¬ ((j.val + 1) % (k + 1) < k) := by rw [hnext_val]; linarith
        simp only [g, hj_lt, hnot2, ↓reduceIte]
        have hrot_end : rot j.val = i := by
          apply Fin.ext
          simp only [rot]
          have hsum : i.val + 1 + j.val = i.val + k := by linarith
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [hrot_end]
        exact G.symm.1 _ _ h1
      · have hj1_lt : j.val + 1 < k := Nat.lt_of_le_of_ne hj_lt hj_pen
        simp only [g, hj_lt, hnext_val, hj1_lt, ↓reduceIte]
        have hstep := hadj (rot j.val) hk_pos
        have hfin : (⟨((rot j.val).val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = rot (j.val + 1) := by
          apply Fin.ext
          simp only [rot]
          rw [Nat.mod_add_mod, add_assoc]
        rw [hfin] at hstep
        exact hstep

/-- Splicing TWO distinct outside vertices `w₃ — wₐ` in place of `f ((i + 1) % k)` (when
`G.Adj (f i) w₃`, `G.Adj w₃ wₐ`, `G.Adj wₐ (f ((i + 2) % k))`, `k ≥ 4`) yields a `(k + 1)`-cycle! -/
private lemma splice_two_for_one {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    {f : Fin k → V} (hinj : Function.Injective f)
    (hadj : ∀ (j : Fin k) (hk_pos : 0 < k), G.Adj (f j) (f ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩))
    {w₃ wₐ : V} (hw_ne : w₃ ≠ wₐ) (hw₃ : ∀ j : Fin k, f j ≠ w₃) (hwₐ : ∀ j : Fin k, f j ≠ wₐ)
    (i : Fin k)
    (h1 : G.Adj (f i) w₃) (h2 : G.Adj w₃ wₐ)
    (h3 : G.Adj wₐ (f ⟨(i.val + 2) % k, Nat.mod_lt _ (by linarith)⟩)) :
    HasCycle G (k + 1) := by
  have hk_pos : 0 < k := by linarith
  -- Keep the `k - 1` vertices `f ((i + 2 + t) % k)` for `t = 0, ..., k - 2` (omitting `f ((i + 1) % k)`),
  -- then put `w₃` at `k - 1` and `wₐ` at `k`!
  let rot (t : ℕ) : Fin k := ⟨(i.val + 2 + t) % k, Nat.mod_lt _ hk_pos⟩
  let g : Fin (k + 1) → V := fun j =>
    if j.val < k - 1 then f (rot j.val) else if j.val = k - 1 then w₃ else wₐ
  have hrot_inj : ∀ a b : ℕ, a < k - 1 → b < k - 1 → rot a = rot b → a = b :=
    fun a b ha hb hEq => mod_add_inj (lt_of_lt_of_le ha (Nat.sub_le k 1))
      (lt_of_lt_of_le hb (Nat.sub_le k 1)) (congrArg Fin.val hEq)
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by linarith)
    by_cases ha : a.val < k - 1 <;> by_cases hb : b.val < k - 1
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact Fin.ext (hrot_inj a.val b.val ha hb (hinj hab))
    · by_cases hb' : b.val = k - 1
      · simp only [g, ha, hb', Nat.lt_irrefl, ↓reduceIte] at hab; exact (hw₃ _ hab).elim
      · simp only [g, ha, hb, hb', ↓reduceIte] at hab; exact (hwₐ _ hab).elim
    · by_cases ha' : a.val = k - 1
      · simp only [g, ha', hb, Nat.lt_irrefl, ↓reduceIte] at hab; exact (hw₃ _ hab.symm).elim
      · simp only [g, ha, ha', hb, ↓reduceIte] at hab; exact (hwₐ _ hab.symm).elim
    · by_cases ha' : a.val = k - 1 <;> by_cases hb' : b.val = k - 1
      · exact Fin.ext (by linarith)
      · simp only [g, ha', hb, hb', Nat.lt_irrefl, ↓reduceIte] at hab; exact (hw_ne hab).elim
      · simp only [g, ha, ha', hb', Nat.lt_irrefl, ↓reduceIte] at hab; exact (hw_ne hab.symm).elim
      · have ha_gt : k - 1 < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ha) (Ne.symm ha')
        have hb_gt : k - 1 < b.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hb) (Ne.symm hb')
        have ha_eq : a.val = k := by have := a.isLt; linarith
        have hb_eq : b.val = k := by have := b.isLt; linarith
        exact Fin.ext (by linarith)
  · intro j _
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by linarith)
    by_cases hj_k : j.val = k
    · have hnext : (j.val + 1) % (k + 1) = 0 := by rw [hj_k, Nat.mod_self]
      have hnot1 : ¬ (j.val < k - 1) := by linarith
      have hnot2 : j.val ≠ k - 1 := by linarith
      have h0_lt : 0 < k - 1 := by linarith
      simp only [g, hnot1, hnot2, hnext, h0_lt, ↓reduceIte, rot, add_zero]
      exact h3
    · have hj_lt_k : j.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj_k
      have hj_le : j.val ≤ k - 1 := by linarith
      have hnext_val : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by linarith)
      by_cases hj_eq : j.val = k - 1
      · have hnot_next1 : ¬ (k - 1 + 1 < k - 1) := by linarith
        have hnot_next2 : k - 1 + 1 ≠ k - 1 := by linarith
        simp only [g, hnext_val]
        simp only [hj_eq, hnot_next1, hnot_next2, Nat.lt_irrefl, ↓reduceIte]
        exact h2
      · have hj_lt : j.val < k - 1 := lt_of_le_of_ne hj_le hj_eq
        by_cases hj_last : j.val + 1 = k - 1
        · simp only [g, hnext_val]
          simp only [hj_lt, hj_last, Nat.lt_irrefl, ↓reduceIte]
          have hrot_end : rot j.val = i := by
            apply Fin.ext
            simp only [rot]
            have hsum : i.val + 2 + j.val = i.val + k := by linarith
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [hrot_end]
          exact h1
        · have hnext_lt : j.val + 1 < k - 1 := Nat.lt_of_le_of_ne hj_lt hj_last
          simp only [g, hj_lt, hnext_val, hnext_lt, ↓reduceIte]
          have hstep := hadj (rot j.val) hk_pos
          have hfin : (⟨((rot j.val).val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = rot (j.val + 1) := by
            apply Fin.ext
            simp only [rot]
            rw [Nat.mod_add_mod, add_assoc]
          rw [hfin] at hstep
          exact hstep

/-- Clique `C` of size `k ≥ 4` plus an outside vertex `w₁ ∉ C` adjacent to two distinct `u, v ∈ C`
immediately yields a `(k + 1)`-cycle! -/
private lemma clique_plus_apex_cycle {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    {C : Finset V} (hC_card : C.card = k)
    (hclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y)
    {w₁ u v : V} (hw₁ : w₁ ∉ C) (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    (h1 : G.Adj w₁ u) (h2 : G.Adj w₁ v) : HasCycle G (k + 1) := by
  have heq : Fintype.card C = k := by rw [Fintype.card_coe, hC_card]
  let e₀ : Fin k ≃ C := (Fintype.equivFinOfCardEq heq).symm
  let i₀ : Fin k := e₀.symm ⟨u, hu⟩
  let e₁ : Fin k ≃ C := (Equiv.swap (⟨0, by linarith⟩ : Fin k) i₀).trans e₀
  have he1_0 : (e₁ ⟨0, by linarith⟩).val = u := by
    simp [e₁, i₀]
  let j₁ : Fin k := e₁.symm ⟨v, hv⟩
  have hj1_ne0 : j₁ ≠ ⟨0, by linarith⟩ := by
    intro hEq
    have hv' : (e₁ j₁).val = u := by rw [hEq]; exact he1_0
    have hv'' : (e₁ j₁).val = v := by simp [j₁]
    exact huv (hv'.symm.trans hv'')
  have hk_last_lt : k - 1 < k := Nat.sub_lt (by linarith) (by norm_num)
  have hlast_ne0 : (⟨k - 1, hk_last_lt⟩ : Fin k) ≠ ⟨0, by linarith⟩ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    have := Nat.sub_add_cancel (show 1 ≤ k by linarith)
    linarith
  let e₂ : Fin k ≃ C := (Equiv.swap (⟨k - 1, hk_last_lt⟩ : Fin k) j₁).trans e₁
  have he2_0 : (e₂ ⟨0, by linarith⟩).val = u := by
    simp only [e₂, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hlast_ne0.symm hj1_ne0.symm]
    exact he1_0
  have he2_last : (e₂ ⟨k - 1, hk_last_lt⟩).val = v := by
    simp [e₂, j₁]
  let g : Fin (k + 1) → V := fun j => if hj : j.val < k then (e₂ ⟨j.val, hj⟩).val else w₁
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < k <;> by_cases hb : b.val < k
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (Fin.mk.inj (e₂.injective (Subtype.ext hab)))
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact (hw₁ (hab ▸ (e₂ ⟨a.val, ha⟩).property)).elim
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact (hw₁ (hab.symm ▸ (e₂ ⟨b.val, hb⟩).property)).elim
    · have ha_eq : a.val = k := by have := a.isLt; linarith
      have hb_eq : b.val = k := by have := b.isLt; linarith
      exact Fin.ext (by linarith)
  · intro j _
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by linarith)
    by_cases hj_k : j.val = k
    · have hnext : (j.val + 1) % (k + 1) = 0 := by rw [hj_k, Nat.mod_self]
      have hnot : ¬ (j.val < k) := by linarith
      have h0_lt : 0 < k := by linarith
      simp only [g, hnot, hnext, h0_lt, ↓reduceDIte, he2_0]
      exact h1
    · have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj_k
      have hnext_val : (j.val + 1) % (k + 1) = j.val + 1 := Nat.mod_eq_of_lt (by linarith)
      by_cases hj_last : j.val = k - 1
      · have hnot2 : ¬ ((j.val + 1) % (k + 1) < k) := by rw [hnext_val]; linarith
        simp only [g, hj_lt, hnot2, ↓reduceDIte]
        have hfin : (⟨j.val, hj_lt⟩ : Fin k) = ⟨k - 1, hk_last_lt⟩ := Fin.ext hj_last
        rw [hfin, he2_last]
        exact G.symm.1 _ _ h2
      · have hnext_lt : (j.val + 1) % (k + 1) < k := by
          rw [hnext_val]
          have hle : j.val ≤ k - 1 := by linarith
          have hlt : j.val < k - 1 := lt_of_le_of_ne hle hj_last
          linarith
        simp only [g, hj_lt, hnext_lt, ↓reduceDIte]
        apply hclique _ (e₂ _).property _ (e₂ _).property
        intro hEq
        have hfin := e₂.injective (Subtype.ext hEq)
        have hval : j.val = (j.val + 1) % (k + 1) := congrArg Fin.val hfin
        rw [hnext_val] at hval
        linarith

/-- **Inductive Step `k → k + 1` (`∀ k ≥ 4`):**
if `G` has `≥ 2k + 1` vertices, `¬ HasIndep G 3`, and a `k`-cycle, then `G` has a `(k + 1)`-cycle! -/
theorem ramsey_Ck_K3_step {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k)
    (hcard : 2 * k + 1 ≤ Fintype.card V) (hno : ¬ HasIndep G 3) (hcyc : HasCycle G k) :
    HasCycle G (k + 1) := by
  classical
  have hk_pos : 0 < k := by linarith
  obtain ⟨f, hinj, hadj⟩ := hcyc
  let C : Finset V := Finset.univ.image f
  have hC_card : C.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let W : Finset V := Finset.univ \ C
  have hW_card : k + 1 ≤ W.card := by
    have hsub : C ⊆ Finset.univ := Finset.subset_univ C
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, hC_card]
    have := Nat.add_sub_of_le (show k ≤ Fintype.card V by linarith)
    linarith
  have hw_not_C : ∀ w ∈ W, ∀ j : Fin k, f j ≠ w := by
    intro w hw j hEq
    simp only [W, C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hw
    exact hw ⟨j, hEq⟩
  -- Case 1: Some `w ∈ W` hits two consecutive cycle vertices → 1-vertex splice!
  by_cases hconsec : ∃ w ∈ W, ∃ i : Fin k,
      G.Adj w (f i) ∧ G.Adj w (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩)
  · obtain ⟨w, hw, i, h1, h2⟩ := hconsec
    exact splice_one_vertex (by linarith) hinj hadj (hw_not_C w hw) i h1 h2
  · push Not at hconsec
    -- Each `w ∈ W` has `2 * (NC w).card ≤ k`!
    let NC (w : V) : Finset (Fin k) := Finset.univ.filter (fun i => G.Adj w (f i))
    have hNC_le : ∀ w ∈ W, 2 * (NC w).card ≤ k := by
      intro w hw
      let shift : Fin k ↪ Fin k :=
        ⟨fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩, fun a b hEq => by
          have hmod : (a.val + 1) % k = (b.val + 1) % k := congrArg Fin.val hEq
          by_cases ha : a.val + 1 < k <;> by_cases hb : b.val + 1 < k
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; exact Fin.ext (by linarith)
          · have hb_eq : b.val + 1 = k := by have := b.isLt; linarith
            rw [Nat.mod_eq_of_lt ha, hb_eq, Nat.mod_self] at hmod; linarith
          · have ha_eq : a.val + 1 = k := by have := a.isLt; linarith
            rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb] at hmod; linarith
          · have ha_eq : a.val + 1 = k := by have := a.isLt; linarith
            have hb_eq : b.val + 1 = k := by have := b.isLt; linarith
            exact Fin.ext (by linarith)⟩
      have hdisj : Disjoint (NC w) ((NC w).map shift) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_map, NC, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        obtain ⟨i, hi_adj, hshift_eq⟩ := hj2
        have h2 : G.Adj w (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
          change G.Adj w (f (shift i))
          rw [hshift_eq]; exact hj1
        exact hconsec w hw i hi_adj h2
      have hle := Finset.card_le_univ (NC w ∪ (NC w).map shift)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Fintype.card_fin] at hle
      linarith
    -- Case 2: `W` is a clique → `K_{k+1} ⊇ C_{k+1}`!
    by_cases hW_clique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.Adj u v
    · exact hasCycle_of_clique (by linarith) hW_card hW_clique
    · push Not at hW_clique
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12_ne, hnot_w12⟩ := hW_clique
      -- By `α(G) ≤ 2`, every `f i` is adjacent to `w₁` or `w₂`!
      have hcover : ∀ i : Fin k, G.Adj w₁ (f i) ∨ G.Adj w₂ (f i) := by
        intro i
        rcases adj_of_no_indep3 hno hw12_ne (hw_not_C w₁ hw₁ i).symm (hw_not_C w₂ hw₂ i).symm with
          h | h | h
        · exact (hnot_w12 h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hunion : NC w₁ ∪ NC w₂ = Finset.univ := by
        ext i
        simp only [NC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hcover i
      have hcard_union := congrArg Finset.card hunion
      rw [Finset.card_univ, Fintype.card_fin] at hcard_union
      have h1_le := hNC_le w₁ hw₁
      have h2_le := hNC_le w₂ hw₂
      have hle_sum : k ≤ (NC w₁).card + (NC w₂).card := by
        have h := Finset.card_union_le (NC w₁) (NC w₂)
        linarith
      have hdisj_12 : Disjoint (NC w₁) (NC w₂) := by
        have htot := Finset.card_union_add_card_inter (NC w₁) (NC w₂)
        rw [hcard_union] at htot
        have hinter0 : (NC w₁ ∩ NC w₂).card = 0 := by linarith
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
      have hcard1 : 2 * (NC w₁).card = k := by linarith
      have hcard2 : 2 * (NC w₂).card = k := by linarith
      -- Alternating parity step: `i ∈ NC wₐ → (i + 2) % k ∈ NC wₐ`!
      have hstep1 : ∀ i : Fin k, G.Adj w₁ (f i) →
          G.Adj w₁ (f ⟨(i.val + 2) % k, Nat.mod_lt _ hk_pos⟩) := by
        intro i hi
        let i1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        have hnot1 : ¬ G.Adj w₁ (f i1) := hconsec w₁ hw₁ i hi
        have hi1_w2 : G.Adj w₂ (f i1) := (hcover i1).resolve_left hnot1
        let i2 : Fin k := ⟨(i1.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        have hnot2 : ¬ G.Adj w₂ (f i2) := hconsec w₂ hw₂ i1 hi1_w2
        have hi2_w1 : G.Adj w₁ (f i2) := (hcover i2).resolve_right hnot2
        have heq_i2 : i2 = ⟨(i.val + 2) % k, Nat.mod_lt _ hk_pos⟩ := by
          apply Fin.ext
          simp only [i2, i1]
          rw [Nat.mod_add_mod, add_assoc]
        rwa [heq_i2] at hi2_w1
      have hstep2 : ∀ i : Fin k, G.Adj w₂ (f i) →
          G.Adj w₂ (f ⟨(i.val + 2) % k, Nat.mod_lt _ hk_pos⟩) := by
        intro i hi
        let i1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        have hnot1 : ¬ G.Adj w₂ (f i1) := hconsec w₂ hw₂ i hi
        have hi1_w1 : G.Adj w₁ (f i1) := (hcover i1).resolve_right hnot1
        let i2 : Fin k := ⟨(i1.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        have hnot2 : ¬ G.Adj w₁ (f i2) := hconsec w₁ hw₁ i1 hi1_w1
        have hi2_w2 : G.Adj w₂ (f i2) := (hcover i2).resolve_left hnot2
        have heq_i2 : i2 = ⟨(i.val + 2) % k, Nat.mod_lt _ hk_pos⟩ := by
          apply Fin.ext
          simp only [i2, i1]
          rw [Nat.mod_add_mod, add_assoc]
        rwa [heq_i2] at hi2_w2
      -- Pick a 3rd vertex `w₃ ∈ W \ {w₁, w₂}` (exists since `|W| ≥ k + 1 ≥ 5`)!
      have hrem : (W \ ({w₁, w₂} : Finset V)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : W ⊆ ({w₁, w₂} : Finset V) := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        have h2 : ({w₁, w₂} : Finset V).card ≤ 2 := by
          have := Finset.card_insert_le w₁ ({w₂} : Finset V)
          simp only [Finset.card_singleton] at this
          exact this
        linarith
      obtain ⟨w₃, hw₃_mem⟩ := hrem
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₃_mem
      obtain ⟨hw₃, hw31, hw32⟩ := hw₃_mem
      -- Case A: `w₃` has zero neighbors on `C` → `C` is a clique `K_k`, splice `w₁`!
      by_cases hw3_zero : ∀ i : Fin k, ¬ G.Adj w₃ (f i)
      · have hC_clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
          intro x hx y hy hxy
          simp only [C, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
          obtain ⟨ix, rfl⟩ := hx
          obtain ⟨iy, rfl⟩ := hy
          rcases adj_of_no_indep3 hno (hw_not_C w₃ hw₃ ix).symm (hw_not_C w₃ hw₃ iy).symm hxy with
            h1 | h2 | h3
          · exact (hw3_zero ix h1).elim
          · exact (hw3_zero iy h2).elim
          · exact h3
        have h1_ge2 : 2 ≤ (NC w₁).card := by linarith
        have h1_ne : (NC w₁).Nonempty := Finset.card_pos.mp (by linarith)
        obtain ⟨i₀, hi₀⟩ := h1_ne
        simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        let i₂ : Fin k := ⟨(i₀.val + 2) % k, Nat.mod_lt _ hk_pos⟩
        have hi₂ : G.Adj w₁ (f i₂) := hstep1 i₀ hi₀
        have hi02_ne : i₀ ≠ i₂ := by
          intro hEq
          have hval : i₀.val = (i₀.val + 2) % k := congrArg Fin.val hEq
          by_cases hlt : i₀.val + 2 < k
          · rw [Nat.mod_eq_of_lt hlt] at hval; linarith
          · have hge : k ≤ i₀.val + 2 := Nat.le_of_not_lt hlt
            have hsub := Nat.add_sub_of_le hge
            have hlt2 : i₀.val + 2 - k < k := by have := i₀.isLt; linarith
            have hmod : (i₀.val + 2) % k = i₀.val + 2 - k := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
            rw [hmod] at hval
            linarith
        exact clique_plus_apex_cycle hk hC_card hC_clique
          (fun hm => by
            simp only [C, Finset.mem_image, Finset.mem_univ, true_and] at hm
            obtain ⟨j, hj⟩ := hm; exact hw_not_C w₁ hw₁ j hj)
          (Finset.mem_image_of_mem f (Finset.mem_univ i₀))
          (Finset.mem_image_of_mem f (Finset.mem_univ i₂))
          (fun hEq => hi02_ne (hinj hEq)) hi₀ hi₂
      · -- Case B: `w₃` has some neighbor `f i` on `C`!
        -- Either `∃ i ∈ NC w₁` hit by `w₃` with `G.Adj w₃ w₁`, OR `∃ i ∈ NC w₂` hit by `w₃` with `G.Adj w₃ w₂`!
        by_cases hhit1 : G.Adj w₃ w₁ ∧ ∃ i : Fin k, G.Adj w₁ (f i) ∧ G.Adj w₃ (f i)
        · obtain ⟨h31, i, hi1, h3i⟩ := hhit1
          exact splice_two_for_one hk hinj hadj hw31 (hw_not_C w₃ hw₃) (hw_not_C w₁ hw₁) i
            (G.symm.1 _ _ h3i) h31 (hstep1 i hi1)
        · by_cases hhit2 : G.Adj w₃ w₂ ∧ ∃ i : Fin k, G.Adj w₂ (f i) ∧ G.Adj w₃ (f i)
          · obtain ⟨h32, i, hi2, h3i⟩ := hhit2
            exact splice_two_for_one hk hinj hadj hw32 (hw_not_C w₃ hw₃) (hw_not_C w₂ hw₂) i
              (G.symm.1 _ _ h3i) h32 (hstep2 i hi2)
          · -- Show contradiction: `w₃` hits `w₁` or `w₂`, AND if it hits one without hitting its NC,
            -- it must also hit the other!
            exfalso
            push Not at hw3_zero
            obtain ⟨i, h3i⟩ := hw3_zero
            have hw3_hit12 : G.Adj w₃ w₁ ∨ G.Adj w₃ w₂ := by
              rcases adj_of_no_indep3 hno hw31 hw32 hw12_ne with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact (hnot_w12 h).elim
            -- Prove `G.Adj w₃ w₁` and `G.Adj w₃ w₂` cannot BOTH fail to match `i`!
            rcases hcover i with hi1 | hi2
            · -- `i ∈ NC w₁`, and `G.Adj w₃ (f i)`, so `¬ G.Adj w₃ w₁` (else `hhit1`!)
              have hnot31 : ¬ G.Adj w₃ w₁ := fun h => hhit1 ⟨h, i, hi1, h3i⟩
              have h32 : G.Adj w₃ w₂ := hw3_hit12.resolve_left hnot31
              -- Since `¬ hhit2`, `w₃` has NO neighbor in `NC w₂`.
              -- Pick `j ∈ NC w₂` (nonempty since `2 * card = k ≥ 4`): then `¬ G.Adj w₁ (f j)` (disjoint!)
              -- and `¬ G.Adj w₃ (f j)` and `¬ G.Adj w₃ w₁` → `{w₃, w₁, f j}` is a 3-indep set!
              have h2_ne : (NC w₂).Nonempty := Finset.card_pos.mp (by linarith)
              obtain ⟨j, hj⟩ := h2_ne
              have hj2 : G.Adj w₂ (f j) := (Finset.mem_filter.mp hj).2
              have hnot1j : ¬ G.Adj w₁ (f j) := fun h1j =>
                Finset.disjoint_left.mp hdisj_12 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1j⟩) hj
              have hnot3j : ¬ G.Adj w₃ (f j) := fun h3j => hhit2 ⟨h32, j, hj2, h3j⟩
              exact hno (hasIndep3_of_triple hw31 (hw_not_C w₃ hw₃ j).symm (hw_not_C w₁ hw₁ j).symm
                hnot31 hnot3j hnot1j)
            · -- Symmetrically `i ∈ NC w₂`, so `¬ G.Adj w₃ w₂` and `G.Adj w₃ w₁`!
              have hnot32 : ¬ G.Adj w₃ w₂ := fun h => hhit2 ⟨h, i, hi2, h3i⟩
              have h31 : G.Adj w₃ w₁ := hw3_hit12.resolve_right hnot32
              have h1_ne : (NC w₁).Nonempty := Finset.card_pos.mp (by linarith)
              obtain ⟨j, hj⟩ := h1_ne
              have hj1 : G.Adj w₁ (f j) := (Finset.mem_filter.mp hj).2
              have hnot2j : ¬ G.Adj w₂ (f j) := fun h2j =>
                Finset.disjoint_left.mp hdisj_12 hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2j⟩)
              have hnot3j : ¬ G.Adj w₃ (f j) := fun h3j => hhit1 ⟨h31, j, hj1, h3j⟩
              exact hno (hasIndep3_of_triple hw32 (hw_not_C w₃ hw₃ j).symm (hw_not_C w₂ hw₂ j).symm
                hnot32 hnot3j hnot2j)

/-- **Faudree–Schelp (1974) / Rosta (1973) Upper Bound `R(C_k, K_3) ≤ 2k - 1` (`∀ k ≥ 4`):**
every simple graph on `≥ 2k - 1` vertices contains either an injective `k`-cycle or a
`3`-independent set! -/
theorem ramsey_cycle_K3_upper {k : ℕ} (hk : 4 ≤ k) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      2 * k - 1 ≤ Fintype.card V → HasCycle G k ∨ HasIndep G 3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro V _ G hcard
    exact ramsey_C4_K3_upper G hcard
  | succ k hk ih =>
    intro V _ G hcard
    have hcard_eq : 2 * (k + 1) - 1 = 2 * k + 1 := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [hcard_eq] at hcard
    have hprev_card : 2 * k - 1 ≤ Fintype.card V := by
      have := Nat.sub_le (2 * k) 1
      linarith
    rcases ih G hprev_card with hcyc | hind
    · by_cases h3 : HasIndep G 3
      · exact Or.inr h3
      · exact Or.inl (ramsey_Ck_K3_step hk hcard h3 hcyc)
    · exact Or.inr hind

/-- Bondy–Erdős extremal graph `2 K_{k - 1}` on `Fin 2 × Fin (k - 1)` (`2k - 2` vertices). -/
def bondyErdosK3Graph (k : ℕ) : SimpleGraph (Fin 2 × Fin (k - 1)) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩

/-- **Peg Board #154+ Capstone (`Erdős #551` Exact `R(C_k, K_3) = 2k - 1` for ALL `k ≥ 4`):**
  1. **Tight Lower Bound:** `bondyErdosK3Graph k` has `2k - 2` vertices with NO `C_k` and NO `I_3`.
  2. **Matching Upper Bound:** EVERY finite simple graph on `≥ 2k - 1` vertices has `C_k` OR `I_3`! -/
theorem erdos_551_ramsey_cycle_K3_exact {k : ℕ} (hk : 4 ≤ k) :
    (Fintype.card (Fin 2 × Fin (k - 1)) = 2 * k - 2 ∧
     ¬ HasCycle (bondyErdosK3Graph k) k ∧
     ¬ HasIndep (bondyErdosK3Graph k) 3) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      2 * k - 1 ≤ Fintype.card V → HasCycle G k ∨ HasIndep G 3) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun V _ G hcard => ramsey_cycle_K3_upper hk G hcard⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have h1 : (k - 1) + 1 = k := Nat.sub_add_cancel (by linarith)
    have h2 : (2 * k - 2) + 2 = 2 * k := Nat.sub_add_cancel (by linarith)
    linarith
  · rintro ⟨f, hinj, hadj⟩
    have hk_pos : 0 < k := by linarith
    have hsame : ∀ t (ht : t < k), (f ⟨t, ht⟩).1 = (f ⟨0, hk_pos⟩).1 := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have ht_lt : t < k := Nat.lt_of_succ_lt ht
        have hstep := (hadj ⟨t, ht_lt⟩ hk_pos).1
        have hfin : (⟨(t + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨t + 1, ht⟩ :=
          Fin.ext (Nat.mod_eq_of_lt ht)
        rw [hfin] at hstep
        exact hstep.symm.trans (ih ht_lt)
    have hproj_inj : Function.Injective (fun i : Fin k => (f i).2) := fun i j hij =>
      hinj (Prod.ext ((hsame i.val i.isLt).trans (hsame j.val j.isLt).symm) hij)
    have hle := Fintype.card_le_of_injective _ hproj_inj
    rw [Fintype.card_fin, Fintype.card_fin] at hle
    have := Nat.sub_add_cancel (show 1 ≤ k by linarith)
    linarith
  · rintro ⟨g, hinj, hind⟩
    have hnot_inj : ¬ Function.Injective (fun i : Fin 3 => (g i).1) := by
      intro hfst
      have hle := Fintype.card_le_of_injective _ hfst
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      linarith
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hfst_eq, hij_ne⟩ := hnot_inj
    have hsnd_ne : (g i).2 ≠ (g j).2 := fun h => hij_ne (hinj (Prod.ext hfst_eq h))
    exact hind i j ⟨hfst_eq, hsnd_ne⟩

end ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades
