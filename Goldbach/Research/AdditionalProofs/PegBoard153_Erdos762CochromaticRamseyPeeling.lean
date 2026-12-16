import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #153 — Erdős Problem #762 (`erdos_762.variants.bounded_clique_number`, Erdős–Gimbel 1993)

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room formalization of
the bounded-clique chromatic vs. cochromatic inequality:
  1. **Constructive Pascal Ramsey Bound (`ramsey_clique_or_indep`):**
     Every finite simple graph `G` on `V` with `Nat.choose (r + s - 2) (r - 1) ≤ |V|`
     (`1 ≤ r`, `1 ≤ s`) contains either an `r`-clique or an `s`-independent set.
  2. **All-`n` Bounded-Clique Cochromatic Peeling (`erdos_762_bounded_clique_number`):**
     For every `n ≥ 3`, every finite `K_n`-free graph `G` with a cochromatic partition into
     `c` sets (each either a clique or an independent set) admits a proper graph coloring
     using at most `c + Nat.choose (2 * n - 3) (n - 1)` colors (`χ(G) ≤ z(G) + f(n)`).
  3. **Sharp Triangle-Free Bound (`erdos_762_triangle_free_sharp`):**
     For every finite triangle-free graph `G` (`G.CliqueFree 3`) with cochromatic partition
     size `c`, `G` is properly `(c + 1)`-colorable (`χ(G) ≤ z(G) + 1`)!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint30

open Finset

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A finite subset `S ⊆ V` is independent in `G` if no two vertices in `S` are adjacent. -/
def IsIndepFinset (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- A finite subset `S ⊆ V` is a clique in `G` if every two distinct vertices in `S` are adjacent. -/
def IsCliqueFinset (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

/-- A proper `k`-coloring of a finite subset `U ⊆ V` assigns colors in `Fin k` so adjacent
vertices in `U` receive distinct colors. -/
def ColorableOn (U : Finset V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ u ∈ U, f u < k) ∧ (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v)

/-- A cochromatic partition of `U ⊆ V` into `c` sets covers `U` by `a` independent sets and
`b` cliques with `a + b = c`. -/
def CochromaticOn (U : Finset V) (c : ℕ) : Prop :=
  ∃ (a b : ℕ) (I : Fin a → Finset V) (C : Fin b → Finset V),
    a + b = c ∧
    (∀ i, IsIndepFinset G (I i)) ∧
    (∀ j, IsCliqueFinset G (C j)) ∧
    ∀ u ∈ U, (∃ i, u ∈ I i) ∨ (∃ j, u ∈ C j)

end Definitions

variable {V : Type*} [DecidableEq V]

private lemma colorableOn_union_indep {G : SimpleGraph V} {U I : Finset V} {k : ℕ}
    (hI : IsIndepFinset G I) (hcol : ColorableOn G (U \ I) k) :
    ColorableOn G U (k + 1) := by
  classical
  obtain ⟨f, hf_lt, hf_adj⟩ := hcol
  refine ⟨fun v => if v ∈ I then k else f v, ?_, ?_⟩
  · intro u hu
    by_cases huI : u ∈ I
    · simp only [huI, ↓reduceIte]; linarith
    · simp only [huI, ↓reduceIte]
      exact Nat.lt_succ_of_lt (hf_lt u (Finset.mem_sdiff.mpr ⟨hu, huI⟩))
  · intro u hu v hv huv
    by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
    · exact (hI u huI v hvI huv).elim
    · simp only [huI, hvI, ↓reduceIte]
      exact ne_of_gt (hf_lt v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩))
    · simp only [huI, hvI, ↓reduceIte]
      exact ne_of_lt (hf_lt u (Finset.mem_sdiff.mpr ⟨hu, huI⟩))
    · simp only [huI, hvI, ↓reduceIte]
      exact hf_adj u (Finset.mem_sdiff.mpr ⟨hu, huI⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvI⟩) huv

private lemma colorableOn_card (G : SimpleGraph V) (U : Finset V) :
    ColorableOn G U U.card := by
  classical
  let e := U.equivFin
  refine ⟨fun v => if hv : v ∈ U then (e ⟨v, hv⟩).val else 0, ?_, ?_⟩
  · intro u hu
    simp only [hu, ↓reduceDIte]
    exact (e ⟨u, hu⟩).isLt
  · intro u hu v hv huv hEq
    simp only [hu, hv, ↓reduceDIte] at hEq
    have hfin : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Fin.ext hEq
    have hsub : (⟨u, hu⟩ : {x // x ∈ U}) = ⟨v, hv⟩ := e.injective hfin
    exact G.ne_of_adj huv (congrArg Subtype.val hsub)

omit [DecidableEq V] in
private lemma colorableOn_mono_k {G : SimpleGraph V} {U : Finset V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : ColorableOn G U k₁) : ColorableOn G U k₂ := by
  obtain ⟨f, hlt, hadj⟩ := h
  exact ⟨f, fun u hu => lt_of_lt_of_le (hlt u hu) hk, hadj⟩

-- ============================================================================
-- Section 1: Constructive Pascal Ramsey Theorem (`R(r, s) ≤ C(r + s - 2, r - 1)`)
-- ============================================================================

/-- **Pascal Ramsey Bound:**
for every `r ≥ 1`, `s ≥ 1`, and finite subset `U ⊆ V` with `Nat.choose (r + s - 2) (r - 1) ≤ U.card`,
`U` contains either an `r`-clique or an `s`-independent set in `G`. -/
theorem ramsey_clique_or_indep (G : SimpleGraph V) :
    ∀ (t r s : ℕ), r + s = t → 1 ≤ r → 1 ≤ s →
      ∀ U : Finset V, Nat.choose (r + s - 2) (r - 1) ≤ U.card →
        (∃ K ⊆ U, K.card = r ∧ IsCliqueFinset G K) ∨
        (∃ I ⊆ U, I.card = s ∧ IsIndepFinset G I) := by
  classical
  intro t
  induction t with
  | zero =>
    intro r s hsum hr _
    linarith
  | succ t ih =>
    intro r s hsum hr hs U hcard
    rcases eq_or_lt_of_le hr with rfl | hr2
    · -- `r = 1`: any single vertex is a 1-clique
      have hpos : 0 < U.card := by
        have hc : Nat.choose (1 + s - 2) 0 = 1 := Nat.choose_zero_right _
        rw [Nat.sub_self, hc] at hcard
        linarith
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
      intro x hx y hy hne
      rw [Finset.mem_singleton] at hx hy
      exact (hne (hx.trans hy.symm)).elim
    · rcases eq_or_lt_of_le hs with rfl | hs2
      · -- `s = 1`: any single vertex is a 1-independent set
        have hpos : 0 < U.card := by
          have hc : Nat.choose (r + 1 - 2) (r - 1) = 1 := by
            have h1 : r + 1 - 2 = r - 1 := by
              cases r with
              | zero => linarith
              | succ k => simp
            rw [h1, Nat.choose_self]
          rw [hc] at hcard
          linarith
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
        intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        rw [hx, hy] at hxy
        exact G.ne_of_adj hxy rfl
      · -- `r ≥ 2`, `s ≥ 2`: split `U \ {v}` into neighbors `N` and non-neighbors `M`
        have hr1 : 1 ≤ r - 1 := Nat.le_sub_one_of_lt hr2
        have hs1 : 1 ≤ s - 1 := Nat.le_sub_one_of_lt hs2
        have hpascal : Nat.choose (r + s - 2) (r - 1) =
            Nat.choose (r - 1 + s - 2) (r - 1 - 1) + Nat.choose (r + (s - 1) - 2) (r - 1) := by
          have h1 : r + s - 2 = (r + s - 3) + 1 := by
            have : 3 ≤ r + s := by linarith
            exact (Nat.sub_add_cancel (show 1 ≤ r + s - 2 by
              have h4 : 4 ≤ r + s := by linarith
              exact Nat.le_sub_of_add_le (by linarith))).symm.trans (by
                have : r + s - 2 - 1 = r + s - 3 := rfl
                rw [this])
          have h2 : r - 1 = (r - 2) + 1 := by
            have : 2 ≤ r := hr2
            exact (Nat.sub_add_cancel (Nat.le_sub_one_of_lt hr2)).symm.trans (by rfl)
          have h3 : r - 1 + s - 2 = r + s - 3 := by
            have := Nat.sub_add_cancel (le_of_lt hr2)
            have : r - 1 + s = r + s - 1 := by
              rw [Nat.sub_add_comm (le_of_lt hr2)]
            rw [this]
            rfl
          have h4 : r + (s - 1) - 2 = r + s - 3 := by
            have : r + (s - 1) = r + s - 1 := by
              rw [← Nat.add_sub_assoc (le_of_lt hs2)]
            rw [this]
            rfl
          have h5 : r - 1 - 1 = r - 2 := rfl
          rw [h3, h4, h5, h1, h2, Nat.choose_succ_succ]
        have hpos_c1 : 0 < Nat.choose (r - 1 + s - 2) (r - 1 - 1) :=
          Nat.choose_pos (by
            have h1 := Nat.sub_add_cancel (le_of_lt hr2)
            have h2 := Nat.sub_add_cancel (le_of_lt hs2)
            have h3 := Nat.sub_add_cancel hr1
            have : r - 1 - 1 + 2 ≤ r - 1 + s := by linarith
            exact Nat.le_sub_of_add_le this)
        have hpos_c2 : 0 < Nat.choose (r + (s - 1) - 2) (r - 1) :=
          Nat.choose_pos (by
            have h1 := Nat.sub_add_cancel (le_of_lt hr2)
            have h2 := Nat.sub_add_cancel (le_of_lt hs2)
            have : r - 1 + 2 ≤ r + (s - 1) := by linarith
            exact Nat.le_sub_of_add_le this)
        have hU_pos : 0 < U.card := by linarith
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hU_pos
        let U' := U.erase v
        let N := U'.filter (fun w => G.Adj v w)
        let M := U'.filter (fun w => ¬ G.Adj v w)
        have hpart : N.card + M.card = U'.card := by
          have hdisj : Disjoint N M := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
          have hunion : N ∪ M = U' := by
            ext w
            simp only [N, M, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun hw => by
              by_cases ha : G.Adj v w
              · exact Or.inl ⟨hw, ha⟩
              · exact Or.inr ⟨hw, ha⟩⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hU'_card : U'.card + 1 = U.card := by
          rw [Finset.card_erase_of_mem hv]
          exact Nat.sub_add_cancel hU_pos
        have hbranch : Nat.choose (r - 1 + s - 2) (r - 1 - 1) ≤ N.card ∨
            Nat.choose (r + (s - 1) - 2) (r - 1) ≤ M.card := by
          by_contra hboth
          push Not at hboth
          linarith
        rcases hbranch with hN | hM
        · have hsum' : (r - 1) + s = t := by
            have := Nat.sub_add_cancel (le_of_lt hr2)
            linarith
          rcases ih (r - 1) s hsum' hr1 hs N hN with ⟨K, hKN, hKcard, hKclq⟩ | ⟨I, hIN, hIcard, hIind⟩
          · left
            have hvK : v ∉ K := fun hmem =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hKN hmem)).1).1 rfl
            refine ⟨insert v K, ?_, ?_, ?_⟩
            · exact Finset.insert_subset hv (hKN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v U)))
            · rw [Finset.card_insert_of_notMem hvK, hKcard]
              exact Nat.sub_add_cancel (le_of_lt hr2)
            · intro x hx y hy hne
              rcases Finset.mem_insert.mp hx with rfl | hxK <;>
                rcases Finset.mem_insert.mp hy with rfl | hyK
              · exact (hne rfl).elim
              · exact (Finset.mem_filter.mp (hKN hyK)).2
              · exact G.symm.1 _ _ (Finset.mem_filter.mp (hKN hxK)).2
              · exact hKclq x hxK y hyK hne
          · right
            exact ⟨I, hIN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v U)), hIcard, hIind⟩
        · have hsum' : r + (s - 1) = t := by
            have := Nat.sub_add_cancel (le_of_lt hs2)
            linarith
          rcases ih r (s - 1) hsum' hr hs1 M hM with ⟨K, hKM, hKcard, hKclq⟩ | ⟨I, hIM, hIcard, hIind⟩
          · left
            exact ⟨K, hKM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v U)), hKcard, hKclq⟩
          · right
            have hvI : v ∉ I := fun hmem =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hIM hmem)).1).1 rfl
            refine ⟨insert v I, ?_, ?_, ?_⟩
            · exact Finset.insert_subset hv (hIM.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v U)))
            · rw [Finset.card_insert_of_notMem hvI, hIcard]
              exact Nat.sub_add_cancel (le_of_lt hs2)
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxI <;>
                rcases Finset.mem_insert.mp hy with rfl | hyI
              · exact G.ne_of_adj hxy rfl
              · exact (Finset.mem_filter.mp (hIM hyI)).2 hxy
              · exact (Finset.mem_filter.mp (hIM hxI)).2 (G.symm.1 _ _ hxy)
              · exact hIind x hxI y hyI hxy

-- ============================================================================
-- Section 2: All-`n` Bounded-Clique Cochromatic Peeling (`Erdős Problem #762`)
-- ============================================================================

/-- Ramsey peeling on a `K_n`-free subset `U`: if `U.card ≤ (n - 1) * b`, then `U` is properly
colorable in at most `b + Nat.choose (2 * n - 3) (n - 1)` colors! -/
theorem cliqueFree_colorable_of_card_le (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n)
    (hcf : ∀ K : Finset V, K.card = n → ¬ IsCliqueFinset G K) :
    ∀ m : ℕ, ∀ U : Finset V, U.card ≤ m →
      ∃ k : ℕ, ColorableOn G U k ∧
        (n - 1) * k ≤ m + (n - 1) * Nat.choose (2 * n - 3) (n - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hU
    let R := Nat.choose (2 * n - 3) (n - 1)
    by_cases hm : U.card < R
    · refine ⟨R, colorableOn_mono_k (le_of_lt hm) (colorableOn_card G U), ?_⟩
      linarith
    · have hge : R ≤ U.card := Nat.le_of_not_lt hm
      have hr1 : 1 ≤ n := by linarith
      have hs1 : 1 ≤ n - 1 := by
        have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
        linarith
      have harg : n + (n - 1) - 2 = 2 * n - 3 := by
        have h1 := Nat.sub_add_cancel (show 1 ≤ n by linarith)
        have h2 : n + (n - 1) = 2 * n - 1 := by
          have : 2 * n = n + n := by ring
          rw [this, ← Nat.add_sub_assoc (show 1 ≤ n by linarith)]
        rw [h2]
        rfl
      have hram := ramsey_clique_or_indep G (n + (n - 1)) n (n - 1) rfl hr1 hs1 U (harg.symm ▸ hge)
      rcases hram with ⟨K, _, hKcard, hKclq⟩ | ⟨I, hIU, hIcard, hIind⟩
      · exact (hcf K hKcard hKclq).elim
      · have hIpos : 0 < n - 1 := by
          have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
          linarith
        have hsub : (U \ I).card = U.card - (n - 1) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIU, hIcard]
        have hm_pos : n - 1 ≤ m := by
          have : I.card ≤ U.card := Finset.card_le_card hIU
          linarith
        have hm' : m - (n - 1) < m := Nat.sub_lt (by linarith) hIpos
        have hU' : (U \ I).card ≤ m - (n - 1) := by
          rw [hsub]
          exact Nat.sub_le_sub_right hU (n - 1)
        obtain ⟨k', hcol', hbound'⟩ := ih (m - (n - 1)) hm' (U \ I) hU'
        refine ⟨k' + 1, colorableOn_union_indep hIind hcol', ?_⟩
        have hadd := Nat.sub_add_cancel hm_pos
        have hmul : (n - 1) * (k' + 1) = (n - 1) * k' + (n - 1) := by ring
        linarith

/-- **Peg Board #153 Main Theorem (`Erdős Problem #762 :: erdos_762.variants.bounded_clique_number`):**
for every `n ≥ 3`, every finite `K_n`-free simple graph `G` with a cochromatic partition of
`U` into `c` sets admits a proper coloring of `U` with at most `c + C(2n - 3, n - 1)` colors! -/
theorem erdos_762_bounded_clique_number (G : SimpleGraph V) {n c : ℕ} (hn : 3 ≤ n)
    (hcf : ∀ K : Finset V, K.card = n → ¬ IsCliqueFinset G K)
    {U : Finset V} (hco : CochromaticOn G U c) :
    ColorableOn G U (c + Nat.choose (2 * n - 3) (n - 1)) := by
  classical
  obtain ⟨a, b, I, C, hab, hI, hC, hcov⟩ := hco
  -- Union of the `b` clique classes `U_C` inside `U`
  let UC := U.filter (fun u => ∃ j, u ∈ C j)
  have hC_le : ∀ j : Fin b, (C j).card ≤ n - 1 := by
    intro j
    by_contra hgt
    have hge : n ≤ (C j).card := by
      have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
      linarith
    obtain ⟨K, hKC, hKcard⟩ := Finset.exists_subset_card_eq hge
    exact hcf K hKcard (fun x hx y hy hne => hC j x (hKC hx) y (hKC hy) hne)
  have hUC_sub : UC ⊆ Finset.univ.biUnion C := by
    intro u hu
    obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hUC_card : UC.card ≤ (n - 1) * b := by
    calc UC.card ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hUC_sub
      _ ≤ ∑ j : Fin b, (C j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin b, (n - 1) := Finset.sum_le_sum (fun j _ => hC_le j)
      _ = b * (n - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (n - 1) * b := Nat.mul_comm _ _
  obtain ⟨kC, hcolC, hkC_bound⟩ :=
    cliqueFree_colorable_of_card_le G hn hcf ((n - 1) * b) UC hUC_card
  have hn1_pos : 0 < n - 1 := by
    have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
    linarith
  have hkC_le : kC ≤ b + Nat.choose (2 * n - 3) (n - 1) := by
    have hmul : (n - 1) * kC ≤ (n - 1) * (b + Nat.choose (2 * n - 3) (n - 1)) := by
      rw [mul_add]; exact hkC_bound
    exact Nat.le_of_mul_le_mul_left hmul hn1_pos
  have hcolC' : ColorableOn G UC (b + Nat.choose (2 * n - 3) (n - 1)) :=
    colorableOn_mono_k hkC_le hcolC
  -- Now color the remaining `a` independent sets with `a` extra colors!
  obtain ⟨fC, hfC_lt, hfC_adj⟩ := hcolC'
  let Bcol := b + Nat.choose (2 * n - 3) (n - 1)
  have hBcol : Bcol = b + Nat.choose (2 * n - 3) (n - 1) := rfl
  let hchoice : ∀ u : V, (∃ i : Fin a, u ∈ I i) → Fin a := fun u h =>
    (Finset.univ.filter (fun i : Fin a => u ∈ I i)).min'
      (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hchoice_mem : ∀ u (h : ∃ i : Fin a, u ∈ I i), u ∈ I (hchoice u h) := fun u h => by
    have hne : (Finset.univ.filter (fun i : Fin a => u ∈ I i)).Nonempty :=
      let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i : Fin a => u ∈ I i)) hne)).2
  refine ⟨fun u => if huC : u ∈ UC then fC u
      else if hIex : ∃ i : Fin a, u ∈ I i then Bcol + (hchoice u hIex).val else 0, ?_, ?_⟩
  · intro u hu
    by_cases huC : u ∈ UC
    · simp only [huC, ↓reduceDIte]
      have := hfC_lt u huC
      linarith
    · have hIex : ∃ i : Fin a, u ∈ I i := by
        rcases hcov u hu with h | h
        · exact h
        · exact (huC (Finset.mem_filter.mpr ⟨hu, h⟩)).elim
      simp only [huC, hIex, ↓reduceDIte]
      have hlt := (hchoice u hIex).isLt
      linarith
  · intro u hu v hv huv
    by_cases huC : u ∈ UC <;> by_cases hvC : v ∈ UC
    · simp only [huC, hvC, ↓reduceDIte]
      exact hfC_adj u huC v hvC huv
    · have hvI : ∃ i : Fin a, v ∈ I i := (hcov v hv).resolve_right (fun h => hvC (Finset.mem_filter.mpr ⟨hv, h⟩))
      simp only [huC, hvC, hvI, ↓reduceDIte]
      have := hfC_lt u huC
      linarith
    · have huI : ∃ i : Fin a, u ∈ I i := (hcov u hu).resolve_right (fun h => huC (Finset.mem_filter.mpr ⟨hu, h⟩))
      simp only [huC, hvC, huI, ↓reduceDIte]
      have := hfC_lt v hvC
      linarith
    · have huI : ∃ i : Fin a, u ∈ I i := (hcov u hu).resolve_right (fun h => huC (Finset.mem_filter.mpr ⟨hu, h⟩))
      have hvI : ∃ i : Fin a, v ∈ I i := (hcov v hv).resolve_right (fun h => hvC (Finset.mem_filter.mpr ⟨hv, h⟩))
      simp only [huC, hvC, huI, hvI, ↓reduceDIte]
      intro hEq
      have hidx : hchoice u huI = hchoice v hvI := Fin.ext (Nat.add_left_cancel hEq)
      have hu_mem : u ∈ I (hchoice u huI) := hchoice_mem u huI
      have hv_mem : v ∈ I (hchoice u huI) := hidx ▸ hchoice_mem v hvI
      exact hI (hchoice u huI) u hu_mem v hv_mem huv

-- ============================================================================
-- Section 3: Sharp Triangle-Free Cochromatic Bound (`χ(G) ≤ z(G) + 1`)
-- ============================================================================

/-- Sharp triangle-free peeling: every triangle-free finite vertex set `U` admits a proper
coloring in `k` colors with `2 * k ≤ U.card + 2`! -/
theorem triangleFree_colorable_half_add_one (G : SimpleGraph V)
    (hcf : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    ∀ m : ℕ, ∀ U : Finset V, U.card ≤ m →
      ∃ k : ℕ, ColorableOn G U k ∧ 2 * k ≤ m + 2 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hU
    by_cases hbig : ∃ v ∈ U, 2 ≤ (U.filter (fun w => G.Adj v w)).card
    · obtain ⟨v, _, hdeg⟩ := hbig
      let N := U.filter (fun w => G.Adj v w)
      have hN_ind : IsIndepFinset G N := by
        intro x hx y hy hxy
        exact hcf x v y (G.symm.1 _ _ (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2 hxy
      have hNU : N ⊆ U := Finset.filter_subset _ _
      have hsub : (U \ N).card = U.card - N.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNU]
      have hm2 : 2 ≤ m := by
        have := Finset.card_le_card hNU
        linarith
      have hm' : m - 2 < m := Nat.sub_lt (by linarith) (by norm_num)
      have hU' : (U \ N).card ≤ m - 2 := by
        rw [hsub]
        have h1 : U.card - N.card ≤ U.card - 2 := Nat.sub_le_sub_left hdeg U.card
        exact h1.trans (Nat.sub_le_sub_right hU 2)
      obtain ⟨k', hcol', hbound'⟩ := ih (m - 2) hm' (U \ N) hU'
      refine ⟨k' + 1, colorableOn_union_indep hN_ind hcol', ?_⟩
      have := Nat.sub_add_cancel hm2
      linarith
    · -- Every vertex in `U` has degree ≤ 1 inside `U` -> `G[U]` is 2-colorable!
      push Not at hbig
      by_cases hm2 : m < 2
      · refine ⟨m, colorableOn_mono_k hU (colorableOn_card G U), by linarith⟩
      · -- Pick one representative from each component (`≤ 1` neighbor each): color min-index 0, partner 1!
        let e := U.equivFin
        refine ⟨2, ⟨fun u => if hu : u ∈ U then
            if ∃ w : U, G.Adj u w.val ∧ (e w).val < (e ⟨u, hu⟩).val then 1 else 0
            else 0, ?_, ?_⟩, by linarith⟩
        · intro u hu
          simp only [hu, ↓reduceDIte]
          split <;> norm_num
        · intro u hu v hv huv hEq
          simp only [hu, hv, ↓reduceDIte] at hEq
          have hne_val : (e ⟨u, hu⟩).val ≠ (e ⟨v, hv⟩).val := fun h =>
            G.ne_of_adj huv (congrArg Subtype.val (e.injective (Fin.ext h)))
          have huniq : ∀ x ∈ U, ∀ y₁ ∈ U, ∀ y₂ ∈ U, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ := by
            intro x hx y₁ hy₁ y₂ hy₂ h1 h2
            by_contra hne
            have hsub2 : ({y₁, y₂} : Finset V) ⊆ U.filter (fun w => G.Adj x w) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact Finset.mem_filter.mpr ⟨hy₁, h1⟩
              · rw [Finset.mem_singleton.mp hz]
                exact Finset.mem_filter.mpr ⟨hy₂, h2⟩
            have hc2 : 2 ≤ (U.filter (fun w => G.Adj x w)).card := by
              have := Finset.card_le_card hsub2
              rwa [Finset.card_pair hne] at this
            exact (hbig x hx).not_ge hc2
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hv_ex : ∃ w : U, G.Adj v w.val ∧ (e w).val < (e ⟨v, hv⟩).val :=
              ⟨⟨u, hu⟩, G.symm.1 _ _ huv, hlt⟩
            have hu_nex : ¬ ∃ w : U, G.Adj u w.val ∧ (e w).val < (e ⟨u, hu⟩).val := by
              rintro ⟨⟨w, hw⟩, huw, hltw⟩
              have hwv : w = v := huniq u hu w hw v hv huw huv
              subst hwv
              linarith
            simp only [hv_ex, hu_nex, ↓reduceIte] at hEq
            norm_num at hEq
          · have hu_ex : ∃ w : U, G.Adj u w.val ∧ (e w).val < (e ⟨u, hu⟩).val :=
              ⟨⟨v, hv⟩, huv, hgt⟩
            have hv_nex : ¬ ∃ w : U, G.Adj v w.val ∧ (e w).val < (e ⟨v, hv⟩).val := by
              rintro ⟨⟨w, hw⟩, hvw, hltw⟩
              have hwu : w = u := huniq v hv w hw u hu hvw (G.symm.1 _ _ huv)
              subst hwu
              linarith
            simp only [hu_ex, hv_nex, ↓reduceIte] at hEq
            norm_num at hEq

/-- **Sharp Triangle-Free Cochromatic Theorem (`Erdős Problem #762`, `n = 3`):**
every finite triangle-free graph `G` with cochromatic partition size `c` is properly
`(c + 1)`-colorable (`χ(G) ≤ z(G) + 1`, beating Erdős–Gimbel's `z(G) + 2`!). -/
theorem erdos_762_triangle_free_sharp (G : SimpleGraph V)
    (hcf : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w)
    {U : Finset V} {c : ℕ} (hco : CochromaticOn G U c) :
    ColorableOn G U (c + 1) := by
  classical
  obtain ⟨a, b, I, C, hab, hI, hC, hcov⟩ := hco
  let UC := U.filter (fun u => ∃ j, u ∈ C j)
  have hC_le : ∀ j : Fin b, (C j).card ≤ 2 := by
    intro j
    by_contra hgt
    obtain ⟨K, hKC, hKcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (C j).card by linarith)
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :
        ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      have h1 : 0 < K.card := by linarith
      obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
      have h2 : 0 < (K.erase x).card := by rw [Finset.card_erase_of_mem hx, hKcard]; norm_num
      obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
      have h3 : 0 < ((K.erase x).erase y).card := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hKcard]; norm_num
      obtain ⟨z, hz⟩ := Finset.card_pos.mp h3
      obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hzK⟩ := Finset.mem_erase.mp hz'
      obtain ⟨hyx, hyK⟩ := Finset.mem_erase.mp hy
      exact ⟨x, hx, y, hyK, z, hzK, hyx.symm, hzx.symm, hzy.symm⟩
    exact hcf x y z (hC j x (hKC hx) y (hKC hy) hxy) (hC j y (hKC hy) z (hKC hz) hyz)
      (hC j x (hKC hx) z (hKC hz) hxz)
  have hUC_card : UC.card ≤ 2 * b := by
    have hsub : UC ⊆ Finset.univ.biUnion C := fun u hu => by
      obtain ⟨_, j, hj⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
    calc UC.card ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin b, (C j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin b, 2 := Finset.sum_le_sum (fun j _ => hC_le j)
      _ = 2 * b := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  obtain ⟨kC, hcolC, hkC⟩ := triangleFree_colorable_half_add_one G hcf (2 * b) UC hUC_card
  have hkC_le : kC ≤ b + 1 := by linarith
  obtain ⟨fC, hfC_lt, hfC_adj⟩ := colorableOn_mono_k hkC_le hcolC
  let hchoice : ∀ u : V, (∃ i : Fin a, u ∈ I i) → Fin a := fun u h =>
    (Finset.univ.filter (fun i : Fin a => u ∈ I i)).min'
      (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hchoice_mem : ∀ u (h : ∃ i : Fin a, u ∈ I i), u ∈ I (hchoice u h) := fun u h => by
    have hne : (Finset.univ.filter (fun i : Fin a => u ∈ I i)).Nonempty :=
      let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i : Fin a => u ∈ I i)) hne)).2
  refine ⟨fun u => if huC : u ∈ UC then fC u
      else if hIex : ∃ i : Fin a, u ∈ I i then (b + 1) + (hchoice u hIex).val else 0, ?_, ?_⟩
  · intro u hu
    by_cases huC : u ∈ UC
    · simp only [huC, ↓reduceDIte]; have := hfC_lt u huC; linarith
    · have hIex : ∃ i : Fin a, u ∈ I i := (hcov u hu).resolve_right (fun h => huC (Finset.mem_filter.mpr ⟨hu, h⟩))
      simp only [huC, hIex, ↓reduceDIte]; have := (hchoice u hIex).isLt; linarith
  · intro u hu v hv huv
    by_cases huC : u ∈ UC <;> by_cases hvC : v ∈ UC
    · simp only [huC, hvC, ↓reduceDIte]; exact hfC_adj u huC v hvC huv
    · have hvI : ∃ i : Fin a, v ∈ I i := (hcov v hv).resolve_right (fun h => hvC (Finset.mem_filter.mpr ⟨hv, h⟩))
      simp only [huC, hvC, hvI, ↓reduceDIte]; have := hfC_lt u huC; linarith
    · have huI : ∃ i : Fin a, u ∈ I i := (hcov u hu).resolve_right (fun h => huC (Finset.mem_filter.mpr ⟨hu, h⟩))
      simp only [huC, hvC, huI, ↓reduceDIte]; have := hfC_lt v hvC; linarith
    · have huI : ∃ i : Fin a, u ∈ I i := (hcov u hu).resolve_right (fun h => huC (Finset.mem_filter.mpr ⟨hu, h⟩))
      have hvI : ∃ i : Fin a, v ∈ I i := (hcov v hv).resolve_right (fun h => hvC (Finset.mem_filter.mpr ⟨hv, h⟩))
      simp only [huC, hvC, huI, hvI, ↓reduceDIte]
      intro hEq
      have hidx : hchoice u huI = hchoice v hvI := Fin.ext (Nat.add_left_cancel hEq)
      exact hI (hchoice u huI) u (hchoice_mem u huI) v (hidx ▸ hchoice_mem v hvI) huv

end ExactFlickerTheorem.Research.PegBoardSprint30
