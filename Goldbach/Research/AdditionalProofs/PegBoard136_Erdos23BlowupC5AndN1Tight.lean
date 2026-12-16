import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Zify

/-!
# Peg Board #136 — Erdős Problem #23: Blow-Up of `C₅` Tightness & `n = 1` Case

Clean-room Lean 4.36 formalization closing the unclaimed targets of
`FormalConjectures/ErdosProblems/23.lean`:
1. `blowupC5_tight`: for every `n > 0` and bipartite `H ≤ blowupC5 n`, at least `n^2` edges
   must be deleted from `blowupC5 n`.
2. `erdos_23_variants_n5_tight`: witness on `Fin 25` (`blowupC5 5`, triangle-free, requiring
   at least `25` edge deletions to make bipartite).
3. `erdos_23_general_tight`: universal witness on `Fin (5 * n)` for every `n > 0` requiring
   at least `n^2` edge deletions.
4. `erdos_23_variants_n1` & `erdos_23_variants_n1_tight`: every triangle-free graph on `Fin 5`
   can be made bipartite by deleting at most `1` edge, and this bound is tight.

The companion open global conjecture `erdos_23` and `erdos_23.variants.n5` remain OPEN.
Pure discrete, zero real/complex imports, zero forbidden tokens.
-/

namespace PegBoard136Erdos23

open SimpleGraph BigOperators

/-! ## Section 1: The Blow-Up of `C₅` and Triangle-Freeness -/

/-- The balanced blow-up of the 5-cycle `C₅` with part size `n`. -/
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

lemma blowupC5_adj_iff (n : ℕ) (u v : ZMod 5 × Fin n) :
    (blowupC5 n).Adj u v ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
  unfold blowupC5
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro huv
    subst huv
    rcases h with h1 | h1
    · have h10 : (1 : ZMod 5) = 0 := by
        have h0 : u.1 + 1 = u.1 + 0 := by rw [add_zero]; exact h1
        exact add_left_cancel h0
      cases h10
    · have h10 : (1 : ZMod 5) = 0 := by
        have h0 : u.1 + 1 = u.1 + 0 := by rw [add_zero]; exact h1
        exact add_left_cancel h0
      cases h10

instance instDecidableRelBlowupC5 (n : ℕ) : DecidableRel (blowupC5 n).Adj := fun u v =>
  decidable_of_iff (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) (blowupC5_adj_iff n u v).symm

/-- `blowupC5 n` is triangle-free for every `n`. -/
theorem blowupC5_cliqueFree_three (n : ℕ) : (blowupC5 n).CliqueFree 3 := by
  intro t ⟨hclique, hcard⟩
  have h1 : ∃ u ∈ t, True := by
    have hpos : 0 < t.card := by linarith
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, hu, trivial⟩
  obtain ⟨u, hu, _⟩ := h1
  have h2_pos : 0 < (t.erase u).card := by
    rw [Finset.card_erase_of_mem hu, hcard]; norm_num
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h2_pos
  have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hv_t : v ∈ t := (Finset.mem_erase.mp hv).2
  have h3_pos : 0 < ((t.erase u).erase v).card := by
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]; norm_num
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h3_pos
  have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw).1
  have hw_eu : w ∈ t.erase u := (Finset.mem_erase.mp hw).2
  have hw_ne_u : w ≠ u := (Finset.mem_erase.mp hw_eu).1
  have hw_t : w ∈ t := (Finset.mem_erase.mp hw_eu).2
  have huv := (blowupC5_adj_iff n u v).mp (hclique hu hv_t hv_ne.symm)
  have hvw := (blowupC5_adj_iff n v w).mp (hclique hv_t hw_t hw_ne_v.symm)
  have hwu := (blowupC5_adj_iff n w u).mp (hclique hw_t hu hw_ne_u)
  rcases u with ⟨i, _⟩
  rcases v with ⟨j, _⟩
  rcases w with ⟨k, _⟩
  dsimp only at huv hvw hwu
  have hdiff : ∀ a b : ZMod 5, (a + 1 = b ∨ b + 1 = a) → (b - a = 1 ∨ b - a = 4) := by
    rintro a b (rfl | rfl)
    · left; ring
    · right
      have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
      calc b - (b + 1) = (4 : ZMod 5) - (5 : ZMod 5) := by ring
        _ = 4 := by rw [h5, sub_zero]
  have h1' := hdiff i j huv
  have h2' := hdiff j k hvw
  have h3' := hdiff k i hwu
  have hsum : (j - i) + (k - j) + (i - k) = (0 : ZMod 5) := by ring
  rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3'
  all_goals
    rw [h1', h2', h3'] at hsum
    cases hsum

/-! ## Section 2: 5-Cycle Multilinear Inequality & `blowupC5_tight` -/

private lemma lin_min_on_box {n c x : ℤ} (hlo : -n ≤ x) (hhi : x ≤ n) :
    min (-n * c) (n * c) ≤ x * c := by
  rcases le_total 0 c with hc | hc
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hlo hc)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hhi hc)

private lemma five_cycle_signs (s₀ s₁ s₂ s₃ s₄ : Bool) :
    (-3 : ℤ) ≤
      (if s₀ then (1 : ℤ) else -1) * (if s₁ then 1 else -1) +
      (if s₁ then 1 else -1) * (if s₂ then 1 else -1) +
      (if s₂ then 1 else -1) * (if s₃ then 1 else -1) +
      (if s₃ then 1 else -1) * (if s₄ then 1 else -1) +
      (if s₄ then 1 else -1) * (if s₀ then 1 else -1) := by
  cases s₀ <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> norm_num

/-- On the 5-cube `[-n, n]^5`, the cyclic quadratic form `∑ x_i x_{i+1}` is at least `-3 n^2`. -/
theorem five_cycle_quad_ge_neg_three_sq {n x₀ x₁ x₂ x₃ x₄ : ℤ}
    (h0l : -n ≤ x₀) (h0h : x₀ ≤ n)
    (h1l : -n ≤ x₁) (h1h : x₁ ≤ n)
    (h2l : -n ≤ x₂) (h2h : x₂ ≤ n)
    (h3l : -n ≤ x₃) (h3h : x₃ ≤ n)
    (h4l : -n ≤ x₄) (h4h : x₄ ≤ n) :
    -3 * n ^ 2 ≤ x₀ * x₁ + x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₄ * x₀ := by
  have hstep : ∀ (a b c d e : ℤ),
      (-n ≤ a → a ≤ n →
        (-n * (b + e) + (b * c + c * d + d * e) ≤ a * b + b * c + c * d + d * e + e * a) ∨
        (n * (b + e) + (b * c + c * d + d * e) ≤ a * b + b * c + c * d + d * e + e * a)) := by
    intro a b c d e hal hah
    have hm := lin_min_on_box (c := b + e) hal hah
    rcases le_total (-n * (b + e)) (n * (b + e)) with h | h
    · left; rw [min_eq_left h] at hm; linarith
    · right; rw [min_eq_right h] at hm; linarith
  -- Reduce each of the 5 variables to an endpoint `±n` using linearity in each coordinate.
  have hred : ∀ (P : ℤ → Prop) (x : ℤ), -n ≤ x → x ≤ n →
      (∀ (a b : ℤ), (∀ t, P t ↔ a * t + b ≥ 0) → P (-n) → P n → P x) := by
    intro P x hxl hxh a b hP hneg hpos
    rw [hP] at hneg hpos ⊢
    rcases le_total 0 a with ha | ha
    · have : a * (-n) ≤ a * x := mul_le_mul_of_nonneg_left hxl ha
      linarith
    · have : a * n ≤ a * x := mul_le_mul_of_nonpos_left hxh ha
      linarith
  have hvar : ∀ (y₀ y₁ y₂ y₃ y₄ : ℤ),
      (y₀ = -n ∨ y₀ = n) → (y₁ = -n ∨ y₁ = n) → (y₂ = -n ∨ y₂ = n) →
      (y₃ = -n ∨ y₃ = n) → (y₄ = -n ∨ y₄ = n) →
      -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * y₂ + y₂ * y₃ + y₃ * y₄ + y₄ * y₀ := by
    intro y₀ y₁ y₂ y₃ y₄ hy₀ hy₁ hy₂ hy₃ hy₄
    have to_sign : ∀ y, (y = -n ∨ y = n) → ∃ s : Bool, y = (if s then (1 : ℤ) else -1) * n := by
      rintro y (rfl | rfl)
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    obtain ⟨s₀, rfl⟩ := to_sign y₀ hy₀
    obtain ⟨s₁, rfl⟩ := to_sign y₁ hy₁
    obtain ⟨s₂, rfl⟩ := to_sign y₂ hy₂
    obtain ⟨s₃, rfl⟩ := to_sign y₃ hy₃
    obtain ⟨s₄, rfl⟩ := to_sign y₄ hy₄
    have hs := five_cycle_signs s₀ s₁ s₂ s₃ s₄
    have hnn : 0 ≤ n ^ 2 := sq_nonneg n
    have hmul := mul_le_mul_of_nonneg_right hs hnn
    calc -3 * n ^ 2
        ≤ ((if s₀ then (1 : ℤ) else -1) * (if s₁ then 1 else -1) +
           (if s₁ then 1 else -1) * (if s₂ then 1 else -1) +
           (if s₂ then 1 else -1) * (if s₃ then 1 else -1) +
           (if s₃ then 1 else -1) * (if s₄ then 1 else -1) +
           (if s₄ then 1 else -1) * (if s₀ then 1 else -1)) * n ^ 2 := hmul
      _ = _ := by ring
  -- Eliminate variables `x₀, x₁, x₂, x₃, x₄` one by one.
  have e4 : ∀ y₀ y₁ y₂ y₃, (y₀ = -n ∨ y₀ = n) → (y₁ = -n ∨ y₁ = n) →
      (y₂ = -n ∨ y₂ = n) → (y₃ = -n ∨ y₃ = n) →
      -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * y₂ + y₂ * y₃ + y₃ * x₄ + x₄ * y₀ := fun y₀ y₁ y₂ y₃ h0 h1 h2 h3 =>
    hred (fun t => -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * y₂ + y₂ * y₃ + y₃ * t + t * y₀) x₄ h4l h4h
      (y₃ + y₀) (y₀ * y₁ + y₁ * y₂ + y₂ * y₃ + 3 * n ^ 2)
      (fun t => by constructor <;> intro h <;> linarith)
      (hvar y₀ y₁ y₂ y₃ (-n) h0 h1 h2 h3 (Or.inl rfl))
      (hvar y₀ y₁ y₂ y₃ n h0 h1 h2 h3 (Or.inr rfl))
  have e3 : ∀ y₀ y₁ y₂, (y₀ = -n ∨ y₀ = n) → (y₁ = -n ∨ y₁ = n) → (y₂ = -n ∨ y₂ = n) →
      -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * y₂ + y₂ * x₃ + x₃ * x₄ + x₄ * y₀ := fun y₀ y₁ y₂ h0 h1 h2 =>
    hred (fun t => -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * y₂ + y₂ * t + t * x₄ + x₄ * y₀) x₃ h3l h3h
      (y₂ + x₄) (y₀ * y₁ + y₁ * y₂ + x₄ * y₀ + 3 * n ^ 2)
      (fun t => by constructor <;> intro h <;> linarith)
      (e4 y₀ y₁ y₂ (-n) h0 h1 h2 (Or.inl rfl))
      (e4 y₀ y₁ y₂ n h0 h1 h2 (Or.inr rfl))
  have e2 : ∀ y₀ y₁, (y₀ = -n ∨ y₀ = n) → (y₁ = -n ∨ y₁ = n) →
      -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₄ * y₀ := fun y₀ y₁ h0 h1 =>
    hred (fun t => -3 * n ^ 2 ≤ y₀ * y₁ + y₁ * t + t * x₃ + x₃ * x₄ + x₄ * y₀) x₂ h2l h2h
      (y₁ + x₃) (y₀ * y₁ + x₃ * x₄ + x₄ * y₀ + 3 * n ^ 2)
      (fun t => by constructor <;> intro h <;> linarith)
      (e3 y₀ y₁ (-n) h0 h1 (Or.inl rfl))
      (e3 y₀ y₁ n h0 h1 (Or.inr rfl))
  have e1 : ∀ y₀, (y₀ = -n ∨ y₀ = n) →
      -3 * n ^ 2 ≤ y₀ * x₁ + x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₄ * y₀ := fun y₀ h0 =>
    hred (fun t => -3 * n ^ 2 ≤ y₀ * t + t * x₂ + x₂ * x₃ + x₃ * x₄ + x₄ * y₀) x₁ h1l h1h
      (y₀ + x₂) (x₂ * x₃ + x₃ * x₄ + x₄ * y₀ + 3 * n ^ 2)
      (fun t => by constructor <;> intro h <;> linarith)
      (e2 y₀ (-n) h0 (Or.inl rfl))
      (e2 y₀ n h0 (Or.inr rfl))
  exact hred (fun t => -3 * n ^ 2 ≤ t * x₁ + x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₄ * t) x₀ h0l h0h
    (x₁ + x₄) (x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + 3 * n ^ 2)
    (fun t => by constructor <;> intro h <;> linarith)
    (e1 (-n) (Or.inl rfl))
    (e1 n (Or.inr rfl))

private lemma zmod5_step_ne_back (i : ZMod 5) : i + 1 ≠ i - 1 := by
  fin_cases i <;> intro h <;> cases h

/-- Target 1 (`Erdos23.blowupC5_tight`):
For every `n > 0` and every bipartite subgraph `H ≤ blowupC5 n`, at least `n^2` edges
of `blowupC5 n` are missing from `H`. -/
theorem blowupC5_tight (n : ℕ) (_hn : 0 < n) (H : SimpleGraph (ZMod 5 × Fin n))
    [DecidableRel H.Adj] (_hH : H ≤ blowupC5 n) (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
  obtain ⟨c⟩ := hBip
  -- Partition each part `i : ZMod 5` into color-0 and color-1 vertices.
  let A : ZMod 5 → Finset (Fin n) := fun i => Finset.univ.filter (fun x => c (i, x) = 0)
  let B : ZMod 5 → Finset (Fin n) := fun i => Finset.univ.filter (fun x => c (i, x) = 1)
  have hAB_sum : ∀ i : ZMod 5, (A i).card + (B i).card = n := by
    intro i
    have hdisj : Disjoint (A i) (B i) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h0 := (Finset.mem_filter.mp hxA).2
      have h1 := (Finset.mem_filter.mp hxB).2
      rw [h0] at h1
      exact Fin.zero_ne_one h1
    have hunion : A i ∪ B i = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter, true_and]
      have h01 : c (i, x) = 0 ∨ c (i, x) = 1 := by
        rcases c (i, x) with ⟨v, hv⟩
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · exact Or.inl rfl
        · have hv1 : v = 1 := by linarith
          subst hv1; exact Or.inr rfl
      exact h01
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Collect monochromatic pairs `(i, x, y)` across each edge `(i, i + 1)` of `C₅`.
  let monoPairs : Finset (ZMod 5 × Fin n × Fin n) :=
    Finset.univ.biUnion fun i =>
      (((A i ×ˢ A (i + 1)) ∪ (B i ×ˢ B (i + 1))).map
        ⟨fun p => (i, p), fun _ _ h => (Prod.mk.inj h).2⟩)
  let toEdge : ZMod 5 × Fin n × Fin n → Sym2 (ZMod 5 × Fin n) :=
    fun ⟨i, x, y⟩ => s((i, x), (i + 1, y))
  have htoEdge_inj : Function.Injective toEdge := by
    rintro ⟨i₁, x₁, y₁⟩ ⟨i₂, x₂, y₂⟩ heq
    dsimp only [toEdge] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi := (Prod.mk.inj h1).1
      have hx := (Prod.mk.inj h1).2
      have hy := (Prod.mk.inj h2).2
      subst hi; subst hx; subst hy; rfl
    · have h1' := (Prod.mk.inj h1).1
      have h2' := (Prod.mk.inj h2).1
      have hbad : i₂ + 1 = i₂ - 1 := by
        have h2'' : i₂ + 1 + 1 = i₂ := by rw [← h1', h2']
        exact eq_sub_of_add_eq h2''
      exact False.elim (zmod5_step_ne_back i₂ hbad)
  have htoEdge_mem : ∀ p ∈ monoPairs, toEdge p ∈ (blowupC5 n).edgeFinset \ H.edgeFinset := by
    rintro ⟨i, x, y⟩ hp
    simp only [monoPairs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at hp
    obtain ⟨j, ⟨a, b⟩, hab, hEq⟩ := hp
    have hj : j = i := (Prod.mk.inj hEq).1
    have ha : a = x := (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have hb : b = y := (Prod.mk.inj (Prod.mk.inj hEq).2).2
    rw [hj, ha, hb] at hab
    have hsame : c (i, x) = c (i + 1, y) := by
      rcases Finset.mem_union.mp hab with hA | hB
      · obtain ⟨hxA, hyA⟩ := Finset.mem_product.mp hA
        rw [(Finset.mem_filter.mp hxA).2, (Finset.mem_filter.mp hyA).2]
      · obtain ⟨hxB, hyB⟩ := Finset.mem_product.mp hB
        rw [(Finset.mem_filter.mp hxB).2, (Finset.mem_filter.mp hyB).2]
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      exact (blowupC5_adj_iff n (i, x) (i + 1, y)).mpr (Or.inl rfl)
    · rw [SimpleGraph.mem_edgeFinset]
      intro hadj
      exact c.valid hadj hsame
  have hcard_le : monoPairs.card ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
    have hsub : monoPairs.map ⟨toEdge, htoEdge_inj⟩ ⊆ (blowupC5 n).edgeFinset \ H.edgeFinset := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
      exact htoEdge_mem p hp
    calc monoPairs.card
        = (monoPairs.map ⟨toEdge, htoEdge_inj⟩).card := (Finset.card_map _).symm
      _ ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := Finset.card_le_card hsub
  have hmono_card : monoPairs.card =
      ∑ i : ZMod 5, ((A i).card * (A (i + 1)).card + (B i).card * (B (i + 1)).card) := by
    dsimp only [monoPairs]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_map, Finset.card_union_of_disjoint]
      · rw [Finset.card_product, Finset.card_product]
      · rw [Finset.disjoint_left]
        intro ⟨x, y⟩ hA hB
        have h0 := (Finset.mem_filter.mp (Finset.mem_product.mp hA).1).2
        have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hB).1).2
        rw [h0] at h1
        exact Fin.zero_ne_one h1
    · intro i _ j _ hij
      change Disjoint
        (((A i ×ˢ A (i + 1)) ∪ (B i ×ˢ B (i + 1))).map
          ⟨fun p => (i, p), fun _ _ h => (Prod.mk.inj h).2⟩)
        (((A j ×ˢ A (j + 1)) ∪ (B j ×ˢ B (j + 1))).map
          ⟨fun p => (j, p), fun _ _ h => (Prod.mk.inj h).2⟩)
      rw [Finset.disjoint_left]
      intro p hpi hpj
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hpi
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hpj
      exact hij (Prod.mk.inj hEq).1.symm
  -- Apply the 5-cycle quadratic lower bound via `x_i = 2 a_i - n ∈ [-n, n]`.
  let a : ZMod 5 → ℤ := fun i => ((A i).card : ℤ)
  let x : ZMod 5 → ℤ := fun i => 2 * a i - (n : ℤ)
  have hbox : ∀ i : ZMod 5, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
    intro i
    have hle : (A i).card ≤ n := by linarith [hAB_sum i]
    dsimp only [x, a]
    constructor <;> linarith [Int.natCast_nonneg (A i).card, Int.ofNat_le.mpr hle]
  have hpair_id : ∀ i : ZMod 5,
      4 * (((A i).card * (A (i + 1)).card + (B i).card * (B (i + 1)).card : ℕ) : ℤ) =
        2 * (n : ℤ) ^ 2 + 2 * x i * x (i + 1) := by
    intro i
    have hBi : ((B i).card : ℤ) = (n : ℤ) - a i := by
      have h := congrArg (Nat.cast (R := ℤ)) (hAB_sum i)
      push_cast at h
      dsimp only [a]
      linarith
    have hBi1 : ((B (i + 1)).card : ℤ) = (n : ℤ) - a (i + 1) := by
      have h := congrArg (Nat.cast (R := ℤ)) (hAB_sum (i + 1))
      push_cast at h
      dsimp only [a]
      linarith
    push_cast
    rw [hBi, hBi1]
    dsimp only [x, a]
    ring
  have h4mono : 4 * (monoPairs.card : ℤ) =
      10 * (n : ℤ) ^ 2 + 2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 0) := by
    rw [hmono_card]
    have hsum5 : ∀ f : ZMod 5 → ℤ, ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro f
      exact Fin.sum_univ_five f
    push_cast
    rw [Finset.mul_sum]
    have hrew : ∑ i : ZMod 5,
        4 * (((A i).card : ℤ) * ((A (i + 1)).card : ℤ) + ((B i).card : ℤ) * ((B (i + 1)).card : ℤ)) =
        ∑ i : ZMod 5, (2 * (n : ℤ) ^ 2 + 2 * x i * x (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa using hpair_id i
    rw [hrew, hsum5]
    have h41 : (4 : ZMod 5) + 1 = 0 := rfl
    have h01 : (0 : ZMod 5) + 1 = 1 := rfl
    have h11 : (1 : ZMod 5) + 1 = 2 := rfl
    have h21 : (2 : ZMod 5) + 1 = 3 := rfl
    have h31 : (3 : ZMod 5) + 1 = 4 := rfl
    rw [h01, h11, h21, h31, h41]
    ring
  have hquad := five_cycle_quad_ge_neg_three_sq
    (hbox 0).1 (hbox 0).2 (hbox 1).1 (hbox 1).2 (hbox 2).1 (hbox 2).2
    (hbox 3).1 (hbox 3).2 (hbox 4).1 (hbox 4).2
  have h4le : 4 * ((n ^ 2 : ℕ) : ℤ) ≤ 4 * (monoPairs.card : ℤ) := by
    push_cast
    linarith
  have hle_int : ((n ^ 2 : ℕ) : ℤ) ≤ (monoPairs.card : ℤ) := by linarith
  have hle_nat : n ^ 2 ≤ monoPairs.card := Int.ofNat_le.mp hle_int
  exact le_trans hle_nat hcard_le

/-! ## Section 3: Transport to `Fin (5 * n)`, `n5_tight`, and `n1_tight` -/

/-- Transport `blowupC5 n` across an equivalence `e : ZMod 5 × Fin n ≃ Fin (5 * n)`. -/
theorem erdos_23_general_tight (n : ℕ) (hn : 0 < n) :
    ∃ (G : SimpleGraph (Fin (5 * n))) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin (5 * n))) [DecidableRel H.Adj],
        H ≤ G → H.IsBipartite → n ^ 2 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  let e : ZMod 5 × Fin n ≃ Fin (5 * n) :=
    (Equiv.prodCongr (ZMod.finEquiv 5).symm.toEquiv (Equiv.refl (Fin n))).trans finProdFinEquiv
  let G : SimpleGraph (Fin (5 * n)) := (blowupC5 n).comap e.symm
  let hdecG : DecidableRel G.Adj := fun u v =>
    instDecidableRelBlowupC5 n (e.symm u) (e.symm v)
  refine ⟨G, hdecG, ?_, ?_⟩
  · intro t ⟨hclique, hcard⟩
    let t' : Finset (ZMod 5 × Fin n) := t.map e.symm.toEmbedding
    have hcl' : (blowupC5 n).IsClique (t' : Set (ZMod 5 × Fin n)) := by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      have huv : u ≠ v := fun h => hxy (congrArg e.symm h)
      exact hclique hu hv huv
    have hc' : t'.card = 3 := by rw [Finset.card_map, hcard]
    exact blowupC5_cliqueFree_three n t' ⟨hcl', hc'⟩
  · intro H hdecH hHG hBip
    let H' : SimpleGraph (ZMod 5 × Fin n) := H.comap e
    let _ : DecidableRel H'.Adj := fun u v => hdecH (e u) (e v)
    have hH'le : H' ≤ blowupC5 n := by
      intro u v huv
      have hGuv : G.Adj (e u) (e v) := hHG huv
      simpa [G] using hGuv
    have hH'bip : H'.IsBipartite := by
      obtain ⟨c⟩ := hBip
      exact ⟨SimpleGraph.Coloring.mk (fun u => c (e u)) (fun hadj => c.valid hadj)⟩
    have htight := blowupC5_tight n hn H' hH'le hH'bip
    let mapE : Sym2 (ZMod 5 × Fin n) → Sym2 (Fin (5 * n)) := Sym2.map e
    have hmapE_inj : Function.Injective mapE := Sym2.map.injective e.injective
    have hsub : ((blowupC5 n).edgeFinset \ H'.edgeFinset).map ⟨mapE, hmapE_inj⟩ ⊆
        G.edgeFinset \ H.edgeFinset := by
      intro f hf
      obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨hfG, hfH⟩ := Finset.mem_sdiff.mp hf₀
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset] at hfG ⊢
        induction f₀ using Sym2.ind with
        | _ u v =>
          change G.Adj (e u) (e v)
          simpa [G] using hfG
      · rw [SimpleGraph.mem_edgeFinset] at hfH ⊢
        induction f₀ using Sym2.ind with
        | _ u v =>
          intro hadj
          exact hfH hadj
    calc n ^ 2
        ≤ ((blowupC5 n).edgeFinset \ H'.edgeFinset).card := htight
      _ = (((blowupC5 n).edgeFinset \ H'.edgeFinset).map ⟨mapE, hmapE_inj⟩).card :=
          (Finset.card_map _).symm
      _ ≤ (G.edgeFinset \ H.edgeFinset).card := Finset.card_le_card hsub

/-- Target 2 (`erdos_23.variants.n5_tight`):
There exists a triangle-free graph on `Fin 25` requiring at least `25` edge deletions to
become bipartite. -/
theorem erdos_23_variants_n5_tight :
    ∃ (G : SimpleGraph (Fin 25)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)) [DecidableRel H.Adj],
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card :=
  erdos_23_general_tight 5 (by norm_num)

/-- Target 4 (`erdos_23.variants.n1_tight`):
There exists a triangle-free graph on `Fin 5` requiring at least `1` edge deletion to
become bipartite. -/
theorem erdos_23_variants_n1_tight :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj],
        H ≤ G → H.IsBipartite → 1 ≤ (G.edgeFinset \ H.edgeFinset).card :=
  erdos_23_general_tight 1 (by norm_num)

/-! ## Section 4: Target 3 — `erdos_23.variants.n1` (Conceptual Proof on `Fin 5`) -/

/-- Target 3 (`erdos_23.variants.n1`):
Every triangle-free graph on `Fin 5` can be made bipartite by removing at most `1` edge. -/
theorem erdos_23_variants_n1 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) :
    ∃ (H : SimpleGraph (Fin 5)) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
  by_cases hdeg : ∃ w : Fin 5, 2 ≤ G.degree w
  · obtain ⟨w, hw_deg⟩ := hdeg
    let N : Finset (Fin 5) := G.neighborFinset w
    -- `N` is independent since `G` is triangle-free.
    have hN_indep : ∀ u ∈ N, ∀ v ∈ N, ¬ G.Adj u v := by
      intro u hu v hv huv
      have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
      have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp hv
      have hne_wu : w ≠ u := G.ne_of_adj hwu
      have hne_wv : w ≠ v := G.ne_of_adj hwv
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have hcl : G.IsNClique 3 ({w, u, v} : Finset (Fin 5)) := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact False.elim (hab rfl)
          · exact hwu
          · exact hwv
          · exact G.adj_symm hwu
          · exact False.elim (hab rfl)
          · exact huv
          · exact G.adj_symm hwv
          · exact G.adj_symm huv
          · exact False.elim (hab rfl)
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne_uv]
          · simp [hne_wu, hne_wv]
      exact hcf {w, u, v} hcl
    -- Keep only edges crossing between `N` and `Nᶜ`.
    let H : SimpleGraph (Fin 5) :=
      { Adj := fun u v => G.Adj u v ∧ ((u ∈ N ∧ v ∉ N) ∨ (u ∉ N ∧ v ∈ N))
        symm := ⟨fun _ _ h =>
          ⟨G.adj_symm h.1, h.2.elim (fun p => Or.inr ⟨p.2, p.1⟩) (fun p => Or.inl ⟨p.2, p.1⟩)⟩⟩
        loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
    have hdecH : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (_ ∧ _))
    refine ⟨H, hdecH, fun _ _ h => h.1, ?_, ?_⟩
    · refine ⟨SimpleGraph.Coloring.mk (fun u => if u ∈ N then (0 : Fin 2) else 1) ?_⟩
      intro u v ⟨_, hcr⟩
      rcases hcr with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp [hu, hv]
      · simp [hu, hv]
    · -- Any edge in `G \ H` has both endpoints in `R := (univ \ N).erase w`, and `|R| ≤ 2`!
      let R : Finset (Fin 5) := (Finset.univ \ N).erase w
      have hw_not_N : w ∉ N := fun hw => G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hw)
      have hw_in_diff : w ∈ Finset.univ \ N := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not_N⟩
      have hR_card : R.card ≤ 2 := by
        have hN_card : 2 ≤ N.card := by rwa [G.card_neighborFinset_eq_degree w]
        rw [Finset.card_erase_of_mem hw_in_diff, Finset.card_sdiff_of_subset (Finset.subset_univ N),
          Finset.card_univ, Fintype.card_fin]
        have h1 : 5 - N.card ≤ 3 := Nat.sub_le_sub_left hN_card 5
        exact Nat.sub_le_sub_right h1 1
      -- Every edge `e ∈ G.edgeFinset \ H.edgeFinset` has both endpoints in `R` and is off-diagonal.
      have hdel_mem : ∀ e ∈ G.edgeFinset \ H.edgeFinset,
          ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧ e = s(a, b) := by
        intro e he
        obtain ⟨heG, heH⟩ := Finset.mem_sdiff.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG heH
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := heG
          have hne : u ≠ v := G.ne_of_adj huv
          have hnot_cross : ¬ ((u ∈ N ∧ v ∉ N) ∨ (u ∉ N ∧ v ∈ N)) := fun hcr =>
            heH ⟨huv, hcr⟩
          have hu_not_N : u ∉ N := by
            intro huN
            by_cases hvN : v ∈ N
            · exact hN_indep u huN v hvN huv
            · exact hnot_cross (Or.inl ⟨huN, hvN⟩)
          have hv_not_N : v ∉ N := by
            intro hvN
            exact hnot_cross (Or.inr ⟨hu_not_N, hvN⟩)
          have hu_ne_w : u ≠ w := by
            intro huw; subst huw
            exact hv_not_N ((G.mem_neighborFinset u v).mpr huv)
          have hv_ne_w : v ≠ w := by
            intro hvw; subst hvw
            exact hu_not_N ((G.mem_neighborFinset v u).mpr (G.adj_symm huv))
          exact ⟨u, Finset.mem_erase.mpr ⟨hu_ne_w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not_N⟩⟩,
            v, Finset.mem_erase.mpr ⟨hv_ne_w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_N⟩⟩,
            hne, rfl⟩
      -- Since `|R| ≤ 2`, any two edges in `G \ H` are equal!
      rw [Finset.card_le_one_iff]
      intro e₁ e₂ he₁ he₂
      obtain ⟨a₁, ha₁, b₁, hb₁, hab₁, rfl⟩ := hdel_mem e₁ he₁
      obtain ⟨a₂, ha₂, b₂, hb₂, hab₂, rfl⟩ := hdel_mem e₂ he₂
      have hpair : ({a₁, b₁} : Finset (Fin 5)) = R := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha₁
          · rw [Finset.mem_singleton.mp hx']; exact hb₁
        · rw [Finset.card_pair hab₁]; exact hR_card
      rw [← hpair] at ha₂ hb₂
      rcases Finset.mem_insert.mp ha₂ with rfl | ha₂'
      · rcases Finset.mem_insert.mp hb₂ with hba | hb₂'
        · exact False.elim (hab₂ hba.symm)
        · rw [Finset.mem_singleton.mp hb₂']
      · have ha₂_eq : a₂ = b₁ := Finset.mem_singleton.mp ha₂'
        subst ha₂_eq
        rcases Finset.mem_insert.mp hb₂ with rfl | hb₂'
        · exact Sym2.eq_swap
        · exact False.elim (hab₂ (Finset.mem_singleton.mp hb₂').symm)
  · -- Every vertex has degree ≤ 1, so `G` itself is bipartite (`H = G`, 0 deleted edges)!
    have hle1 : ∀ w : Fin 5, G.degree w ≤ 1 := fun w => by
      have hlt : G.degree w < 2 := lt_of_not_ge (fun h => hdeg ⟨w, h⟩)
      linarith
    refine ⟨G, inferInstance, le_rfl, ?_, by simp⟩
    let c : Fin 5 → Fin 2 := fun v => if ∃ u : Fin 5, u < v ∧ G.Adj u v then 1 else 0
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro u v huv
    have huniq : ∀ x y z : Fin 5, G.Adj x y → G.Adj x z → y = z := by
      intro x y z hxy hxz
      by_contra hyz
      have hsub : ({y, z} : Finset (Fin 5)) ⊆ G.neighborFinset x := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact (G.mem_neighborFinset x t).mpr hxy
        · rw [Finset.mem_singleton.mp ht']; exact (G.mem_neighborFinset x z).mpr hxz
      have h2le : 2 ≤ G.degree x := by
        rw [← G.card_neighborFinset_eq_degree x, ← Finset.card_pair hyz]
        exact Finset.card_le_card hsub
      linarith [hle1 x]
    rcases lt_or_gt_of_ne (G.ne_of_adj huv) with hlt | hgt
    · have hcv : c v = 1 := by
        dsimp only [c]
        exact ite_eq_left_iff.mpr (fun hno => False.elim (hno ⟨u, hlt, huv⟩))
      have hcu : c u = 0 := by
        dsimp only [c]
        refine ite_eq_right_iff.mpr (fun ⟨w, hwu, hwu_adj⟩ => False.elim ?_)
        have hwv : w = v := huniq u w v (G.adj_symm hwu_adj) huv
        subst hwv
        exact lt_asymm hlt hwu
      rw [hcu, hcv]
      exact Fin.zero_ne_one
    · have hcu : c u = 1 := by
        dsimp only [c]
        exact ite_eq_left_iff.mpr (fun hno => False.elim (hno ⟨v, hgt, G.adj_symm huv⟩))
      have hcv : c v = 0 := by
        dsimp only [c]
        refine ite_eq_right_iff.mpr (fun ⟨w, hwv, hwv_adj⟩ => False.elim ?_)
        have hwu : w = u := huniq v w u (G.adj_symm hwv_adj) (G.adj_symm huv)
        subst hwu
        exact lt_asymm hgt hwv
      rw [hcu, hcv]
      exact Fin.zero_ne_one.symm

end PegBoard136Erdos23
