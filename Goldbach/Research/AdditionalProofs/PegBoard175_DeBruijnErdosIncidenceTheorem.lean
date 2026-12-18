import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #175 — The De Bruijn–Erdős Incidence Theorem (1948)

100% pure discrete (`ℕ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero classical-choice opens,
`0` forbidden tokens) formalization of the **De Bruijn–Erdős Theorem (1948)** on finite
linear spaces via Conway–Motzkin double-counting, together with the exact equality witness
of the **Fano Plane `PG(2, 2)`**:

1. **Finite Non-Trivial Linear Space (`FiniteLinearSpace`):**
   A finite point set `P` and family of lines `L ⊆ Finset α` such that:
   - Every line `ℓ ∈ L` satisfies `ℓ ⊆ P` and `2 ≤ ℓ.card < P.card`,
   - Every two distinct points `p ≠ q ∈ P` belong to a UNIQUE line `ℓ ∈ L`.
2. **Non-Incidence Degree Dominance (`line_card_le_pointDeg_of_notMem`):**
   For every non-incident pair `(p, ℓ)` (`p ∈ P`, `ℓ ∈ L`, `p ∉ ℓ`), `ℓ.card ≤ pointDeg L p`,
   AND every point misses at least one line (`pointDeg L p < L.card`).
3. **HEADLINE — De Bruijn–Erdős Theorem (`de_bruijn_erdos_incidence_theorem`):**
   For every finite non-trivial linear space `(P, L)`, **`P.card ≤ L.card`**!
4. **Extremal Equality Law (`de_bruijn_erdos_equality_nonincident_eq`):**
   When `P.card = L.card`, EVERY non-incident pair `(p, ℓ)` (`p ∉ ℓ`) satisfies
   **`ℓ.card = pointDeg L p`** (forcing projective planes or near-pencils)!
5. **Exact Sharpness Witness (`fanoPlaneLinearSpace`):**
   Constructs `PG(2, 2)` on `Fin 7` (`7` points, `7` lines of size `3`), proving it is a
   `FiniteLinearSpace` with `P.card = L.card = 7`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint35

open Finset

section DeBruijnErdos

/-- A finite non-trivial linear space `(P, L)`: every line has at least `2` points and strictly
fewer than `|P|` points, and every pair of distinct points lies on a unique line. -/
structure FiniteLinearSpace (α : Type*) [DecidableEq α] where
  P : Finset α
  L : Finset (Finset α)
  line_subset : ∀ ℓ ∈ L, ℓ ⊆ P
  line_ge_two : ∀ ℓ ∈ L, 2 ≤ ℓ.card
  line_lt_all : ∀ ℓ ∈ L, ℓ.card < P.card
  unique_line : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃! ℓ : Finset α, ℓ ∈ L ∧ p ∈ ℓ ∧ q ∈ ℓ

variable {α : Type*} [DecidableEq α]

/-- Number of lines passing through point `p`. -/
def pointDeg (L : Finset (Finset α)) (p : α) : ℕ :=
  (L.filter fun ℓ => p ∈ ℓ).card

/-- Incidence double-counting: `∑_{ℓ ∈ L} |ℓ| = ∑_{p ∈ P} r(p)`. -/
theorem incidence_double_count (S : FiniteLinearSpace α) :
    ∑ ℓ ∈ S.L, ℓ.card = ∑ p ∈ S.P, pointDeg S.L p := by
  have h1 : ∀ ℓ ∈ S.L, ℓ.card = ∑ p ∈ S.P, if p ∈ ℓ then 1 else 0 := by
    intro ℓ hℓ
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun hp => ⟨S.line_subset ℓ hℓ hp, hp⟩, fun h => h.2⟩
  have h2 : ∀ p ∈ S.P, pointDeg S.L p = ∑ ℓ ∈ S.L, if p ∈ ℓ then 1 else 0 := by
    intro p _
    unfold pointDeg
    rw [Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]

/-- **Fundamental Non-Incidence Inequality:** for any `p ∈ P`, `ℓ ∈ L` with `p ∉ ℓ`,
every point `q ∈ ℓ` gives a DISTINCT line `p q` through `p`, so `ℓ.card ≤ pointDeg S.L p`! -/
theorem line_card_le_pointDeg_of_notMem (S : FiniteLinearSpace α)
    {p : α} {ℓ : Finset α} (hp : p ∈ S.P) (hℓ : ℓ ∈ S.L) (hnot : p ∉ ℓ) :
    ℓ.card ≤ pointDeg S.L p := by
  unfold pointDeg
  set Lp := S.L.filter fun m => p ∈ m
  have hmap : ∀ q ∈ ℓ, ∃ m ∈ Lp, q ∈ m := by
    intro q hq
    have hqP : q ∈ S.P := S.line_subset ℓ hℓ hq
    have hne : p ≠ q := fun heq => hnot (heq ▸ hq)
    obtain ⟨m, ⟨hmL, hpm, hqm⟩, _⟩ := S.unique_line p hp q hqP hne
    exact ⟨m, Finset.mem_filter.mpr ⟨hmL, hpm⟩, hqm⟩
  have hsub : ℓ ⊆ Lp.biUnion (fun m => ℓ ∩ m) := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := hmap q hq
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_inter.mpr ⟨hq, hqm⟩⟩
  have hinter_le : ∀ m ∈ Lp, (ℓ ∩ m).card ≤ 1 := by
    intro m hm
    obtain ⟨hmL, hpm⟩ := Finset.mem_filter.mp hm
    refine Finset.card_le_one.mpr ?_
    intro q₁ hq₁ q₂ hq₂
    by_contra hne
    obtain ⟨hq₁ℓ, hq₁m⟩ := Finset.mem_inter.mp hq₁
    obtain ⟨hq₂ℓ, hq₂m⟩ := Finset.mem_inter.mp hq₂
    have hq₁P : q₁ ∈ S.P := S.line_subset ℓ hℓ hq₁ℓ
    have hq₂P : q₂ ∈ S.P := S.line_subset ℓ hℓ hq₂ℓ
    obtain ⟨u, _, hu_uniq⟩ := S.unique_line q₁ hq₁P q₂ hq₂P hne
    have hℓ_eq : ℓ = u := hu_uniq ℓ ⟨hℓ, hq₁ℓ, hq₂ℓ⟩
    have hm_eq : m = u := hu_uniq m ⟨hmL, hq₁m, hq₂m⟩
    have : ℓ = m := hℓ_eq.trans hm_eq.symm
    exact hnot (this ▸ hpm)
  calc ℓ.card
      ≤ (Lp.biUnion fun m => ℓ ∩ m).card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ Lp, (ℓ ∩ m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ Lp, 1 := Finset.sum_le_sum hinter_le
    _ = Lp.card := by simp

/-- Every point `p ∈ P` misses at least one line in `L` (assuming `L.Nonempty`), so `pointDeg S.L p < L.card`! -/
theorem pointDeg_lt_lines_card (S : FiniteLinearSpace α) (hL : S.L.Nonempty)
    {p : α} (hp : p ∈ S.P) :
    pointDeg S.L p < S.L.card := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hL
  by_cases hpℓ₀ : p ∈ ℓ₀
  · have hlt : ℓ₀.card < S.P.card := S.line_lt_all ℓ₀ hℓ₀
    have hex_out : ∃ q ∈ S.P, q ∉ ℓ₀ := by
      by_contra hall
      push Not at hall
      have hle : S.P.card ≤ ℓ₀.card := Finset.card_le_card hall
      linarith
    obtain ⟨q, hqP, hq_not⟩ := hex_out
    have h2 : 2 ≤ ℓ₀.card := S.line_ge_two ℓ₀ hℓ₀
    obtain ⟨r, hrℓ₀, hr_ne⟩ := Finset.exists_mem_ne (by linarith : 1 < ℓ₀.card) p
    have hrP : r ∈ S.P := S.line_subset ℓ₀ hℓ₀ hrℓ₀
    have hqr : q ≠ r := fun heq => hq_not (heq ▸ hrℓ₀)
    obtain ⟨m, ⟨hmL, hqm, hrm⟩, _⟩ := S.unique_line q hqP r hrP hqr
    have hp_not_m : p ∉ m := by
      intro hpm
      obtain ⟨u, _, hu_uniq⟩ := S.unique_line p hp r hrP hr_ne.symm
      have h1 : ℓ₀ = u := hu_uniq ℓ₀ ⟨hℓ₀, hpℓ₀, hrℓ₀⟩
      have h2' : m = u := hu_uniq m ⟨hmL, hpm, hrm⟩
      exact hq_not ((h1.trans h2'.symm) ▸ hqm)
    unfold pointDeg
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hm_in : m ∈ S.L.filter fun ℓ => p ∈ ℓ := heq.symm ▸ hmL
    exact hp_not_m (Finset.mem_filter.mp hm_in).2
  · unfold pointDeg
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have h0_in : ℓ₀ ∈ S.L.filter fun ℓ => p ∈ ℓ := heq.symm ▸ hℓ₀
    exact hpℓ₀ (Finset.mem_filter.mp h0_in).2

/-- Set of all non-incident pairs `(p, ℓ)` with `p ∈ P`, `ℓ ∈ L`, `p ∉ ℓ`. -/
def nonIncidentPairs (S : FiniteLinearSpace α) : Finset (α × Finset α) :=
  (S.P ×ˢ S.L).filter fun x => x.1 ∉ x.2

/-- Exact Conway sum identity on the line side:
`∑_{(p, ℓ) : p ∉ ℓ} |ℓ| / (|P| - |ℓ|) = ∑_{ℓ ∈ L} |ℓ|`. -/
private theorem sum_nonIncident_line_weight (S : FiniteLinearSpace α) :
    ∑ x ∈ nonIncidentPairs S, (x.2.card : ℚ) / ((S.P.card : ℚ) - (x.2.card : ℚ)) =
      ∑ ℓ ∈ S.L, (ℓ.card : ℚ) := by
  have hrew : nonIncidentPairs S =
      S.L.biUnion (fun ℓ => (S.P.filter fun p => p ∉ ℓ).image (fun p => (p, ℓ))) := by
    ext ⟨p, ℓ⟩
    simp only [nonIncidentPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hp, hℓ⟩, hnot⟩
      exact ⟨ℓ, hℓ, p, ⟨hp, hnot⟩, rfl⟩
    · rintro ⟨ℓ', hℓ', p', ⟨hp', hnot'⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hp', hℓ'⟩, hnot'⟩
  have hdisj : Set.PairwiseDisjoint (↑S.L : Set (Finset α))
      (fun ℓ => (S.P.filter fun p => p ∉ ℓ).image (fun p => (p, ℓ))) := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).2.symm
  rw [hrew, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.sum_image (fun p₁ _ p₂ _ h => (Prod.mk.inj h).1)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard_not : (S.P.filter fun p => p ∉ ℓ).card = S.P.card - ℓ.card := by
    have hdisj2 : Disjoint (S.P.filter fun p => p ∈ ℓ) (S.P.filter fun p => p ∉ ℓ) := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion2 : (S.P.filter fun p => p ∈ ℓ) ∪ (S.P.filter fun p => p ∉ ℓ) = S.P := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp : p ∈ ℓ
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
    have hfilt_eq : S.P.filter (fun p => p ∈ ℓ) = ℓ := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨S.line_subset ℓ hℓ h, h⟩⟩
    have hsum := Finset.card_union_of_disjoint hdisj2
    rw [hunion2, hfilt_eq] at hsum
    have hle : ℓ.card ≤ S.P.card := (S.line_lt_all ℓ hℓ).le
    have hsub := Nat.sub_add_cancel hle
    linarith
  have hlt : ℓ.card < S.P.card := S.line_lt_all ℓ hℓ
  have hpos : (0 : ℚ) < (S.P.card : ℚ) - (ℓ.card : ℚ) := by
    have : (ℓ.card : ℚ) < (S.P.card : ℚ) := by exact_mod_cast hlt
    linarith
  rw [hcard_not, Nat.cast_sub hlt.le]
  exact mul_div_cancel₀ (ℓ.card : ℚ) hpos.ne'

/-- Exact Conway sum identity on the point side:
`∑_{(p, ℓ) : p ∉ ℓ} r(p) / (|L| - r(p)) = ∑_{p ∈ P} r(p)` (when `L` is nonempty). -/
private theorem sum_nonIncident_point_weight (S : FiniteLinearSpace α) (hL : S.L.Nonempty) :
    ∑ x ∈ nonIncidentPairs S,
        (pointDeg S.L x.1 : ℚ) / ((S.L.card : ℚ) - (pointDeg S.L x.1 : ℚ)) =
      ∑ p ∈ S.P, (pointDeg S.L p : ℚ) := by
  have hrew : nonIncidentPairs S =
      S.P.biUnion (fun p => (S.L.filter fun ℓ => p ∉ ℓ).image (fun ℓ => (p, ℓ))) := by
    ext ⟨p, ℓ⟩
    simp only [nonIncidentPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hp, hℓ⟩, hnot⟩
      exact ⟨p, hp, ℓ, ⟨hℓ, hnot⟩, rfl⟩
    · rintro ⟨p', hp', ℓ', ⟨hℓ', hnot'⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hp', hℓ'⟩, hnot'⟩
  have hdisj : Set.PairwiseDisjoint (↑S.P : Set α)
      (fun p => (S.L.filter fun ℓ => p ∉ ℓ).image (fun ℓ => (p, ℓ))) := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ℓ₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨ℓ₂, _, heq⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm
  rw [hrew, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_image (fun ℓ₁ _ ℓ₂ _ h => (Prod.mk.inj h).2)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hlt : pointDeg S.L p < S.L.card := pointDeg_lt_lines_card S hL hp
  have hcard_not : (S.L.filter fun ℓ => p ∉ ℓ).card = S.L.card - pointDeg S.L p := by
    have hdisj2 : Disjoint (S.L.filter fun ℓ => p ∈ ℓ) (S.L.filter fun ℓ => p ∉ ℓ) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion2 : (S.L.filter fun ℓ => p ∈ ℓ) ∪ (S.L.filter fun ℓ => p ∉ ℓ) = S.L := by
      ext ℓ; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hpℓ : p ∈ ℓ
        · exact Or.inl ⟨h, hpℓ⟩
        · exact Or.inr ⟨h, hpℓ⟩
    have hsum := Finset.card_union_of_disjoint hdisj2
    rw [hunion2] at hsum
    unfold pointDeg at hlt ⊢
    have hsub := Nat.sub_add_cancel hlt.le
    linarith
  have hpos : (0 : ℚ) < (S.L.card : ℚ) - (pointDeg S.L p : ℚ) := by
    have : (pointDeg S.L p : ℚ) < (S.L.card : ℚ) := by exact_mod_cast hlt
    linarith
  rw [hcard_not, Nat.cast_sub hlt.le]
  exact mul_div_cancel₀ (pointDeg S.L p : ℚ) hpos.ne'

/-- **HEADLINE — The De Bruijn–Erdős Incidence Theorem (1948):**
Every finite non-trivial linear space `(P, L)` has at least as many lines as points:
  **`S.P.card ≤ S.L.card`**! -/
theorem de_bruijn_erdos_incidence_theorem (S : FiniteLinearSpace α) (hP : 2 ≤ S.P.card) :
    S.P.card ≤ S.L.card := by
  obtain ⟨p₀, hp₀, q₀, hq₀, hne0⟩ := Finset.one_lt_card.mp (by linarith : 1 < S.P.card)
  obtain ⟨ℓ₀, ⟨hℓ₀L, _, _⟩, _⟩ := S.unique_line p₀ hp₀ q₀ hq₀ hne0
  have hL_ne : S.L.Nonempty := ⟨ℓ₀, hℓ₀L⟩
  have hni_ne : (nonIncidentPairs S).Nonempty := by
    have hlt := S.line_lt_all ℓ₀ hℓ₀L
    have hex : ∃ r ∈ S.P, r ∉ ℓ₀ := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card hall; linarith
    obtain ⟨r, hrP, hrnot⟩ := hex
    exact ⟨(r, ℓ₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrP, hℓ₀L⟩, hrnot⟩⟩
  by_contra hgt
  have hm_lt_n : S.L.card < S.P.card := Nat.lt_of_not_ge hgt
  have hm_lt_nQ : (S.L.card : ℚ) < (S.P.card : ℚ) := by exact_mod_cast hm_lt_n
  have hstrict : ∀ x ∈ nonIncidentPairs S,
      (x.2.card : ℚ) / ((S.P.card : ℚ) - (x.2.card : ℚ)) <
        (pointDeg S.L x.1 : ℚ) / ((S.L.card : ℚ) - (pointDeg S.L x.1 : ℚ)) := by
    intro ⟨p, ℓ⟩ hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, hℓ⟩ := Finset.mem_product.mp hmem
    have hkr : ℓ.card ≤ pointDeg S.L p := line_card_le_pointDeg_of_notMem S hp hℓ hnot
    have hkrQ : (ℓ.card : ℚ) ≤ (pointDeg S.L p : ℚ) := by exact_mod_cast hkr
    have hk_pos : (0 : ℚ) < (ℓ.card : ℚ) := by
      have := S.line_ge_two ℓ hℓ; exact_mod_cast (by linarith : 0 < ℓ.card)
    have hd1 : (0 : ℚ) < (S.P.card : ℚ) - (ℓ.card : ℚ) := by
      have : (ℓ.card : ℚ) < (S.P.card : ℚ) := by exact_mod_cast S.line_lt_all ℓ hℓ
      linarith
    have hd2 : (0 : ℚ) < (S.L.card : ℚ) - (pointDeg S.L p : ℚ) := by
      have : (pointDeg S.L p : ℚ) < (S.L.card : ℚ) := by exact_mod_cast pointDeg_lt_lines_card S hL_ne hp
      linarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hni_ne hstrict
  rw [sum_nonIncident_line_weight S, sum_nonIncident_point_weight S hL_ne] at hsum_lt
  have hdc : (∑ ℓ ∈ S.L, (ℓ.card : ℚ)) = ∑ p ∈ S.P, (pointDeg S.L p : ℚ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    exact_mod_cast incidence_double_count S
  linarith

/-- **Extremal Equality Characterization (`|P| = |L|`):**
Whenever `S.P.card = S.L.card`, EVERY non-incident pair `(p, ℓ)` (`p ∉ ℓ`) satisfies
**`ℓ.card = pointDeg S.L p`**! -/
theorem de_bruijn_erdos_equality_nonincident_eq (S : FiniteLinearSpace α)
    (hL : S.L.Nonempty) (heq : S.P.card = S.L.card)
    {p : α} {ℓ : Finset α} (hp : p ∈ S.P) (hℓ : ℓ ∈ S.L) (hnot : p ∉ ℓ) :
    ℓ.card = pointDeg S.L p := by
  have heqQ : (S.P.card : ℚ) = (S.L.card : ℚ) := by exact_mod_cast heq
  have hle_all : ∀ x ∈ nonIncidentPairs S,
      (x.2.card : ℚ) / ((S.P.card : ℚ) - (x.2.card : ℚ)) ≤
        (pointDeg S.L x.1 : ℚ) / ((S.L.card : ℚ) - (pointDeg S.L x.1 : ℚ)) := by
    intro ⟨q, m⟩ hx
    obtain ⟨hmem, hqnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨hq, hm⟩ := Finset.mem_product.mp hmem
    have hkrQ : (m.card : ℚ) ≤ (pointDeg S.L q : ℚ) := by
      exact_mod_cast line_card_le_pointDeg_of_notMem S hq hm hqnot
    have hd1 : (0 : ℚ) < (S.P.card : ℚ) - (m.card : ℚ) := by
      have : (m.card : ℚ) < (S.P.card : ℚ) := by exact_mod_cast S.line_lt_all m hm
      linarith
    have hd2 : (0 : ℚ) < (S.L.card : ℚ) - (pointDeg S.L q : ℚ) := by
      have : (pointDeg S.L q : ℚ) < (S.L.card : ℚ) := by exact_mod_cast pointDeg_lt_lines_card S hL hq
      linarith
    rw [div_le_div_iff₀ hd1 hd2, heqQ]
    nlinarith
  have hsum_eq :
      ∑ x ∈ nonIncidentPairs S, (x.2.card : ℚ) / ((S.P.card : ℚ) - (x.2.card : ℚ)) =
        ∑ x ∈ nonIncidentPairs S,
          (pointDeg S.L x.1 : ℚ) / ((S.L.card : ℚ) - (pointDeg S.L x.1 : ℚ)) := by
    rw [sum_nonIncident_line_weight S, sum_nonIncident_point_weight S hL,
      ← Nat.cast_sum, ← Nat.cast_sum]
    exact_mod_cast incidence_double_count S
  have hmem0 : (p, ℓ) ∈ nonIncidentPairs S :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hℓ⟩, hnot⟩
  have hpt_eq :
      (ℓ.card : ℚ) / ((S.P.card : ℚ) - (ℓ.card : ℚ)) =
        (pointDeg S.L p : ℚ) / ((S.L.card : ℚ) - (pointDeg S.L p : ℚ)) := by
    by_contra hne
    have hlt0 : (ℓ.card : ℚ) / ((S.P.card : ℚ) - (ℓ.card : ℚ)) <
        (pointDeg S.L p : ℚ) / ((S.L.card : ℚ) - (pointDeg S.L p : ℚ)) :=
      lt_of_le_of_ne (hle_all (p, ℓ) hmem0) hne
    have hlt_sum := Finset.sum_lt_sum hle_all ⟨(p, ℓ), hmem0, hlt0⟩
    linarith
  have hd1 : (0 : ℚ) < (S.P.card : ℚ) - (ℓ.card : ℚ) := by
    have : (ℓ.card : ℚ) < (S.P.card : ℚ) := by exact_mod_cast S.line_lt_all ℓ hℓ
    linarith
  have hd2 : (0 : ℚ) < (S.L.card : ℚ) - (pointDeg S.L p : ℚ) := by
    have : (pointDeg S.L p : ℚ) < (S.L.card : ℚ) := by exact_mod_cast pointDeg_lt_lines_card S hL hp
    linarith
  have hLpos : (0 : ℚ) < (S.L.card : ℚ) := by
    have := Finset.card_pos.mpr hL; exact_mod_cast this
  rw [div_eq_div_iff hd1.ne' hd2.ne', heqQ] at hpt_eq
  have hmul_eq : (ℓ.card : ℚ) * (S.L.card : ℚ) = (pointDeg S.L p : ℚ) * (S.L.card : ℚ) := by
    linarith
  have hQ_eq : (ℓ.card : ℚ) = (pointDeg S.L p : ℚ) := mul_right_cancel₀ hLpos.ne' hmul_eq
  exact_mod_cast hQ_eq

end DeBruijnErdos

section FanoSharpnessWitness

/-- The `7` lines of the Fano plane `PG(2, 2)` on `Fin 7` (`{i, i + 1, i + 3} mod 7`). -/
def fanoLines : Finset (Finset (Fin 7)) :=
  { ({0, 1, 3} : Finset (Fin 7)),
    {1, 2, 4},
    {2, 3, 5},
    {3, 4, 6},
    {4, 5, 0},
    {5, 6, 1},
    {6, 0, 2} }

/-- **Exact Sharpness Witness (`PG(2, 2)`):** the Fano plane is a `FiniteLinearSpace` with
`P.card = 7` and `L.card = 7`, achieving equality in `de_bruijn_erdos_incidence_theorem`! -/
def fanoPlaneLinearSpace : FiniteLinearSpace (Fin 7) where
  P := Finset.univ
  L := fanoLines
  line_subset := fun _ _ _ _ => Finset.mem_univ _
  line_ge_two := by
    intro ℓ hℓ
    simp only [fanoLines, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  line_lt_all := by
    intro ℓ hℓ
    simp only [fanoLines, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  unique_line := by
    intro p _ q _ hne
    fin_cases p <;> fin_cases q <;> try exact absurd rfl hne
    · exact ⟨{0, 1, 3}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{6, 0, 2}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{0, 1, 3}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{4, 5, 0}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{4, 5, 0}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{6, 0, 2}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{0, 1, 3}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{1, 2, 4}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{0, 1, 3}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{1, 2, 4}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{5, 6, 1}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{5, 6, 1}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{6, 0, 2}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{1, 2, 4}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{2, 3, 5}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{1, 2, 4}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{2, 3, 5}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{6, 0, 2}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{0, 1, 3}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{0, 1, 3}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{2, 3, 5}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{3, 4, 6}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{2, 3, 5}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{3, 4, 6}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{4, 5, 0}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{1, 2, 4}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{1, 2, 4}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{3, 4, 6}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{4, 5, 0}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{3, 4, 6}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{4, 5, 0}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{5, 6, 1}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{2, 3, 5}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{2, 3, 5}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{4, 5, 0}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{5, 6, 1}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{6, 0, 2}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{5, 6, 1}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{6, 0, 2}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{3, 4, 6}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{3, 4, 6}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩
    · exact ⟨{5, 6, 1}, by simp [fanoLines], by intro ℓ hℓ; simp [fanoLines] at hℓ; rcases hℓ with ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩ <;> simp_all⟩

theorem fanoPlane_sharpness :
    fanoPlaneLinearSpace.P.card = 7 ∧ fanoPlaneLinearSpace.L.card = 7 := by
  constructor
  · simp [fanoPlaneLinearSpace]
  · unfold fanoPlaneLinearSpace fanoLines
    dsimp only
    have hne : ∀ {s t : Finset (Fin 7)} (x : Fin 7), x ∈ s → x ∉ t → s ≠ t :=
      fun x h1 h2 heq => h2 (heq ▸ h1)
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 0 (by simp) (by simp), hne 0 (by simp) (by simp), hne 0 (by simp) (by simp),
          hne 1 (by simp) (by simp), hne 0 (by simp) (by simp), hne 1 (by simp) (by simp)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 1 (by simp) (by simp), hne 1 (by simp) (by simp), hne 1 (by simp) (by simp),
          hne 2 (by simp) (by simp), hne 1 (by simp) (by simp)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 2 (by simp) (by simp), hne 2 (by simp) (by simp), hne 2 (by simp) (by simp),
          hne 3 (by simp) (by simp)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 3 (by simp) (by simp), hne 3 (by simp) (by simp), hne 3 (by simp) (by simp)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne 0 (by simp) (by simp), hne 4 (by simp) (by simp)⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]
        exact hne 1 (by simp) (by simp)),
      Finset.card_singleton]

end FanoSharpnessWitness

end ExactFlickerTheorem.Research.PegBoardSprint35
