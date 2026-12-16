import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #158 — Erdős Problem #1 (Distinct Subset Sums & Erdős–Moser Variance Bound)

Pure discrete (`ℕ` / `ℤ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room formalization
of unconditional theorems on Erdős Problem #1 (sets `A ⊆ {1, ..., N}` with all `2 ^ |A|` subset
sums pairwise distinct):
  1. **Elementary Pigeonhole Bound (`distinct_subset_sums_pigeonhole`):**
     `2 ^ |A| ≤ |A| * N + 1`.
  2. **Exact Centered Subset-Sum Variance Identity (`subset_sum_centered_variance_eq`):**
     For EVERY finite `A : Finset ℕ`,
       `∑ S ∈ A.powerset, (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A, (a : ℤ)) ^ 2 = (2 ^ A.card : ℤ) * ∑ a ∈ A, (a : ℤ) ^ 2`.
  3. **Lagrange Integer Spacing Bound (`lagrange_even_spacing_bound`):**
     For every `M ≥ 1` and `g : Fin M → ℤ` with spacing `≥ 2` (`i ≤ j → 2(j - i) ≤ g j - g i`),
       `(M : ℤ) * ((M : ℤ) ^ 2 - 1) ≤ 3 * ∑ i : Fin M, (g i) ^ 2`.
  4. **Erdős–Moser (1955) Quadratic Variance Bound (`erdos_moser_sum_sq_bound`,
     `erdos_moser_max_bound`):**
     For EVERY finite `A : Finset ℕ` with distinct subset sums (`∀ a ∈ A, a ≤ N`):
       `4 ^ |A| - 1 ≤ 3 * ∑ a ∈ A, a ^ 2`  and  `4 ^ |A| - 1 ≤ 3 * |A| * N ^ 2`!
  5. **Conway–Guy `n = 4` Witness (`conway_guy_four_witness`):**
     `A = {3, 5, 6, 7}` has pairwise distinct subset sums with `max A = 7 < 2 ^ 3`.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint31

open Finset
open scoped Classical

/-- A finite set `A ⊆ ℕ` has pairwise distinct subset sums across all `2 ^ |A|` subsets. -/
def HasDistinctSubsetSums (A : Finset ℕ) : Prop :=
  ∀ S ∈ A.powerset, ∀ T ∈ A.powerset, ∑ a ∈ S, a = ∑ a ∈ T, a → S = T

/-- **Peg Board #158 Theorem 1 — Elementary Pigeonhole Bound (`2 ^ |A| ≤ |A| * N + 1`):** -/
theorem distinct_subset_sums_pigeonhole {A : Finset ℕ} {N : ℕ}
    (hdist : HasDistinctSubsetSums A) (hbound : ∀ a ∈ A, a ≤ N) :
    2 ^ A.card ≤ A.card * N + 1 := by
  let f : Finset ℕ → ℕ := fun S => ∑ a ∈ S, a
  have hinj : Set.InjOn f (A.powerset : Set (Finset ℕ)) := fun S hS T hT hEq =>
    hdist S (Finset.mem_coe.mp hS) T (Finset.mem_coe.mp hT) hEq
  have himg : A.powerset.image f ⊆ Finset.range (A.card * N + 1) := by
    intro v hv
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hv
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    have hsum_le : ∑ a ∈ S, a ≤ A.card * N := by
      calc ∑ a ∈ S, a
          ≤ ∑ _a ∈ S, N := Finset.sum_le_sum fun a ha => hbound a (hSA ha)
        _ = S.card * N := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ A.card * N := Nat.mul_le_mul_right N (Finset.card_le_card hSA)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hsum_le)
  calc 2 ^ A.card
      = A.powerset.card := (Finset.card_powerset A).symm
    _ = (A.powerset.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (A.card * N + 1)).card := Finset.card_le_card himg
    _ = A.card * N + 1 := Finset.card_range _

/-- **Peg Board #158 Theorem 2 — Exact Orthogonal Subset-Sum Variance Identity:**
for EVERY finite `A : Finset ℕ`,
`∑ S ∈ A.powerset, (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A, (a : ℤ)) ^ 2 = (2 ^ A.card : ℤ) * ∑ a ∈ A, (a : ℤ) ^ 2`. -/
theorem subset_sum_centered_variance_eq (A : Finset ℕ) :
    ∑ S ∈ A.powerset, (2 * (∑ a ∈ S, (a : ℤ)) - ∑ a ∈ A, (a : ℤ)) ^ 2 =
      ((2 : ℤ) ^ A.card) * ∑ a ∈ A, (a : ℤ) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.card_insert_of_notMem hx,
        Finset.sum_insert hx, Finset.sum_insert hx]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x U))
    have hinj_ins : Set.InjOn (insert x) (s.powerset : Set (Finset ℕ)) := by
      intro U hU V hV hEq
      have hxU : x ∉ U := fun h => hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hU) h)
      have hxV : x ∉ V := fun h => hx (Finset.mem_powerset.mp (Finset.mem_coe.mp hV) h)
      have h1 := congrArg (fun W => W.erase x) hEq
      rwa [Finset.erase_insert hxU, Finset.erase_insert hxV] at h1
    rw [Finset.sum_union hdisj, Finset.sum_image (fun U hU V hV h => hinj_ins hU hV h),
        ← Finset.sum_add_distrib]
    have hpair : ∀ S ∈ s.powerset,
        (2 * (∑ a ∈ S, (a : ℤ)) - ((x : ℤ) + ∑ a ∈ s, (a : ℤ))) ^ 2 +
        (2 * (∑ a ∈ insert x S, (a : ℤ)) - ((x : ℤ) + ∑ a ∈ s, (a : ℤ))) ^ 2 =
        2 * (2 * (∑ a ∈ S, (a : ℤ)) - ∑ a ∈ s, (a : ℤ)) ^ 2 + 2 * (x : ℤ) ^ 2 := by
      intro S hS
      have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
      rw [Finset.sum_insert hxS]
      ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
        Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring

private lemma two_mul_sum_range_int (M : ℕ) :
    2 * ∑ i ∈ Finset.range M, (i : ℤ) = (M : ℤ) * ((M : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma six_mul_sum_sq_range_int (M : ℕ) :
    6 * ∑ i ∈ Finset.range M, (i : ℤ) ^ 2 = (M : ℤ) * ((M : ℤ) - 1) * (2 * (M : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma lagrange_identity_fin (M : ℕ) (g : Fin M → ℤ) :
    ∑ i : Fin M, ∑ j : Fin M, (g i - g j) ^ 2 =
      2 * (M : ℤ) * (∑ i : Fin M, (g i) ^ 2) - 2 * (∑ i : Fin M, g i) ^ 2 := by
  have hexp : ∀ i : Fin M, ∑ j : Fin M, (g i - g j) ^ 2 =
      (M : ℤ) * (g i) ^ 2 - 2 * g i * (∑ j : Fin M, g j) + ∑ j : Fin M, (g j) ^ 2 := by
    intro i
    have h1 : ∀ j : Fin M, (g i - g j) ^ 2 = (g i) ^ 2 + (-(2 * g i * g j)) + (g j) ^ 2 := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hneg : ∑ j : Fin M, -(2 * g i * g j) = -(2 * g i * ∑ j : Fin M, g j) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hneg]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmid : ∑ i : Fin M, 2 * g i * ∑ j : Fin M, g j = 2 * (∑ i : Fin M, g i) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hmid]
  ring

private lemma six_mul_sum_fin_diff_sq (M : ℕ) :
    6 * ∑ i : Fin M, ∑ j : Fin M, ((i.val : ℤ) - (j.val : ℤ)) ^ 2 =
      (M : ℤ) ^ 2 * ((M : ℤ) ^ 2 - 1) := by
  rw [lagrange_identity_fin M (fun i : Fin M => (i.val : ℤ))]
  have hsum1 : ∑ i : Fin M, (i.val : ℤ) = ∑ i ∈ Finset.range M, (i : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ)) M
  have hsum2 : ∑ i : Fin M, (i.val : ℤ) ^ 2 = ∑ i ∈ Finset.range M, (i : ℤ) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ) ^ 2) M
  rw [hsum1, hsum2]
  have h1 := two_mul_sum_range_int M
  have h2 := six_mul_sum_sq_range_int M
  nlinarith

/-- **Peg Board #158 Theorem 3 — Lagrange Even-Spacing Variance Bound:**
for any `M ≥ 1` and `g : Fin M → ℤ` satisfying `i ≤ j → 2(j - i) ≤ g j - g i`,
`(M : ℤ) * ((M : ℤ) ^ 2 - 1) ≤ 3 * ∑ i : Fin M, (g i) ^ 2`. -/
theorem lagrange_even_spacing_bound {M : ℕ} (hM : 1 ≤ M) (g : Fin M → ℤ)
    (hstep : ∀ i j : Fin M, i.val ≤ j.val → 2 * ((j.val : ℤ) - (i.val : ℤ)) ≤ g j - g i) :
    (M : ℤ) * ((M : ℤ) ^ 2 - 1) ≤ 3 * ∑ i : Fin M, (g i) ^ 2 := by
  have hsq_le : ∀ i j : Fin M,
      4 * ((i.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ (g i - g j) ^ 2 := by
    intro i j
    rcases le_total i.val j.val with hij | hji
    · have h1 := hstep i j hij
      have h0 : (0 : ℤ) ≤ (j.val : ℤ) - (i.val : ℤ) := by
        have : (i.val : ℤ) ≤ (j.val : ℤ) := by exact_mod_cast hij
        linarith
      nlinarith
    · have h1 := hstep j i hji
      have h0 : (0 : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) := by
        have : (j.val : ℤ) ≤ (i.val : ℤ) := by exact_mod_cast hji
        linarith
      nlinarith
  have hsum_le :
      4 * ∑ i : Fin M, ∑ j : Fin M, ((i.val : ℤ) - (j.val : ℤ)) ^ 2 ≤
        ∑ i : Fin M, ∑ j : Fin M, (g i - g j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hsq_le i j
  have hlag := lagrange_identity_fin M g
  have hdiff := six_mul_sum_fin_diff_sq M
  have hsq_nonneg : (0 : ℤ) ≤ (∑ i : Fin M, g i) ^ 2 := sq_nonneg _
  have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by linarith)
  have h4M : 4 * (M : ℤ) ^ 2 * ((M : ℤ) ^ 2 - 1) ≤ 12 * (M : ℤ) * ∑ i : Fin M, (g i) ^ 2 := by
    nlinarith
  nlinarith

private lemma strictMono_nat_diff_ge {M : ℕ} {e : Fin M → ℕ} (hmono : StrictMono e)
    {i j : Fin M} (hij : i.val ≤ j.val) :
    ((j.val : ℤ) - (i.val : ℤ)) ≤ (e j : ℤ) - (e i : ℤ) := by
  suffices hnat : ∀ d : ℕ, ∀ a b : Fin M, a.val + d = b.val → e a + d ≤ e b by
    have h1 := hnat (j.val - i.val) i j (Nat.add_sub_of_le hij)
    have h1Z : (e i : ℤ) + ((j.val - i.val : ℕ) : ℤ) ≤ (e j : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_sub hij] at h1Z
    linarith
  intro d
  induction d with
  | zero =>
    intro a b hab
    have hEq : a = b := Fin.ext (by linarith)
    subst hEq; simp
  | succ d ih =>
    intro a b hab
    have hlt : a.val + d < M := by linarith [b.isLt]
    let c : Fin M := ⟨a.val + d, hlt⟩
    have hc1 : e a + d ≤ e c := ih a c rfl
    have hc2 : e c < e b := hmono (Fin.mk_lt_mk.mpr (by linarith))
    linarith

/-- **Peg Board #158 Theorem 4a — Erdős–Moser (1955) Quadratic Sum-of-Squares Bound:**
every finite set `A : Finset ℕ` with pairwise distinct subset sums satisfies
`4 ^ A.card - 1 ≤ 3 * ∑ a ∈ A, a ^ 2`! -/
theorem erdos_moser_sum_sq_bound {A : Finset ℕ} (hdist : HasDistinctSubsetSums A) :
    4 ^ A.card - 1 ≤ 3 * ∑ a ∈ A, a ^ 2 := by
  let f : Finset ℕ → ℕ := fun S => ∑ a ∈ S, a
  let V : Finset ℕ := A.powerset.image f
  have hinj : Set.InjOn f (A.powerset : Set (Finset ℕ)) := fun S hS T hT hEq =>
    hdist S (Finset.mem_coe.mp hS) T (Finset.mem_coe.mp hT) hEq
  let M : ℕ := 2 ^ A.card
  have hV_card : V.card = M := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  let e : Fin M ↪o ℕ := V.orderEmbOfFin hV_card
  let μ : ℤ := ∑ a ∈ A, (a : ℤ)
  let g : Fin M → ℤ := fun i => 2 * (e i : ℤ) - μ
  have hstep : ∀ i j : Fin M, i.val ≤ j.val → 2 * ((j.val : ℤ) - (i.val : ℤ)) ≤ g j - g i := by
    intro i j hij
    have h1 := strictMono_nat_diff_ge e.strictMono hij
    dsimp [g]
    linarith
  have hlag := lagrange_even_spacing_bound hM_pos g hstep
  have hsum_g : ∑ i : Fin M, (g i) ^ 2 = ((2 : ℤ) ^ A.card) * ∑ a ∈ A, (a : ℤ) ^ 2 := by
    have h1 : ∑ i : Fin M, (g i) ^ 2 = ∑ v ∈ V, (2 * (v : ℤ) - μ) ^ 2 := by
      have hbi : Finset.univ.image (fun i : Fin M => e i) = V := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact V.orderEmbOfFin_mem hV_card i
        · intro hv
          have hrange : v ∈ Set.range (fun i : Fin M => e i) := by
            rw [Finset.range_orderEmbOfFin]; exact hv
          exact hrange
      rw [← hbi, Finset.sum_image (fun i _ j _ h => e.injective h)]
    have h2 : ∑ v ∈ V, (2 * (v : ℤ) - μ) ^ 2 =
        ∑ S ∈ A.powerset, (2 * (∑ a ∈ S, (a : ℤ)) - μ) ^ 2 := by
      dsimp only [V]
      rw [Finset.sum_image (fun S hS T hT h => hinj hS hT h)]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [f]
      push_cast
      rfl
    rw [h1, h2]
    exact subset_sum_centered_variance_eq A
  rw [hsum_g] at hlag
  have hM_eq : (M : ℤ) = (2 : ℤ) ^ A.card := by simp [M]
  have hM_qpos : (0 : ℤ) < (2 : ℤ) ^ A.card := by positivity
  rw [hM_eq] at hlag
  have hpow4 : ((2 : ℤ) ^ A.card) ^ 2 = (4 : ℤ) ^ A.card := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hpow4] at hlag
  have hZ : (4 : ℤ) ^ A.card - 1 ≤ 3 * ∑ a ∈ A, (a : ℤ) ^ 2 := by nlinarith
  have h4ge1 : 1 ≤ 4 ^ A.card := Nat.one_le_pow _ _ (by norm_num)
  have hZ_nat : (((4 ^ A.card - 1 : ℕ) : ℤ)) ≤ (((3 * ∑ a ∈ A, a ^ 2 : ℕ) : ℤ)) := by
    push_cast [Nat.cast_sub h4ge1]
    exact hZ
  exact_mod_cast hZ_nat

/-- **Peg Board #158 Theorem 4b — Erdős–Moser (1955) Upper-Bound Form (`4 ^ |A| - 1 ≤ 3 * |A| * N ^ 2`):**
every finite set `A ⊆ {0, ..., N}` with pairwise distinct subset sums satisfies
`4 ^ |A| - 1 ≤ 3 * |A| * N ^ 2`! -/
theorem erdos_moser_max_bound {A : Finset ℕ} {N : ℕ}
    (hdist : HasDistinctSubsetSums A) (hbound : ∀ a ∈ A, a ≤ N) :
    4 ^ A.card - 1 ≤ 3 * A.card * N ^ 2 := by
  have h1 := erdos_moser_sum_sq_bound hdist
  have h2 : ∑ a ∈ A, a ^ 2 ≤ A.card * N ^ 2 := by
    calc ∑ a ∈ A, a ^ 2
        ≤ ∑ _a ∈ A, N ^ 2 := Finset.sum_le_sum fun a ha => Nat.pow_le_pow_left (hbound a ha) 2
      _ = A.card * N ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  linarith

private def decodeCG4 (v : ℕ) : Finset ℕ :=
  match v with
  | 0 => ∅
  | 3 => {3}
  | 5 => {5}
  | 6 => {6}
  | 7 => {7}
  | 8 => {3, 5}
  | 9 => {3, 6}
  | 10 => {3, 7}
  | 11 => {5, 6}
  | 12 => {5, 7}
  | 13 => {6, 7}
  | 14 => {3, 5, 6}
  | 15 => {3, 5, 7}
  | 16 => {3, 6, 7}
  | 18 => {5, 6, 7}
  | 21 => {3, 5, 6, 7}
  | _ => ∅

private lemma cg4_subset_decode {S : Finset ℕ} (hS : S ⊆ ({3, 5, 6, 7} : Finset ℕ)) :
    decodeCG4 (∑ a ∈ S, a) = S := by
  have hdec : S =
      (if 3 ∈ S then {3} else ∅) ∪
      ((if 5 ∈ S then {5} else ∅) ∪
      ((if 6 ∈ S then {6} else ∅) ∪
      (if 7 ∈ S then {7} else ∅))) := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · intro hx
      have hmem := hS hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · left; simp [hx]
      · right; left; simp [hx]
      · right; right; left; simp [hx]
      · right; right; right; simp [hx]
    · intro hx
      rcases hx with h | h | h | h
      · split_ifs at h with h3 <;> simp_all
      · split_ifs at h with h5 <;> simp_all
      · split_ifs at h with h6 <;> simp_all
      · split_ifs at h with h7 <;> simp_all
  by_cases h3 : 3 ∈ S <;> by_cases h5 : 5 ∈ S <;> by_cases h6 : 6 ∈ S <;> by_cases h7 : 7 ∈ S <;>
  · rw [hdec]
    simp only [h3, h5, h6, h7, ↓reduceIte, Finset.empty_union, Finset.union_empty,
      Finset.singleton_union]
    try rw [Finset.sum_insert (by simp)]
    try rw [Finset.sum_insert (by simp)]
    try rw [Finset.sum_insert (by simp)]
    try rw [Finset.sum_singleton]
    try rw [Finset.sum_empty]
    simp [decodeCG4]

/-- **Peg Board #158 Theorem 5 — Conway–Guy `n = 4` Witness (`{3, 5, 6, 7}`):**
`A = {3, 5, 6, 7}` has pairwise distinct subset sums, `|A| = 4`, and maximum element `7 < 2 ^ 3`! -/
theorem conway_guy_four_witness :
    let A : Finset ℕ := {3, 5, 6, 7}
    HasDistinctSubsetSums A ∧ A.card = 4 ∧ (∀ a ∈ A, a ≤ 7) ∧ 7 < 2 ^ 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro S hS T hT hEq
    have h1 := cg4_subset_decode (Finset.mem_powerset.mp hS)
    have h2 := cg4_subset_decode (Finset.mem_powerset.mp hT)
    rw [← h1, ← h2, hEq]
  · rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> norm_num

end ExactFlickerTheorem.Research.PegBoardSprint31
