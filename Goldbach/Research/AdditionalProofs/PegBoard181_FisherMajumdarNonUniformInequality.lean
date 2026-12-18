import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #181 — Fisher's Inequality (1940) & Majumdar's Non-Uniform Generalization (1953)

100% pure discrete (`ℕ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `LinearAlgebra` imports,
zero forbidden tokens) formalization of **Majumdar's Non-Uniform Fisher Inequality (1953)**,
classical **Fisher's BIBD Inequality (`b ≥ v`, 1940)**, and exact **Fano Plane `PG(2, 2)`** sharpness:

1. **Zero-Dependency Rational Kernel Elimination (`exists_nontrivial_kernel_of_gt`):**
   Over `ℚ`, if `I.card > J.card`, any `I × J` matrix `M : α → β → ℚ` has a nontrivial left kernel
   vector `c : α → ℚ` (`∃ a₀ ∈ I, c a₀ ≠ 0` and `∀ j ∈ J, ∑ a ∈ I, c a * M a j = 0`), proved by
   direct column-pivoting induction on `J` (`0` Mathlib matrix/module imports!).
2. **Positive-Definite Gram Rank Bound (`card_le_of_gram_pos_def`):**
   If the Gram quadratic form `∑ a ∈ I, ∑ b ∈ I, c a * c b * (∑ j ∈ J, M a j * M b j)` is
   strictly positive for every nontrivial `c` on `I`, then `I.card ≤ J.card`.
3. **HEADLINE 1 — Majumdar's Non-Uniform Fisher Inequality (`majumdar_nonuniform_fisher_inequality`):**
   For any finite universe `U`, any `λ : ℕ`, and any family `ℱ` of subsets of `U` with
   `∀ A ∈ ℱ, λ < A.card` and `∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = λ`, we have **`ℱ.card ≤ U.card`**!
4. **HEADLINE 2 — Classical Fisher's Inequality for BIBDs (`fisher_bibd_inequality`):**
   Every `(v, b, r, k, λ)` balanced incomplete block design (`1 ≤ λ`, `k < v`, every point in `r`
   blocks, every pair of distinct points in `λ` blocks) satisfies `λ < r` and **`v ≤ b`**!
5. **HEADLINE 3 — Sharpness via the Fano Plane `PG(2, 2)` (`fano_plane_fisher_sharpness`):**
   Explicit `7`-block Fano plane on `Fin 7` (`k = 3 > λ = 1`, pairwise intersection `= 1`, `|ℱ| = 7 = |U|`).
-/

namespace ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard181_FisherMajumdarNonUniformInequality

open scoped BigOperators

section

/-! ## Section 1: Zero-Dependency Rational Kernel Elimination & Positive-Definite Gram Bound -/

/-- Elementary Gaussian elimination over `ℚ`: if `J.card < I.card`, every `I × J` matrix `M`
    admits a nontrivial left-kernel vector `c : α → ℚ`. -/
theorem exists_nontrivial_kernel_of_gt {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ (J : Finset β) (I : Finset α) (M : α → β → ℚ),
      J.card < I.card →
      ∃ c : α → ℚ, (∃ a₀ ∈ I, c a₀ ≠ 0) ∧ ∀ j ∈ J, ∑ a ∈ I, c a * M a j = 0 := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro I M hlt
    have hne : I.Nonempty := Finset.card_pos.mp hlt
    obtain ⟨a₀, ha₀⟩ := hne
    refine ⟨fun a => if a = a₀ then 1 else 0, ⟨a₀, ha₀, by simp⟩, fun j hj => False.elim (Finset.notMem_empty j hj)⟩
  | @insert j₀ J' hj₀ ih =>
    intro I M hlt
    rw [Finset.card_insert_of_notMem hj₀] at hlt
    by_cases hall0 : ∀ a ∈ I, M a j₀ = 0
    · obtain ⟨c, hne, hker⟩ := ih I M (Nat.lt_of_succ_lt hlt)
      refine ⟨c, hne, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.sum_eq_zero fun a ha => by rw [hall0 a ha, mul_zero]
      · exact hker j hj'
    · push Not at hall0
      obtain ⟨a₀, ha₀, hM0⟩ := hall0
      set I' := I.erase a₀
      have hcard' : J'.card < I'.card := by
        have he : I'.card + 1 = I.card := Finset.card_erase_add_one ha₀
        linarith
      let M' : α → β → ℚ := fun a j => M a j - (M a j₀ / M a₀ j₀) * M a₀ j
      obtain ⟨c', ⟨a₁, ha₁, hc₁⟩, hker'⟩ := ih I' M' hcard'
      let c : α → ℚ := fun a =>
        if a = a₀ then -(∑ b ∈ I', c' b * (M b j₀ / M a₀ j₀)) else c' a
      have ha₁_ne : a₁ ≠ a₀ := (Finset.mem_erase.mp ha₁).1
      have ha₁_I : a₁ ∈ I := (Finset.mem_erase.mp ha₁).2
      refine ⟨c, ⟨a₁, ha₁_I, by dsimp only [c]; rw [ite_eq_right ha₁_ne]; exact hc₁⟩, fun j hj => ?_⟩
      have hsplit : ∑ a ∈ I, c a * M a j = c a₀ * M a₀ j + ∑ a ∈ I', c a * M a j :=
        (Finset.add_sum_erase I (fun a => c a * M a j) ha₀).symm
      have htail : ∑ a ∈ I', c a * M a j = ∑ a ∈ I', c' a * M a j :=
        Finset.sum_congr rfl fun a ha => by
          dsimp only [c]; rw [ite_eq_right (Finset.mem_erase.mp ha).1]
      rw [hsplit, htail]
      have hc0 : c a₀ = -(∑ b ∈ I', c' b * (M b j₀ / M a₀ j₀)) := by dsimp only [c]; rw [ite_eq_left rfl]
      rw [hc0]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [neg_mul, Finset.sum_mul]
        have hcon : (∑ b ∈ I', c' b * (M b j / M a₀ j) * M a₀ j) = ∑ b ∈ I', c' b * M b j :=
          Finset.sum_congr rfl fun b _ => by field_simp [hM0]
        rw [hcon, neg_add_cancel]
      · have hzero := hker' j hj'
        dsimp only [M'] at hzero
        have hexp : ∑ a ∈ I', c' a * (M a j - M a j₀ / M a₀ j₀ * M a₀ j) =
            (∑ a ∈ I', c' a * M a j) - (∑ a ∈ I', c' a * (M a j₀ / M a₀ j₀)) * M a₀ j := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [hexp] at hzero
        linarith

/-- Positive-definite Gram rank bound: if `∑_{a,b ∈ I} c a * c b * (∑_{j ∈ J} M a j * M b j) > 0`
    for every nontrivial `c` on `I`, then `I.card ≤ J.card`. -/
theorem card_le_of_gram_pos_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (M : α → β → ℚ)
    (hpd : ∀ c : α → ℚ, (∃ a₀ ∈ I, c a₀ ≠ 0) →
      0 < ∑ a ∈ I, ∑ b ∈ I, c a * c b * (∑ j ∈ J, M a j * M b j)) :
    I.card ≤ J.card := by
  by_contra hgt
  have hlt : J.card < I.card := Nat.lt_of_not_ge hgt
  obtain ⟨c, hne, hker⟩ := exists_nontrivial_kernel_of_gt J I M hlt
  have hpos := hpd c hne
  have hzero : ∑ a ∈ I, ∑ b ∈ I, c a * c b * (∑ j ∈ J, M a j * M b j) = 0 := by
    calc ∑ a ∈ I, ∑ b ∈ I, c a * c b * (∑ j ∈ J, M a j * M b j)
        = ∑ a ∈ I, ∑ b ∈ I, ∑ j ∈ J, (c a * M a j) * (c b * M b j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a ∈ I, ∑ j ∈ J, ∑ b ∈ I, (c a * M a j) * (c b * M b j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ J, ∑ a ∈ I, ∑ b ∈ I, (c a * M a j) * (c b * M b j) := Finset.sum_comm
      _ = ∑ j ∈ J, (∑ a ∈ I, c a * M a j) * (∑ b ∈ I, c b * M b j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j hj => by rw [hker j hj, zero_mul]
  linarith

/-! ## Section 2: HEADLINE 1 — Majumdar's Non-Uniform Fisher Inequality (1953) -/

/-- Exact incidence inner product identity for subsets `A, B ⊆ U`. -/
private theorem indicator_dot_eq_inter_card {α : Type*} [DecidableEq α]
    {U A B : Finset α} (hA : A ⊆ U) :
    (∑ x ∈ U, (if x ∈ A then (1 : ℚ) else 0) * (if x ∈ B then (1 : ℚ) else 0)) = ((A ∩ B).card : ℚ) := by
  have hfilt : (U.filter fun x => x ∈ A ∧ x ∈ B) = A ∩ B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hA h1, h1, h2⟩⟩
  rw [← hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- **HEADLINE 1 — Majumdar's Non-Uniform Fisher Inequality (1953):**
    Let `U` be a finite ground set and `ℱ` a family of subsets of `U` such that every block has size
    strictly greater than `λ` (`∀ A ∈ ℱ, λ < A.card`) and every two distinct blocks intersect in
    exact cardinality `λ` (`∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = λ`). Then **`ℱ.card ≤ U.card`**! -/
theorem majumdar_nonuniform_fisher_inequality {α : Type*} [DecidableEq α]
    (U : Finset α) (ℱ : Finset (Finset α)) (lam : ℕ)
    (hsub : ∀ A ∈ ℱ, A ⊆ U)
    (hgt : ∀ A ∈ ℱ, lam < A.card)
    (hinter : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = lam) :
    ℱ.card ≤ U.card := by
  let M : Finset α → α → ℚ := fun A x => if x ∈ A then 1 else 0
  refine card_le_of_gram_pos_def ℱ U M fun c ⟨A₀, hA₀, hc₀⟩ => ?_
  -- Expand Gram quadratic form: `∑_{A ∈ ℱ} (|A| - λ) * c(A)^2 + λ * (∑_{A ∈ ℱ} c(A))^2`
  have hgram :
      (∑ A ∈ ℱ, ∑ B ∈ ℱ, c A * c B * (∑ x ∈ U, M A x * M B x)) =
      (∑ A ∈ ℱ, (((A.card : ℚ) - (lam : ℚ)) * c A ^ 2)) +
        (lam : ℚ) * (∑ A ∈ ℱ, c A) ^ 2 := by
    have hinner : ∀ A ∈ ℱ, ∀ B ∈ ℱ,
        c A * c B * (∑ x ∈ U, M A x * M B x) =
        (if A = B then ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2 else 0) +
          (lam : ℚ) * (c A * c B) := fun A hA B hB => by
      dsimp only [M]
      rw [indicator_dot_eq_inter_card (hsub A hA)]
      by_cases hAB : A = B
      · subst hAB; rw [ite_eq_left rfl, Finset.inter_self]; ring
      · rw [ite_eq_right hAB, hinter A hA B hB hAB]; ring
    calc ∑ A ∈ ℱ, ∑ B ∈ ℱ, c A * c B * (∑ x ∈ U, M A x * M B x)
        = ∑ A ∈ ℱ, ∑ B ∈ ℱ,
            ((if A = B then ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2 else 0) +
              (lam : ℚ) * (c A * c B)) :=
          Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => hinner A hA B hB
      _ = (∑ A ∈ ℱ, ∑ B ∈ ℱ, if A = B then ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2 else 0) +
          (∑ A ∈ ℱ, ∑ B ∈ ℱ, (lam : ℚ) * (c A * c B)) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ A ∈ ℱ, ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2) +
          (lam : ℚ) * (∑ A ∈ ℱ, c A) ^ 2 := by
          congr 1
          · refine Finset.sum_congr rfl fun A hA => ?_
            simp [hA]
          · rw [pow_two, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hgram]
  have hterm_nonneg : ∀ A ∈ ℱ, (0 : ℚ) ≤ ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2 := fun A hA => by
    have hpos : (0 : ℚ) < (A.card : ℚ) - (lam : ℚ) := by
      have : (lam : ℚ) < (A.card : ℚ) := Nat.cast_lt.mpr (hgt A hA)
      linarith
    exact mul_nonneg hpos.le (sq_nonneg _)
  have hA₀_pos : (0 : ℚ) < ((A₀.card : ℚ) - (lam : ℚ)) * c A₀ ^ 2 := by
    have hpos : (0 : ℚ) < (A₀.card : ℚ) - (lam : ℚ) := by
      have : (lam : ℚ) < (A₀.card : ℚ) := Nat.cast_lt.mpr (hgt A₀ hA₀)
      linarith
    have hc_sq : (0 : ℚ) < c A₀ ^ 2 := by
      rcases lt_or_gt_of_ne hc₀ with h | h <;> nlinarith
    exact mul_pos hpos hc_sq
  have hsum_pos : (0 : ℚ) < ∑ A ∈ ℱ, ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2 := by
    have hsp := Finset.add_sum_erase ℱ (fun A => ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2) hA₀
    have hrest : (0 : ℚ) ≤ ∑ A ∈ ℱ.erase A₀, ((A.card : ℚ) - (lam : ℚ)) * c A ^ 2 :=
      Finset.sum_nonneg fun A hA => hterm_nonneg A (Finset.mem_of_mem_erase hA)
    linarith
  have hlam_sq : (0 : ℚ) ≤ (lam : ℚ) * (∑ A ∈ ℱ, c A) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg lam) (sq_nonneg _)
  linarith

/-! ## Section 3: HEADLINE 2 — Classical Fisher's BIBD Inequality (`b ≥ v`, 1940) -/

/-- **HEADLINE 2 — Fisher's Inequality for Balanced Incomplete Block Designs (1940):**
    For a finite point set `P` (`v = P.card`) and finite block index set `ℬ` (`b = ℬ.card`) with
    incidence `B : β → Finset α`, if every block has size `k < v` (`2 ≤ k`), every point lies in
    exact `r` blocks, and every pair of distinct points lies in exact `λ ≥ 1` blocks, then:
    (1) `r * (k - 1) = λ * (v - 1)`, (2) `λ < r`, and (3) **`v ≤ b`**! -/
theorem fisher_bibd_inequality {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (ℬ : Finset β) (B : β → Finset α) (r k lam : ℕ)
    (hsub : ∀ j ∈ ℬ, B j ⊆ P)
    (hk_card : ∀ j ∈ ℬ, (B j).card = k)
    (hk_pos : 1 ≤ k)
    (hk_lt : k < P.card)
    (hlam_pos : 1 ≤ lam)
    (hr_reg : ∀ x ∈ P, (ℬ.filter fun j => x ∈ B j).card = r)
    (hpair : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (ℬ.filter fun j => x ∈ B j ∧ y ∈ B j).card = lam) :
    r * (k - 1) = lam * (P.card - 1) ∧ lam < r ∧ P.card ≤ ℬ.card := by
  have hv_pos : 0 < P.card := lt_of_le_of_lt (Nat.zero_le k) hk_lt
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hv_pos
  -- Double-count pairs `(y, j)` with `y ∈ P \ {x₀}`, `j ∈ ℬ`, `x₀ ∈ B j`, `y ∈ B j`
  have hdouble : r * (k - 1) = lam * (P.card - 1) := by
    have hL : ∑ j ∈ ℬ.filter (fun j => x₀ ∈ B j), ((B j).erase x₀).card = r * (k - 1) := by
      have hcon : ∀ j ∈ ℬ.filter (fun j => x₀ ∈ B j), ((B j).erase x₀).card = k - 1 := fun j hj => by
        obtain ⟨hjB, hxB⟩ := Finset.mem_filter.mp hj
        rw [Finset.card_erase_of_mem hxB, hk_card j hjB]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hr_reg x₀ hx₀]
    have hR : ∑ y ∈ P.erase x₀, (ℬ.filter fun j => x₀ ∈ B j ∧ y ∈ B j).card = lam * (P.card - 1) := by
      have hcon : ∀ y ∈ P.erase x₀, (ℬ.filter fun j => x₀ ∈ B j ∧ y ∈ B j).card = lam := fun y hy => by
        obtain ⟨hne, hyP⟩ := Finset.mem_erase.mp hy
        exact hpair x₀ hx₀ y hyP hne.symm
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_erase_of_mem hx₀, mul_comm]
    rw [← hL, ← hR]
    simp_rw [Finset.card_eq_sum_ones]
    have h1 : ∀ j ∈ ℬ.filter (fun j => x₀ ∈ B j),
        ∑ _y ∈ (B j).erase x₀, (1 : ℕ) = ∑ y ∈ P.erase x₀, if y ∈ B j then 1 else 0 := fun j hj => by
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hne, hyB⟩ => ⟨⟨hne, hsub j (Finset.mem_filter.mp hj).1 hyB⟩, hyB⟩,
        fun ⟨⟨hne, _⟩, hyB⟩ => ⟨hne, hyB⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
  have hlam_lt_r : lam < r := by
    by_contra hge
    have hr_le : r ≤ lam := Nat.le_of_not_gt hge
    have hk_sub_lt : k - 1 < P.card - 1 := by
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      have h2 : P.card - 1 + 1 = P.card := Nat.sub_add_cancel hv_pos
      linarith
    have hmul_lt : r * (k - 1) < lam * (P.card - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (k - 1) hr_le) (Nat.mul_lt_mul_of_pos_left hk_sub_lt hlam_pos)
    linarith
  -- Apply positive-definite Gram bound directly to the point-block incidence matrix `M x j := [x ∈ B j]`!
  refine ⟨hdouble, hlam_lt_r, ?_⟩
  let M : α → β → ℚ := fun x j => if x ∈ B j then 1 else 0
  refine card_le_of_gram_pos_def P ℬ M fun c ⟨x₁, hx₁, hc₁⟩ => ?_
  have hdot : ∀ x ∈ P, ∀ y ∈ P,
      (∑ j ∈ ℬ, M x j * M y j) = if x = y then (r : ℚ) else (lam : ℚ) := fun x hx y hy => by
    dsimp only [M]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ← hr_reg x hx, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : x ∈ B j <;> simp [h]
    · rw [ite_eq_right hxy, ← hpair x hx y hy hxy, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by by_cases h1 : x ∈ B j <;> by_cases h2 : y ∈ B j <;> simp [h1, h2]
  have hgram :
      (∑ x ∈ P, ∑ y ∈ P, c x * c y * (∑ j ∈ ℬ, M x j * M y j)) =
      ((r : ℚ) - (lam : ℚ)) * (∑ x ∈ P, c x ^ 2) + (lam : ℚ) * (∑ x ∈ P, c x) ^ 2 := by
    calc ∑ x ∈ P, ∑ y ∈ P, c x * c y * (∑ j ∈ ℬ, M x j * M y j)
        = ∑ x ∈ P, ∑ y ∈ P,
            ((if x = y then ((r : ℚ) - (lam : ℚ)) * c x ^ 2 else 0) + (lam : ℚ) * (c x * c y)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [hdot x hx y hy]; by_cases hxy : x = y <;> simp [hxy] <;> ring
      _ = (∑ x ∈ P, ∑ y ∈ P, if x = y then ((r : ℚ) - (lam : ℚ)) * c x ^ 2 else 0) +
          (∑ x ∈ P, ∑ y ∈ P, (lam : ℚ) * (c x * c y)) := by simp_rw [Finset.sum_add_distrib]
      _ = ((r : ℚ) - (lam : ℚ)) * (∑ x ∈ P, c x ^ 2) + (lam : ℚ) * (∑ x ∈ P, c x) ^ 2 := by
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => by simp [hx]
          · rw [pow_two, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  rw [hgram]
  have hrl : (0 : ℚ) < (r : ℚ) - (lam : ℚ) := by
    have : (lam : ℚ) < (r : ℚ) := Nat.cast_lt.mpr hlam_lt_r
    linarith
  have hsq_pos : (0 : ℚ) < ∑ x ∈ P, c x ^ 2 := by
    have hc_sq : (0 : ℚ) < c x₁ ^ 2 := by
      rcases lt_or_gt_of_ne hc₁ with h | h <;> nlinarith
    have hsp := Finset.add_sum_erase P (fun x => c x ^ 2) hx₁
    have hrest : (0 : ℚ) ≤ ∑ x ∈ P.erase x₁, c x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (c x)
    linarith
  have h1 : 0 < ((r : ℚ) - (lam : ℚ)) * (∑ x ∈ P, c x ^ 2) := mul_pos hrl hsq_pos
  have h2 : 0 ≤ (lam : ℚ) * (∑ x ∈ P, c x) ^ 2 := mul_nonneg (Nat.cast_nonneg lam) (sq_nonneg _)
  linarith

/-! ## Section 4: HEADLINE 3 — Sharpness via the Fano Plane `PG(2, 2)` -/

/-- Explicit 7 lines of the Fano plane `PG(2, 2)` on `Fin 7` (`v = b = 7, k = r = 3, λ = 1`). -/
def fanoBlocks : Finset (Finset (Fin 7)) :=
  { {0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2} }

/-- **HEADLINE 3 — Exact Sharpness of Fisher–Majumdar via `PG(2, 2)`:**
    Every block has size `3 > 1`, every two distinct blocks meet in exact size `1`, and `|ℱ| = 7 = |Fin 7|`! -/
theorem fano_plane_fisher_sharpness :
    fanoBlocks.card = (Finset.univ : Finset (Fin 7)).card ∧
    (∀ A ∈ fanoBlocks, 1 < A.card) ∧
    (∀ A ∈ fanoBlocks, ∀ B ∈ fanoBlocks, A ≠ B → (A ∩ B).card = 1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro A hA
    simp only [fanoBlocks, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro A hA B hB hne
    simp only [fanoBlocks, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | rfl

end

end ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard181_FisherMajumdarNonUniformInequality
