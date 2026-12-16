import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #159 — Erdős Problem #30 (Sidon Sets: Erdős–Turán 1941 / Lindström 1969)

Pure discrete (`ℕ` / `ℤ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room formalization
of unconditional theorems on Erdős Problem #30 (Sidon / `B_2` sets `A ⊆ {1, ..., N}`):
  1. **Elementary Difference Bound (`sidon_elementary_bound`):**
     `A.card * (A.card - 1) ≤ 2 * (N - 1)`.
  2. **Erdős–Turán (1941) / Lindström (1969) Shifted-Interval Master Inequality
     (`sidon_erdos_turan_lindstrom_master`):**
     For EVERY Sidon set `A ⊆ {1, ..., N}` and EVERY window width `M ≥ 1`:
       `M * A.card ^ 2 ≤ (N + M - 1) * (A.card + M - 1)`!
  3. **Explicit All-`N` Erdős–Turán / Lindström Upper Bound (`sidon_erdos_turan_explicit_bound`):**
     For EVERY `N ≥ 1` and EVERY Sidon set `A ⊆ {1, ..., N}`:
       `A.card ≤ Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 2`!
  4. **Explicit Maximal Witness (`sidon_witness_five_in_twelve`):**
     `A = {1, 2, 5, 10, 12} ⊆ {1, ..., 12}` is a Sidon set of size `5`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint31

open Finset
open scoped Classical

/-- A finite set `A ⊆ ℕ` is a Sidon (`B_2`) set iff all unordered pair sums `a + b` are distinct. -/
def IsSidonSet (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- In a Sidon set, positive differences `b - a` (`a < b`) are pairwise distinct. -/
private lemma sidon_diff_inj {A : Finset ℕ} (hS : IsSidonSet A) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1)
      (((A ×ˢ A).filter (fun p => p.1 < p.2)) : Set (ℕ × ℕ)) := by
  intro ⟨a, b⟩ hab ⟨c, d⟩ hcd hEq
  dsimp only at hEq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab hcd
  have hsum : b + c = d + a := by
    have h1 := Nat.sub_add_cancel (le_of_lt hab.2)
    have h2 := Nat.sub_add_cancel (le_of_lt hcd.2)
    linarith
  have hcase := hS b hab.1.2 c hcd.1.1 d hcd.1.2 a hab.1.1 hsum
  rcases hcase with ⟨rfl, rfl⟩ | ⟨hba, hcd_eq⟩
  · rfl
  · exfalso; linarith [hab.2, hcd.2]

/-- Exact cardinality `2 * #{(a, b) ∈ A × A | a < b} = |A| * (|A| - 1)`. -/
private lemma two_mul_card_lt_pairs (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter (fun p => p.1 < p.2)).card = A.card * (A.card - 1) := by
  let Plt := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let Pgt := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let Peq := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hswap : Pgt = Plt.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Pgt, Plt, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩; exact ⟨b, a, ⟨⟨hb, ha⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl, rfl⟩; exact ⟨⟨hy, hx⟩, hlt⟩
  have hgt_eq : Pgt.card = Plt.card := by
    rw [hswap]
    exact Finset.card_image_of_injective Plt Prod.swap_injective
  have heq_card : Peq.card = A.card := by
    have hbij : Peq = A.image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [Peq, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [hbij]
    exact Finset.card_image_of_injective A (fun x y h => (Prod.mk.inj h).1)
  have hunion : A ×ˢ A = Plt ∪ (Pgt ∪ Peq) := by
    ext ⟨a, b⟩
    simp only [Plt, Pgt, Peq, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · left; exact ⟨h, hlt⟩
      · right; right; exact ⟨h, heq⟩
      · right; left; exact ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Pgt Peq := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    linarith
  have hd2 : Disjoint Plt (Pgt ∪ Peq) := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hlt := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2' | h2'
    · linarith [(Finset.mem_filter.mp h2').2]
    · linarith [(Finset.mem_filter.mp h2').2]
  have htot : (A ×ˢ A).card = Plt.card + (Pgt.card + Peq.card) := by
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [Finset.card_product, hgt_eq, heq_card] at htot
  dsimp only [Plt] at htot
  cases hA : A.card with
  | zero => rw [hA] at htot; linarith
  | succ k =>
    rw [hA] at htot
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- **Peg Board #159 Theorem 1 — Elementary Sidon Difference Bound:**
every Sidon set `A ⊆ {1, ..., N}` satisfies `|A|(|A| - 1) ≤ 2(N - 1)`. -/
theorem sidon_elementary_bound {A : Finset ℕ} {N : ℕ}
    (hS : IsSidonSet A) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    A.card * (A.card - 1) ≤ 2 * (N - 1) := by
  let Plt := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have himg : Plt.image (fun p => p.2 - p.1) ⊆ Finset.Icc 1 (N - 1) := by
    intro d hd
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
    simp only [Plt, Finset.mem_filter, Finset.mem_product] at hab
    have ha := hA a hab.1.1
    have hb := hA b hab.1.2
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have := Nat.sub_add_cancel (le_of_lt hab.2); linarith
    · have h1 := Nat.sub_add_cancel (le_of_lt hab.2)
      have h2 := Nat.sub_add_cancel (show 1 ≤ N by linarith)
      linarith
  have hcard : Plt.card ≤ N - 1 := by
    calc Plt.card
        = (Plt.image (fun p => p.2 - p.1)).card := (Finset.card_image_of_injOn (sidon_diff_inj hS)).symm
      _ ≤ (Finset.Icc 1 (N - 1)).card := Finset.card_le_card himg
      _ = N - 1 := by simp [Nat.card_Icc]
  have h2 := two_mul_card_lt_pairs A
  dsimp only [Plt] at hcard
  linarith

/-- Pure-`ℕ` Cauchy–Schwarz on a finite set `I`: `(∑ x ∈ I, c x) ^ 2 ≤ I.card * ∑ x ∈ I, (c x) ^ 2`. -/
private lemma nat_cauchy_schwarz {α : Type*} (I : Finset α) (c : α → ℕ) :
    (∑ x ∈ I, c x) ^ 2 ≤ I.card * ∑ x ∈ I, (c x) ^ 2 := by
  suffices hZ : (∑ x ∈ I, (c x : ℤ)) ^ 2 ≤ (I.card : ℤ) * ∑ x ∈ I, (c x : ℤ) ^ 2 by
    exact_mod_cast hZ
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ I, ∑ y ∈ I, ((c x : ℤ) - (c y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ I, ∑ y ∈ I, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
      2 * (I.card : ℤ) * (∑ x ∈ I, (c x : ℤ) ^ 2) - 2 * (∑ x ∈ I, (c x : ℤ)) ^ 2 := by
    have hinner : ∀ x ∈ I, ∑ y ∈ I, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
        (I.card : ℤ) * (c x : ℤ) ^ 2 - 2 * (c x : ℤ) * (∑ y ∈ I, (c y : ℤ)) +
          ∑ y ∈ I, (c y : ℤ) ^ 2 := by
      intro x _
      have h1 : ∀ y ∈ I, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
          (c x : ℤ) ^ 2 + (-(2 * (c x : ℤ) * (c y : ℤ))) + (c y : ℤ) ^ 2 := fun y _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ I, 2 * (c x : ℤ) * (∑ y ∈ I, (c y : ℤ)) = 2 * (∑ x ∈ I, (c x : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

private lemma two_mul_sum_Icc_sub (M : ℕ) (hM : 1 ≤ M) :
    2 * ∑ d ∈ Finset.Icc 1 (M - 1), (M - d) = M * (M - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · left; rfl
        · right; exact ⟨h1, Nat.lt_succ_iff.mp hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by linarith, le_rfl⟩
        · exact ⟨h1, by linarith⟩
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hshift : ∑ d ∈ Finset.Icc 1 k, (k + 1 + 1 - d) =
        (∑ d ∈ Finset.Icc 1 k, (k + 1 - d)) + k := by
      have hterm : ∀ d ∈ Finset.Icc 1 k, k + 1 + 1 - d = (k + 1 - d) + 1 := by
        intro d hd
        have hdle := (Finset.mem_Icc.mp hd).2
        have h1 := Nat.sub_add_cancel (show d ≤ k + 1 by linarith)
        have h2 := Nat.sub_add_cancel (show d ≤ k + 1 + 1 by linarith)
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Nat.cast_id, Nat.card_Icc]
      simp
    rw [hshift]
    have hlast : k + 1 + 1 - (k + 1) = 1 := by simp
    rw [hlast]
    have ih' := ih (Nat.succ_pos k)
    nlinarith

/-- **Peg Board #159 Theorem 2 — Erdős–Turán (1941) / Lindström (1969) Master Inequality:**
for EVERY Sidon set `A ⊆ {1, ..., N}` and EVERY window width `M ≥ 1`:
  `M * |A| ^ 2 ≤ (N + M - 1) * (|A| + M - 1)`! -/
theorem sidon_erdos_turan_lindstrom_master {A : Finset ℕ} {N M : ℕ}
    (hS : IsSidonSet A) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hM : 1 ≤ M) :
    M * A.card ^ 2 ≤ (N + M - 1) * (A.card + M - 1) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hA_emp : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha; linarith [(hA a ha).1, (hA a ha).2]
    subst hA_emp; simp
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let I : Finset ℕ := Finset.Icc 1 (N + M - 1)
  have hI_card : I.card = N + M - 1 := by
    simp only [I, Nat.card_Icc]
    rw [Nat.sub_add_cancel (show 1 ≤ N + M by linarith)]
  let W : ℕ → Finset ℕ := fun x => A.filter (fun a => a ≤ x ∧ x < a + M)
  let c : ℕ → ℕ := fun x => (W x).card
  -- Identity 1: `∑ x ∈ I, c x = M * A.card`.
  have hsum_c : ∑ x ∈ I, c x = M * A.card := by
    have h1 : ∑ x ∈ I, c x = ∑ x ∈ I, ∑ a ∈ A, (if a ≤ x ∧ x < a + M then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [c, W]
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ a ∈ A, ∑ x ∈ I, (if a ≤ x ∧ x < a + M then 1 else 0) = M := by
      intro a ha
      rw [← Finset.card_filter]
      have hfilt : I.filter (fun x => a ≤ x ∧ x < a + M) = Finset.Ico a (a + M) := by
        ext x
        simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        have ha1 := (hA a ha).1
        have haN := (hA a ha).2
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨by linarith, ?_⟩, h1, h2⟩
          have := Nat.sub_add_cancel (show 1 ≤ N + M by linarith)
          linarith
      rw [hfilt, Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  -- Bound 2: `∑ x ∈ I, c x * (c x - 1) ≤ M * (M - 1)`.
  have hsum_pairs : ∑ x ∈ I, c x * (c x - 1) ≤ M * (M - 1) := by
    let Plt : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)
    have hterm : ∀ x ∈ I,
        c x * (c x - 1) = 2 * ∑ p ∈ Plt, (if p.1 ≤ x ∧ x < p.1 + M ∧ p.2 ≤ x ∧ x < p.2 + M then 1 else 0) := by
      intro x _
      rw [← two_mul_card_lt_pairs (W x)]
      congr 1
      rw [← Finset.card_filter]
      congr 1
      ext ⟨a, b⟩
      simp only [W, Plt, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hswap_inner : ∀ p ∈ Plt,
        ∑ x ∈ I, (if p.1 ≤ x ∧ x < p.1 + M ∧ p.2 ≤ x ∧ x < p.2 + M then 1 else 0) =
          if p.2 - p.1 < M then M - (p.2 - p.1) else 0 := by
      intro ⟨a, b⟩ hp
      simp only [Plt, Finset.mem_filter, Finset.mem_product] at hp
      rw [← Finset.card_filter]
      have ha1 := (hA a hp.1.1).1
      have haN := (hA a hp.1.1).2
      have hba : a < b := hp.2
      by_cases hd : b - a < M
      · simp only [hd, ↓reduceIte]
        have hfilt : I.filter (fun x => a ≤ x ∧ x < a + M ∧ b ≤ x ∧ x < b + M) =
            Finset.Ico b (a + M) := by
          ext x
          simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
          constructor
          · rintro ⟨_, _, h2, h3, _⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩
            have hsub := Nat.sub_add_cancel (show 1 ≤ N + M by linarith)
            exact ⟨⟨by linarith, by linarith⟩, by linarith, h2, h1, by linarith⟩
        rw [hfilt, Nat.card_Ico]
        have h1 := Nat.sub_add_cancel (le_of_lt hba)
        have h2 := Nat.sub_add_cancel (show b ≤ a + M by linarith)
        have h3 := Nat.sub_add_cancel (le_of_lt hd)
        linarith
      · simp only [hd, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_filter] at hx
        have h1 := Nat.sub_add_cancel (le_of_lt hba)
        linarith [hx.2.2.1, hx.2.2.2.1]
    rw [Finset.sum_congr rfl hswap_inner]
    let PltM := Plt.filter (fun p => p.2 - p.1 < M)
    have hfilt_sum : ∑ p ∈ Plt, (if p.2 - p.1 < M then M - (p.2 - p.1) else 0) =
        ∑ p ∈ PltM, (M - (p.2 - p.1)) := (Finset.sum_filter _ _).symm
    rw [hfilt_sum]
    have himg : PltM.image (fun p => p.2 - p.1) ⊆ Finset.Icc 1 (M - 1) := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      simp only [PltM, Plt, Finset.mem_filter, Finset.mem_product] at hp
      have h1 := Nat.sub_add_cancel (le_of_lt hp.1.2)
      have h2 := Nat.sub_add_cancel hM
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith [hp.2]⟩
    have hinjM : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (PltM : Set (ℕ × ℕ)) :=
      (sidon_diff_inj hS).mono (Finset.filter_subset _ Plt)
    have hsum_img : ∑ p ∈ PltM, (M - (p.2 - p.1)) =
        ∑ d ∈ PltM.image (fun p => p.2 - p.1), (M - d) := by
      symm
      exact Finset.sum_image (fun p₁ h₁ p₂ h₂ h => hinjM h₁ h₂ h)
    rw [hsum_img]
    have hsub_le : ∑ d ∈ PltM.image (fun p => p.2 - p.1), (M - d) ≤
        ∑ d ∈ Finset.Icc 1 (M - 1), (M - d) :=
      Finset.sum_le_sum_of_subset himg
    have htri := two_mul_sum_Icc_sub M hM
    linarith
  -- Combine `∑ c x ^ 2 = ∑ c x * (c x - 1) + ∑ c x` with Cauchy–Schwarz!
  have hsum_sq : ∑ x ∈ I, (c x) ^ 2 ≤ M * (A.card + M - 1) := by
    have hsq_eq : ∀ x ∈ I, (c x) ^ 2 = c x * (c x - 1) + c x := by
      intro x _
      cases hcx : c x with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_add_distrib, hsum_c]
    have hM1 := Nat.sub_add_cancel hM
    have hAM1 := Nat.sub_add_cancel (show 1 ≤ A.card + M by linarith)
    nlinarith
  have hcs := nat_cauchy_schwarz I c
  rw [hsum_c, hI_card] at hcs
  have hchain : M * (M * A.card ^ 2) ≤ M * ((N + M - 1) * (A.card + M - 1)) := by
    calc M * (M * A.card ^ 2)
        = (M * A.card) ^ 2 := by ring
      _ ≤ (N + M - 1) * ∑ x ∈ I, (c x) ^ 2 := hcs
      _ ≤ (N + M - 1) * (M * (A.card + M - 1)) := Nat.mul_le_mul_left _ hsum_sq
      _ = M * ((N + M - 1) * (A.card + M - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hchain (by linarith)

/-- **Peg Board #159 Theorem 3 — Explicit All-`N` Erdős–Turán / Lindström Bound:**
for EVERY `N : ℕ` and EVERY Sidon set `A ⊆ {1, ..., N}`:
  `|A| ≤ Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 2`! -/
theorem sidon_erdos_turan_explicit_bound {A : Finset ℕ} {N : ℕ}
    (hS : IsSidonSet A) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    A.card ≤ Nat.sqrt N + Nat.sqrt (Nat.sqrt N) + 2 := by
  by_contra hgt
  set s := Nat.sqrt N
  set q := Nat.sqrt s
  have hA_ge : s + q + 3 ≤ A.card := by linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA_ge
  let M : ℕ := (s + 1) * (q + 1)
  have hM_pos : 1 ≤ M := by
    dsimp only [M]
    have : 1 ≤ s + 1 := Nat.succ_pos s
    have : 1 ≤ q + 1 := Nat.succ_pos q
    nlinarith
  have hmaster := sidon_erdos_turan_lindstrom_master hS hA hM_pos
  have hN_le : N ≤ s ^ 2 + 2 * s := by
    have hlt := Nat.lt_succ_sqrt N
    nlinarith
  have hq_le_s : q ^ 2 ≤ s := Nat.sqrt_le' s
  have hs_lt_q : s < (q + 1) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt s
    nlinarith
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le hq_le_s
  have hr_le : r ≤ 2 * q := by nlinarith
  -- Cast `hmaster` to `ℤ` and apply the exact positive monomial identity in `(q, r, d)`!
  have hZ : (M : ℤ) * (A.card : ℤ) ^ 2 ≤ ((N : ℤ) + (M : ℤ) - 1) * ((A.card : ℤ) + (M : ℤ) - 1) := by
    have h1 : 1 ≤ N + M := by linarith
    have h2 : 1 ≤ A.card + M := by linarith
    have hcast : ((M * A.card ^ 2 : ℕ) : ℤ) ≤ (((N + M - 1) * (A.card + M - 1) : ℕ) : ℤ) := by
      exact_mod_cast hmaster
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcast
    exact hcast
  have hNZ : (N : ℤ) ≤ (s : ℤ) ^ 2 + 2 * (s : ℤ) := by exact_mod_cast hN_le
  have hAZ : (A.card : ℤ) = (s : ℤ) + (q : ℤ) + 3 + (d : ℤ) := by exact_mod_cast hd
  have hsZ : (s : ℤ) = (q : ℤ) ^ 2 + (r : ℤ) := by exact_mod_cast hr_eq
  have hrZ : (r : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hr_le
  have hMZ : (M : ℤ) = ((s : ℤ) + 1) * ((q : ℤ) + 1) := by simp [M]
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg _
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg _
  -- Step 1: monotonicity in `N` (replace `N` by `s^2 + 2s`) and in `d` (drop `d ≥ 0` terms)!
  have hstepN : (M : ℤ) * (A.card : ℤ) ^ 2 ≤
      ((s : ℤ) ^ 2 + 2 * (s : ℤ) + (M : ℤ) - 1) * ((A.card : ℤ) + (M : ℤ) - 1) := by
    have hM0 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
    have hA0 : (0 : ℤ) ≤ (A.card : ℤ) := Nat.cast_nonneg _
    have hpos_rhs : (0 : ℤ) ≤ (A.card : ℤ) + (M : ℤ) - 1 := by linarith only [hM0, hA0]
    have hmul : ((N : ℤ) + (M : ℤ) - 1) * ((A.card : ℤ) + (M : ℤ) - 1) ≤
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + (M : ℤ) - 1) * ((A.card : ℤ) + (M : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hNZ]) hpos_rhs
    exact le_trans hZ hmul
  -- Step 2: evaluate the exact difference at `A = s + q + 3 + d`:
  -- `M * A^2 - (s^2 + 2s + M - 1) * (A + M - 1)` splits into a `d = 0` core plus `d * (...) + M * d^2`!
  have hcore_pos :
      (0 : ℤ) < ((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3) ^ 2 -
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) *
        ((s : ℤ) + (q : ℤ) + 3 + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) := by
    rw [hsZ]
    have hid :
        ((q : ℤ) ^ 2 + (r : ℤ) + 1) * ((q : ℤ) + 1) * ((q : ℤ) ^ 2 + (r : ℤ) + (q : ℤ) + 3) ^ 2 -
        (((q : ℤ) ^ 2 + (r : ℤ)) ^ 2 + 2 * ((q : ℤ) ^ 2 + (r : ℤ)) +
          ((q : ℤ) ^ 2 + (r : ℤ) + 1) * ((q : ℤ) + 1) - 1) *
        ((q : ℤ) ^ 2 + (r : ℤ) + (q : ℤ) + 3 + ((q : ℤ) ^ 2 + (r : ℤ) + 1) * ((q : ℤ) + 1) - 1) =
        (q : ℤ) ^ 4 * (3 * (q : ℤ) - (r : ℤ)) +
        (r : ℤ) * (q : ℤ) ^ 2 * (5 * (q : ℤ) - 2 * (r : ℤ)) +
        (r : ℤ) ^ 2 * (2 * (q : ℤ) - (r : ℤ)) +
        2 * (r : ℤ) * (6 * (q : ℤ) - (r : ℤ)) +
        9 + 12 * (q : ℤ) + 11 * (q : ℤ) ^ 2 + 13 * (q : ℤ) ^ 3 + 4 * (q : ℤ) ^ 4 +
        6 * (r : ℤ) + 2 * (r : ℤ) * (q : ℤ) ^ 2 := by ring
    rw [hid]
    have t1 : (0 : ℤ) ≤ (q : ℤ) ^ 4 * (3 * (q : ℤ) - (r : ℤ)) :=
      mul_nonneg (pow_nonneg hq0 4) (by linarith only [hq0, hrZ])
    have t2 : (0 : ℤ) ≤ (r : ℤ) * (q : ℤ) ^ 2 * (5 * (q : ℤ) - 2 * (r : ℤ)) :=
      mul_nonneg (mul_nonneg hr0 (pow_nonneg hq0 2)) (by linarith only [hq0, hrZ])
    have t3 : (0 : ℤ) ≤ (r : ℤ) ^ 2 * (2 * (q : ℤ) - (r : ℤ)) :=
      mul_nonneg (pow_nonneg hr0 2) (by linarith only [hrZ])
    have t4 : (0 : ℤ) ≤ 2 * (r : ℤ) * (6 * (q : ℤ) - (r : ℤ)) :=
      mul_nonneg (by linarith only [hr0]) (by linarith only [hq0, hrZ])
    have t5 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq0 2
    have t6 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq0 3
    have t7 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq0 4
    have t8 : (0 : ℤ) ≤ (r : ℤ) * (q : ℤ) ^ 2 := mul_nonneg hr0 (pow_nonneg hq0 2)
    linarith only [t1, t2, t3, t4, t5, t6, t7, t8, hq0, hr0]
  have hd_lin :
      (0 : ℤ) ≤ 2 * ((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3) -
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) := by
    have h1 :
        2 * ((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3) -
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) =
        (s : ℤ) ^ 2 * (2 * (q : ℤ) + 1) +
        (s : ℤ) * (2 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 5) +
        (2 * (q : ℤ) ^ 2 + 7 * (q : ℤ) + 6) := by ring
    rw [h1]
    have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg _
    have p1 : (0 : ℤ) ≤ (s : ℤ) ^ 2 * (2 * (q : ℤ) + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hq0])
    have p2 : (0 : ℤ) ≤ (s : ℤ) * (2 * (q : ℤ) ^ 2 + 9 * (q : ℤ) + 5) :=
      mul_nonneg hs0 (by linarith only [hq0, hq2])
    linarith only [p1, p2, hq0, hq2]
  have hfull_pos :
      (0 : ℤ) < (M : ℤ) * (A.card : ℤ) ^ 2 -
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + (M : ℤ) - 1) * ((A.card : ℤ) + (M : ℤ) - 1) := by
    rw [hMZ, hAZ]
    have hsplit :
        ((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3 + (d : ℤ)) ^ 2 -
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) *
        ((s : ℤ) + (q : ℤ) + 3 + (d : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) =
        (((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3) ^ 2 -
          ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1) *
          ((s : ℤ) + (q : ℤ) + 3 + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1)) +
        (d : ℤ) * (2 * ((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3) -
          ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1)) +
        ((s : ℤ) + 1) * ((q : ℤ) + 1) * (d : ℤ) ^ 2 := by ring
    rw [hsplit]
    have hdt1 : (0 : ℤ) ≤ (d : ℤ) * (2 * ((s : ℤ) + 1) * ((q : ℤ) + 1) * ((s : ℤ) + (q : ℤ) + 3) -
        ((s : ℤ) ^ 2 + 2 * (s : ℤ) + ((s : ℤ) + 1) * ((q : ℤ) + 1) - 1)) :=
      mul_nonneg hd0 hd_lin
    have hdt2 : (0 : ℤ) ≤ ((s : ℤ) + 1) * ((q : ℤ) + 1) * (d : ℤ) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith only [hs0]) (by linarith only [hq0])) (sq_nonneg _)
    linarith only [hcore_pos, hdt1, hdt2]
  linarith only [hstepN, hfull_pos]

/-- **Peg Board #159 Theorem 4 — Explicit Sidon Witness (`{1, 2, 5, 10, 12} ⊆ {1, ..., 12}`):** -/
theorem sidon_witness_five_in_twelve :
    let A : Finset ℕ := {1, 2, 5, 10, 12}
    IsSidonSet A ∧ A.card = 5 ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ 12) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb c hc d hd hsum
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    first | (left; exact ⟨rfl, rfl⟩) | (right; exact ⟨rfl, rfl⟩) | (norm_num at hsum)
  · rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num

end ExactFlickerTheorem.Research.PegBoardSprint31
