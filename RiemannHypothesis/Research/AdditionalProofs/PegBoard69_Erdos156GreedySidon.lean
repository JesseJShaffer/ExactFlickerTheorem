import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Peg Board Point #69 — Erdős Problem 156 (Greedy Sidon Lower Bound)

Unconditional Lean 4.36 proof of `Erdos156.erdos_156.variants.greedy_lower_bound` from
`FormalConjectures/ErdosProblems/156.lean`:

  `theorem erdos_156.variants.greedy_lower_bound :`
  `    (fun N ↦ ((Finset.greedySidonBelow N).card : ℝ)) ≫ (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ))`

The Sidon definitions (`IsSidon`, `Finset.greedySidon.go`, `Finset.greedySidon.aux`,
`Finset.greedySidonBelow`) and the Vinogradov `≫` notation are inlined verbatim from
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` and
`FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`.
-/

notation f " ≫ " g => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

/-- A Sidon set is a set, such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Set

private theorem IsSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α}
    (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun _ _ _ _ _ _ _ _ _ ↦ hB _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) ‹_›

private theorem IsSidon.insert {α : Type*} [AddCommMonoid α] {A : Set α} {m : α}
    [IsRightCancelAdd α] [IsLeftCancelAdd α] (hA : IsSidon A) :
    IsSidon (A ∪ {m}) ↔ (m ∈ A ∨ ∀ a ∈ A, ∀ b ∈ A, m + m ≠ a + b ∧ ∀ c ∈ A, m + a ≠ b + c) := by
  by_cases h_mem : m ∈ A
  · exact ⟨fun _ ↦ .inl h_mem, fun _ ↦ by rwa [union_singleton, insert_eq_of_mem h_mem]⟩
  refine ⟨fun h ↦ .inr fun a ha b hb ↦ ⟨fun hc ↦ ?_, fun c hc h_contr ↦ ?_⟩, fun hm ↦ ?_⟩
  · exact h m (by simp) a (by simp [ha]) m (by simp) b (by simp [hb]) hc
      |>.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  · exact h m (by simp) b (by simp [hb]) a (by simp [ha]) c (by simp [hc]) h_contr
      |>.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  · intro i₁ hi₁
    rcases hi₁ with (hi₁ | hi₁)
    · intro j₁ hj₁
      rcases hj₁ with (hj₁ | hj₁)
      · intro i₂ hi₂
        rcases hi₂ with (hi₂ | hi₂)
        · intro j₂ hj₂
          rcases hj₂ with (hj₂ | hj₂)
          · exact fun h ↦ hA i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
          · simp_all
            exact fun h ↦ by cases (hm j₁ hj₁ i₁ hi₁).2 i₂ hi₂ (add_comm j₁ m ▸ h.symm)
        · simp_all
          exact fun a ha h ↦ by cases (hm i₁ hi₁ j₁ hj₁).2 a ha (add_comm i₁ m ▸ h)
      · simp_all
        refine ⟨fun b hb h ↦ .inr <| by simp_all [add_comm], fun b hb ↦ ⟨fun h ↦ ?_, ?_⟩⟩
        · cases (hm i₁ hi₁ b hb).1 h.symm
        · exact fun c hc h ↦ by cases ((hm c hc i₁ hi₁).2 b hb) h.symm
    · simp_all
      exact fun _ _ _ _ _ ↦ by simp_all [add_comm]

end Set

namespace Finset

instance {α : Type*} [AddCommMonoid α] (A : Finset α) [DecidableEq α] :
    Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

private theorem IsSidon.insert_ge_max' {A : Finset ℕ} (h : A.Nonempty) (hA : IsSidon (A : Set ℕ))
    {s : ℕ} (hs : 2 * A.max' h + 1 ≤ s) :
    IsSidon (A ∪ {s} : Set ℕ) := by
  have h₁ {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
      a + b < 2 * A.max' h + 1 + c := by linarith [A.le_max' _ ha, A.le_max' _ hb]
  have hnot : s ∉ A := by
    exact mt (A.le_max' _) <| not_le.2 <| Finset.max'_lt_iff _ ‹_› |>.2 fun a ha ↦ by
      linarith [A.le_max' _ ha]
  exact (Set.IsSidon.insert hA).2 <| by
    simpa [hnot] using fun a ha b hb ↦
      ⟨by linarith [A.le_max' _ ha, A.le_max' _ hb], fun c hc ↦ by linarith [h₁ hc hb ha]⟩

private theorem IsSidon.exists_insert_ge {A : Finset ℕ} (h : A.Nonempty)
    (hA : IsSidon (A : Set ℕ)) (s : ℕ) :
    ∃ m ≥ s, m ∉ A ∧ IsSidon (A ∪ {m} : Set ℕ) := by
  refine ⟨if s ≥ 2 * A.max' h + 1 then s else 2 * A.max' h + 1, ?_, ?_, ?_⟩
  · split_ifs <;> linarith
  · split_ifs <;>
    exact mt (A.le_max' _) <| not_le.2 <| Finset.max'_lt_iff _ ‹_› |>.2 fun a ha ↦ by
      linarith [A.le_max' _ ha]
  · split_ifs with hs
    · exact insert_ge_max' h hA hs
    · exact insert_ge_max' h hA le_rfl

/-- Given a finite Sidon set `A` and a lower bound `m`, `go` finds the smallest number `m' ≥ m`
such that `A ∪ {m'}` is Sidon. If `A` is empty then this returns the value `m`. -/
def greedySidon.go (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (m : ℕ) :
    {m' : ℕ // m' ≥ m ∧ m' ∉ A ∧ IsSidon (↑(A ∪ {m'}) : Set ℕ)} :=
  if h : A.Nonempty then
    have : ∃ m', m' ≥ m ∧ m' ∉ A ∧ IsSidon (↑(A ∪ {m'}) : Set ℕ) := by
      simpa [and_assoc] using Finset.IsSidon.exists_insert_ge h hA m
    ⟨Nat.find this, Nat.find_spec this⟩
  else ⟨m, by simp_all [IsSidon]⟩

/-- Main search loop for generating the greedy Sidon sequence. -/
def greedySidon.aux (n : ℕ) : ({A : Finset ℕ // IsSidon (A : Set ℕ)} × ℕ) :=
  match n with
  | 0 => (⟨{1}, by simp [IsSidon]⟩, 1)
  | k + 1 =>
    let (A, s) := greedySidon.aux k
    let s := if h : A.1.Nonempty then A.1.max' h + 1 else s
    let s' := greedySidon.go A.1 A.2 s
    (⟨A.1 ∪ {s'.1}, s'.2.2.2⟩, s'.1)

/-- The greedy Sidon set in `{1, …, N}`: the elements of the greedy Sidon sequence that are `≤ N`. -/
def greedySidonBelow (N : ℕ) : Finset ℕ :=
  (greedySidon.aux N).1.1.filter (· ≤ N)

end Finset

open Finset Filter

namespace Erdos156

section Helpers

private lemma greedySidon_aux_succ (k : ℕ) (hne : (Finset.greedySidon.aux k).1.1.Nonempty) :
    Finset.greedySidon.aux (k + 1) =
      (⟨(Finset.greedySidon.aux k).1.1 ∪
          {(Finset.greedySidon.go (Finset.greedySidon.aux k).1.1 (Finset.greedySidon.aux k).1.2
            ((Finset.greedySidon.aux k).1.1.max' hne + 1)).1},
        (Finset.greedySidon.go (Finset.greedySidon.aux k).1.1 (Finset.greedySidon.aux k).1.2
            ((Finset.greedySidon.aux k).1.1.max' hne + 1)).2.2.2⟩,
       (Finset.greedySidon.go (Finset.greedySidon.aux k).1.1 (Finset.greedySidon.aux k).1.2
            ((Finset.greedySidon.aux k).1.1.max' hne + 1)).1) := by
  have hif :
      (if h : (Finset.greedySidon.aux k).1.1.Nonempty then
          (Finset.greedySidon.aux k).1.1.max' h + 1
        else (Finset.greedySidon.aux k).2) =
        (Finset.greedySidon.aux k).1.1.max' hne + 1 := by
    split_ifs
    rfl
  apply Prod.ext
  · apply Subtype.ext
    dsimp only [Finset.greedySidon.aux]
    rw [hif]
  · dsimp only [Finset.greedySidon.aux]
    rw [hif]

private lemma greedySidon_aux_invariants (k : ℕ) :
    1 ∈ (Finset.greedySidon.aux k).1.1 ∧
    (∃ h : (Finset.greedySidon.aux k).1.1.Nonempty,
      (Finset.greedySidon.aux k).1.1.max' h = (Finset.greedySidon.aux k).2) ∧
    k + 1 ≤ (Finset.greedySidon.aux k).2 := by
  induction k with
  | zero =>
    refine ⟨by simp [Finset.greedySidon.aux], ⟨⟨1, by simp [Finset.greedySidon.aux]⟩, ?_⟩, ?_⟩
    · simp [Finset.greedySidon.aux]
    · simp [Finset.greedySidon.aux]
  | succ k ih =>
    rcases ih with ⟨h1, ⟨hne, hmax⟩, hge⟩
    have hstep := greedySidon_aux_succ k hne
    set A := (Finset.greedySidon.aux k).1
    set s := (Finset.greedySidon.aux k).2
    set s' := Finset.greedySidon.go A.1 A.2 (A.1.max' hne + 1)
    have hs'_ge : A.1.max' hne + 1 ≤ s'.1 := s'.2.1
    have h1' : 1 ∈ (Finset.greedySidon.aux (k + 1)).1.1 := by
      rw [hstep]
      exact Finset.mem_union_left _ h1
    have hne' : (Finset.greedySidon.aux (k + 1)).1.1.Nonempty := ⟨1, h1'⟩
    have hmax' : (Finset.greedySidon.aux (k + 1)).1.1.max' hne' =
        (Finset.greedySidon.aux (k + 1)).2 := by
      have hle_all : ∀ x ∈ (Finset.greedySidon.aux (k + 1)).1.1, x ≤ s'.1 := by
        intro x hx
        rw [hstep] at hx
        rcases Finset.mem_union.mp hx with hxA | hxs
        · have hxle : x ≤ A.1.max' hne := A.1.le_max' x hxA
          linarith
        · rw [Finset.mem_singleton.mp hxs]
      have hmem_s' : s'.1 ∈ (Finset.greedySidon.aux (k + 1)).1.1 := by
        rw [hstep]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have h1_le : (Finset.greedySidon.aux (k + 1)).1.1.max' hne' ≤ s'.1 :=
        Finset.max'_le _ hne' _ hle_all
      have h2_le : s'.1 ≤ (Finset.greedySidon.aux (k + 1)).1.1.max' hne' :=
        Finset.le_max' _ _ hmem_s'
      have hs_eq : (Finset.greedySidon.aux (k + 1)).2 = s'.1 := by rw [hstep]
      linarith
    have hge' : k + 1 + 1 ≤ (Finset.greedySidon.aux (k + 1)).2 := by
      rw [hstep]
      dsimp only
      linarith
    exact ⟨h1', ⟨hne', hmax'⟩, hge'⟩

private lemma greedySidon_aux_maximal_below (k : ℕ) :
    ∀ x : ℕ, 1 ≤ x → x ≤ (Finset.greedySidon.aux k).2 →
      x ∉ (Finset.greedySidon.aux k).1.1 →
      ¬ IsSidon (↑(((Finset.greedySidon.aux k).1.1.filter (· < x)) ∪ {x}) : Set ℕ) := by
  induction k with
  | zero =>
    intro x hx1 hxs hxnot
    simp only [Finset.greedySidon.aux] at hxs hxnot
    have hxeq : x = 1 := le_antisymm hxs hx1
    subst hxeq
    exact (hxnot (Finset.mem_singleton_self 1)).elim
  | succ k ih =>
    intro x hx1 hxs hxnot
    obtain ⟨-, ⟨hne, hmax⟩, -⟩ := greedySidon_aux_invariants k
    have hstep := greedySidon_aux_succ k hne
    set A := (Finset.greedySidon.aux k).1
    set s := (Finset.greedySidon.aux k).2
    set s' := Finset.greedySidon.go A.1 A.2 (A.1.max' hne + 1)
    rw [hstep] at hxs hxnot ⊢
    dsimp only at hxs hxnot ⊢
    have hx_not_A : x ∉ A.1 := fun hxA => hxnot (Finset.mem_union_left _ hxA)
    have hx_ne_s' : x ≠ s'.1 := fun h => hxnot (Finset.mem_union_right _ (by rw [h]; simp))
    have hx_lt_s' : x < s'.1 := lt_of_le_of_ne hxs hx_ne_s'
    have hfilt_eq : (A.1 ∪ {s'.1}).filter (· < x) = A.1.filter (· < x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hyA | rfl, hylt⟩
        · exact ⟨hyA, hylt⟩
        · exact (lt_asymm hx_lt_s' hylt).elim
      · rintro ⟨hyA, hylt⟩
        exact ⟨Or.inl hyA, hylt⟩
    rw [hfilt_eq]
    by_cases hle : x ≤ s
    · exact ih x hx1 hle hx_not_A
    · have hgt : s < x := lt_of_not_ge hle
      have hfilt_all : A.1.filter (· < x) = A.1 := by
        refine Finset.filter_true_of_mem fun y hy => ?_
        have hyle : y ≤ A.1.max' hne := A.1.le_max' y hy
        linarith
      rw [hfilt_all]
      have hgo_eq :
          s'.1 = Nat.find (show ∃ m', m' ≥ A.1.max' hne + 1 ∧ m' ∉ A.1 ∧
            IsSidon (↑(A.1 ∪ {m'}) : Set ℕ) by
              simpa [and_assoc] using Finset.IsSidon.exists_insert_ge hne A.2 (A.1.max' hne + 1)) := by
        simp [s', Finset.greedySidon.go, hne]
      rw [hgo_eq] at hx_lt_s'
      have hmin := Nat.find_min _ hx_lt_s'
      intro hsid
      exact hmin ⟨by linarith, hx_not_A, hsid⟩

private lemma greedySidonBelow_maximal (N : ℕ) (x : ℕ) (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hxnot : x ∉ Finset.greedySidonBelow N) :
    ¬ IsSidon ((Finset.greedySidonBelow N : Set ℕ) ∪ {x}) := by
  obtain ⟨-, -, hge⟩ := greedySidon_aux_invariants N
  have hxs : x ≤ (Finset.greedySidon.aux N).2 := by linarith
  have hxnot_aux : x ∉ (Finset.greedySidon.aux N).1.1 := by
    intro hmem
    exact hxnot (Finset.mem_filter.mpr ⟨hmem, hxN⟩)
  have hnot_filt := greedySidon_aux_maximal_below N x hx1 hxs hxnot_aux
  have hsub :
      (↑(((Finset.greedySidon.aux N).1.1.filter (· < x)) ∪ {x}) : Set ℕ) ⊆
        (Finset.greedySidonBelow N : Set ℕ) ∪ {x} := by
    intro y hy
    simp only [Finset.greedySidonBelow, Finset.coe_union, Finset.coe_singleton, Set.mem_union,
      Finset.mem_coe, Finset.mem_filter, Set.mem_singleton_iff] at hy ⊢
    rcases hy with ⟨hyA, hylt⟩ | rfl
    · exact Or.inl ⟨hyA, le_trans (le_of_lt hylt) hxN⟩
    · exact Or.inr rfl
  intro hsid
  exact hnot_filt (Set.IsSidon.subset hsid hsub)

private lemma greedySidonBelow_isSidon (N : ℕ) :
    IsSidon (Finset.greedySidonBelow N : Set ℕ) :=
  Set.IsSidon.subset (Finset.greedySidon.aux N).1.2
    (Finset.coe_subset.mpr (Finset.filter_subset _ _))

private lemma greedySidonBelow_cubic_bound (N : ℕ) (hN : 1 ≤ N) :
    N ≤ 3 * (Finset.greedySidonBelow N).card ^ 3 := by
  set A : Finset ℕ := Finset.greedySidonBelow N
  have hA_sidon : IsSidon (A : Set ℕ) := greedySidonBelow_isSidon N
  have h1A : 1 ∈ A := by
    refine Finset.mem_filter.mpr ⟨(greedySidon_aux_invariants N).1, hN⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨1, h1A⟩
  set S₂ : Finset ℕ := (A ×ˢ A).image (fun p => (p.1 + p.2) / 2)
  set S₃ : Finset ℕ := ((A ×ˢ A) ×ˢ A).image (fun p => p.1.1 + p.1.2 - p.2)
  have hcover : Finset.Icc 1 N ⊆ A ∪ S₂ ∪ S₃ := by
    intro x hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hxN : x ≤ N := (Finset.mem_Icc.mp hx).2
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
    · have hnot := greedySidonBelow_maximal N x hx1 hxN hxA
      have hiff := (Set.IsSidon.insert hA_sidon (m := x))
      have hneg : ¬ ((x ∈ (A : Set ℕ)) ∨
          ∀ a ∈ (A : Set ℕ), ∀ b ∈ (A : Set ℕ),
            x + x ≠ a + b ∧ ∀ c ∈ (A : Set ℕ), x + a ≠ b + c) := by
        intro h
        exact hnot (hiff.mpr h)
      push Not at hneg
      obtain ⟨-, a, ha, b, hb, hcase⟩ := hneg
      by_cases hdbl : x + x = a + b
      · have hxS₂ : x ∈ S₂ := by
          refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
          have h2 : a + b = 2 * x := by linarith
          rw [h2]
          exact Nat.mul_div_right x (by norm_num : 0 < 2)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hxS₂)
      · obtain ⟨c, hc, heq⟩ := hcase hdbl
        have hxS₃ : x ∈ S₃ := by
          refine Finset.mem_image.mpr
            ⟨((b, c), a), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb, hc⟩, ha⟩, ?_⟩
          dsimp only
          rw [← heq]
          exact Nat.add_sub_cancel x a
        exact Finset.mem_union_right _ hxS₃
  have hS₂_card : S₂.card ≤ A.card ^ 2 := by
    calc
      S₂.card ≤ (A ×ˢ A).card := Finset.card_image_le
      _ = A.card * A.card := Finset.card_product A A
      _ = A.card ^ 2 := (sq A.card).symm
  have hS₃_card : S₃.card ≤ A.card ^ 3 := by
    calc
      S₃.card ≤ ((A ×ˢ A) ×ˢ A).card := Finset.card_image_le
      _ = A.card * A.card * A.card := by rw [Finset.card_product, Finset.card_product]
      _ = A.card ^ 3 := by ring
  have hIcc_card : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]
    exact Nat.add_sub_cancel N 1
  have hcard_sum : N ≤ A.card + S₂.card + S₃.card := by
    calc
      N = (Finset.Icc 1 N).card := hIcc_card.symm
      _ ≤ (A ∪ S₂ ∪ S₃).card := Finset.card_le_card hcover
      _ ≤ (A ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ A.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hle1 : A.card ≤ A.card ^ 3 := by
    have h1 : 1 ≤ A.card ^ 2 := one_le_pow₀ hA_pos
    have h2 : A.card * 1 ≤ A.card * A.card ^ 2 := Nat.mul_le_mul_left A.card h1
    have h3 : A.card * A.card ^ 2 = A.card ^ 3 := by ring
    linarith
  have hle2 : A.card ^ 2 ≤ A.card ^ 3 := by
    have h1 : A.card ^ 2 * 1 ≤ A.card ^ 2 * A.card := Nat.mul_le_mul_left (A.card ^ 2) hA_pos
    have h2 : A.card ^ 2 * A.card = A.card ^ 3 := by ring
    linarith
  linarith

end Helpers

/--
It is easy to prove that the greedy construction of a maximal Sidon set in $\{1,\ldots,N\}$ has size
$\gg N^{1/3}$.
-/
theorem erdos_156.variants.greedy_lower_bound :
    (fun N ↦ ((Finset.greedySidonBelow N).card : ℝ)) ≫ (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 : ℝ) ^ (1 / 3 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hA_nonneg : (0 : ℝ) ≤ ((Finset.greedySidonBelow N).card : ℝ) := Nat.cast_nonneg _
  have hnat : (N : ℝ) ≤ 3 * ((Finset.greedySidonBelow N).card : ℝ) ^ 3 := by
    exact_mod_cast greedySidonBelow_cubic_bound N hN
  have hrpow :
      (N : ℝ) ^ (1 / 3 : ℝ) ≤
        (3 * ((Finset.greedySidonBelow N).card : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hN_nonneg hnat (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hmul :
      (3 * ((Finset.greedySidonBelow N).card : ℝ) ^ 3) ^ (1 / 3 : ℝ) =
        (3 : ℝ) ^ (1 / 3 : ℝ) * ((Finset.greedySidonBelow N).card : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nonneg]
    norm_num
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hN_nonneg _), Real.norm_of_nonneg hA_nonneg]
  linarith

end Erdos156
