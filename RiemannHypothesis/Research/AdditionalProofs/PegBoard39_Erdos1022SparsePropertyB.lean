import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Peg Board Point #39 — Erdős Problem 1022 (`SparseImpliesPropertyB t c → c < 2`)

Unconditional Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/SetFamily/PropertyB.lean :: Finset.HasPropertyB`
- `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean :: Finset.hypergraphInduce`
- `FormalConjectures/ErdosProblems/1022.lean`
  - `Erdos1022.SparseImpliesPropertyB`
  - `Erdos1022.erdos_1022.variants.lt_two`

Note on imports: `Mathlib.Basic.Real.Basic` is imported solely to match the verbatim upstream
signature `SparseImpliesPropertyB (t : ℕ) (c : ℝ)`. The counterexample is a 2-layer `t`-uniform
`2`-degenerate hypergraph (Wood / KoishiChan):
- `t = 0`: `F = {∅}`, `t = 1`: `F = {{0}}`.
- `t ≥ 2`: layer 0 on `V₀ = range (2t - 1)`, layer 1 adds a fresh top vertex `w A` to every
  `(t - 1)`-subset `A ⊆ V₀` (`F₁`), and layer 2 adds a fresh top vertex `v (A, B)` to every pair
  `(A, B)` of `(t - 1)`-subsets of `V₁ = range (2t - 1 + |S₀|)` (`F₂`).
- Every edge in `F = F₁ ∪ F₂` has card `t`, and the fiber of `e ↦ e.sup id` over any vertex `m`
  has size at most `2` (at most `1` on `F₁`, at most `2` on `F₂`, disjoint ranges), while no edge
  in `F.hypergraphInduce X` can attain `X.min' hX` as its maximum; thus
  `(F.hypergraphInduce X).card ≤ 2 * (X.card - 1) < 2 * X.card ≤ c * X.card`.
- Any 2-coloring of `ℕ` creates a monochromatic `t`-set `T ⊆ V₀` (color `b`), forcing `t` fresh
  layer-1 vertices of opposite color `b'`, and then a layer-2 pair `(A', B')` forces a
  monochromatic edge in `F₂`.
-/

namespace Finset

/-- A family `F` of finite sets has **property B** (equivalently, chromatic number `2`) if there
is a `2`-colouring of the ground set under which no member of `F` is monochromatic. -/
def HasPropertyB {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∃ f : α → Fin 2, ∀ A ∈ F, ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y

/-- The edges induced on a vertex set. -/
def hypergraphInduce {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (S : Finset V) :
    Finset (Finset V) :=
  H.filter (· ⊆ S)

end Finset

namespace Erdos1022

/-- `SparseImpliesPropertyB t c` asserts that every finite family `F` of finite sets, all of
size at least `t`, such that for every nonempty finite set `X` there are `< c * |X|` many
`A ∈ F` with `A ⊆ X`, has property B. -/
def SparseImpliesPropertyB (t : ℕ) (c : ℝ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, t ≤ A.card) →
    (∀ X : Finset ℕ, X.Nonempty → ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ)) →
    F.HasPropertyB

private lemma fin2_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 := by
  rcases t with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | v + 2 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 2 v))

private lemma sup_id_insert_of_gt {m : ℕ} {A : Finset ℕ} (h : ∀ x ∈ A, x < m) :
    (insert m A).sup id = m := by
  apply Nat.le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxA
    · exact le_rfl
    · exact Nat.le_of_lt (h x hxA)
  · exact Finset.le_sup (f := id) (Finset.mem_insert_self m A)

private lemma lt_two_of_ge_two {t : ℕ} {c : ℝ} (ht : 2 ≤ t) (hc : 2 ≤ c)
    (hS : SparseImpliesPropertyB t c) : False := by
  have ht1 : 1 ≤ t := Nat.le_trans (Nat.le_succ 1) ht
  let B₀ : ℕ := 2 * t - 1
  let V₀ : Finset ℕ := Finset.range B₀
  let S₀ : Finset (Finset ℕ) := V₀.powersetCard (t - 1)
  let e₀ : {A // A ∈ S₀} ≃ Fin S₀.card := Finset.equivFin S₀
  let w : {A // A ∈ S₀} → ℕ := fun A => B₀ + (e₀ A).val
  have hw_inj : Function.Injective w := by
    intro A₁ A₂ hEq
    have hval : (e₀ A₁).val = (e₀ A₂).val := Nat.add_left_cancel hEq
    exact e₀.injective (Fin.ext hval)
  let B₁ : ℕ := B₀ + S₀.card
  have hw_ge : ∀ A : {A // A ∈ S₀}, B₀ ≤ w A := fun A => Nat.le_add_right B₀ (e₀ A).val
  have hw_lt : ∀ A : {A // A ∈ S₀}, w A < B₁ := fun A => Nat.add_lt_add_left (e₀ A).isLt B₀
  have hw_gt_mem : ∀ (A : {A // A ∈ S₀}), ∀ x ∈ A.1, x < w A := by
    intro A x hx
    have hxV0 : x ∈ V₀ := (Finset.mem_powersetCard.mp A.2).1 hx
    exact Nat.lt_of_lt_of_le (Finset.mem_range.mp hxV0) (hw_ge A)
  let F₁ : Finset (Finset ℕ) := Finset.univ.image (fun A : {A // A ∈ S₀} => insert (w A) A.1)
  let V₁ : Finset ℕ := Finset.range B₁
  let S₁ : Finset (Finset ℕ) := V₁.powersetCard (t - 1)
  let P₁ : Finset (Finset ℕ × Finset ℕ) := S₁ ×ˢ S₁
  let e₁ : {p // p ∈ P₁} ≃ Fin P₁.card := Finset.equivFin P₁
  let v : {p // p ∈ P₁} → ℕ := fun p => B₁ + (e₁ p).val
  have hv_inj : Function.Injective v := by
    intro p₁ p₂ hEq
    have hval : (e₁ p₁).val = (e₁ p₂).val := Nat.add_left_cancel hEq
    exact e₁.injective (Fin.ext hval)
  have hv_ge : ∀ p : {p // p ∈ P₁}, B₁ ≤ v p := fun p => Nat.le_add_right B₁ (e₁ p).val
  have hv_gt_left : ∀ (p : {p // p ∈ P₁}), ∀ x ∈ p.1.1, x < v p := by
    intro p x hx
    have h1 : p.1.1 ∈ S₁ := (Finset.mem_product.mp p.2).1
    have hxV1 : x ∈ V₁ := (Finset.mem_powersetCard.mp h1).1 hx
    exact Nat.lt_of_lt_of_le (Finset.mem_range.mp hxV1) (hv_ge p)
  have hv_gt_right : ∀ (p : {p // p ∈ P₁}), ∀ x ∈ p.1.2, x < v p := by
    intro p x hx
    have h2 : p.1.2 ∈ S₁ := (Finset.mem_product.mp p.2).2
    have hxV1 : x ∈ V₁ := (Finset.mem_powersetCard.mp h2).1 hx
    exact Nat.lt_of_lt_of_le (Finset.mem_range.mp hxV1) (hv_ge p)
  let F₂ : Finset (Finset ℕ) :=
    Finset.univ.biUnion (fun p : {p // p ∈ P₁} => {insert (v p) p.1.1, insert (v p) p.1.2})
  let F : Finset (Finset ℕ) := F₁ ∪ F₂
  have hF_card : ∀ e ∈ F, e.card = t := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨A, -, rfl⟩
      have hnot : w A ∉ A.1 := fun hmem => Nat.lt_irrefl (w A) (hw_gt_mem A (w A) hmem)
      rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp A.2).2,
        Nat.sub_add_cancel ht1]
    · rcases Finset.mem_biUnion.mp he2 with ⟨p, -, hp⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · have hnot : v p ∉ p.1.1 := fun hmem => Nat.lt_irrefl (v p) (hv_gt_left p (v p) hmem)
        have hcard1 : p.1.1.card = t - 1 :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.2).1).2
        rw [Finset.card_insert_of_notMem hnot, hcard1, Nat.sub_add_cancel ht1]
      · have hnot : v p ∉ p.1.2 := fun hmem => Nat.lt_irrefl (v p) (hv_gt_right p (v p) hmem)
        have hcard2 : p.1.2.card = t - 1 :=
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.2).2).2
        rw [Finset.card_insert_of_notMem hnot, hcard2, Nat.sub_add_cancel ht1]
  have hF_sup_mem : ∀ e ∈ F, e.sup id ∈ e := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he1 | he2
    · rcases Finset.mem_image.mp he1 with ⟨A, -, rfl⟩
      rw [sup_id_insert_of_gt (hw_gt_mem A)]
      exact Finset.mem_insert_self (w A) A.1
    · rcases Finset.mem_biUnion.mp he2 with ⟨p, -, hp⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [sup_id_insert_of_gt (hv_gt_left p)]
        exact Finset.mem_insert_self (v p) p.1.1
      · rw [sup_id_insert_of_gt (hv_gt_right p)]
        exact Finset.mem_insert_self (v p) p.1.2
  have hfiber_le : ∀ m : ℕ, (F.filter (fun e => e.sup id = m)).card ≤ 2 := by
    intro m
    by_cases hm : m < B₁
    · refine Nat.le_trans ?_ (Nat.le_succ 1)
      refine Finset.card_le_one.mpr ?_
      intro e₁ he₁ e₂ he₂
      rw [Finset.mem_filter] at he₁ he₂
      have he1_in1 : e₁ ∈ F₁ := by
        rcases Finset.mem_union.mp he₁.1 with h1 | h2
        · exact h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨p, -, hp⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · have hsup := sup_id_insert_of_gt (hv_gt_left p)
            rw [hsup] at he₁
            exact absurd (he₁.2 ▸ hv_ge p) (Nat.not_le.mpr hm)
          · have hsup := sup_id_insert_of_gt (hv_gt_right p)
            rw [hsup] at he₁
            exact absurd (he₁.2 ▸ hv_ge p) (Nat.not_le.mpr hm)
      have he2_in1 : e₂ ∈ F₁ := by
        rcases Finset.mem_union.mp he₂.1 with h1 | h2
        · exact h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨p, -, hp⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · have hsup := sup_id_insert_of_gt (hv_gt_left p)
            rw [hsup] at he₂
            exact absurd (he₂.2 ▸ hv_ge p) (Nat.not_le.mpr hm)
          · have hsup := sup_id_insert_of_gt (hv_gt_right p)
            rw [hsup] at he₂
            exact absurd (he₂.2 ▸ hv_ge p) (Nat.not_le.mpr hm)
      rcases Finset.mem_image.mp he1_in1 with ⟨A₁, -, rfl⟩
      rcases Finset.mem_image.mp he2_in1 with ⟨A₂, -, rfl⟩
      have h1m : w A₁ = m := (sup_id_insert_of_gt (hw_gt_mem A₁)).symm.trans he₁.2
      have h2m : w A₂ = m := (sup_id_insert_of_gt (hw_gt_mem A₂)).symm.trans he₂.2
      have hAeq : A₁ = A₂ := hw_inj (h1m.trans h2m.symm)
      rw [hAeq]
    · have hB1m : B₁ ≤ m := Nat.not_lt.mp hm
      by_cases hex : ∃ p : {p // p ∈ P₁}, v p = m
      · rcases hex with ⟨p₀, hp₀⟩
        have hsub : F.filter (fun e => e.sup id = m) ⊆
            {insert (v p₀) p₀.1.1, insert (v p₀) p₀.1.2} := by
          intro e he
          rw [Finset.mem_filter] at he
          rcases Finset.mem_union.mp he.1 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨A, -, rfl⟩
            have hsup := sup_id_insert_of_gt (hw_gt_mem A)
            rw [hsup] at he
            exact absurd (he.2 ▸ hw_lt A) (Nat.not_lt.mpr hB1m)
          · rcases Finset.mem_biUnion.mp h2 with ⟨p, -, hp⟩
            rw [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · have hpm : v p = m := (sup_id_insert_of_gt (hv_gt_left p)).symm.trans he.2
              have hpeq : p = p₀ := hv_inj (hpm.trans hp₀.symm)
              rw [hpeq]
              exact Finset.mem_insert_self _ _
            · have hpm : v p = m := (sup_id_insert_of_gt (hv_gt_right p)).symm.trans he.2
              have hpeq : p = p₀ := hv_inj (hpm.trans hp₀.symm)
              rw [hpeq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · have hempty : F.filter (fun e => e.sup id = m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_filter] at he
          rcases Finset.mem_union.mp he.1 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨A, -, rfl⟩
            have hsup := sup_id_insert_of_gt (hw_gt_mem A)
            rw [hsup] at he
            exact absurd (he.2 ▸ hw_lt A) (Nat.not_lt.mpr hB1m)
          · rcases Finset.mem_biUnion.mp h2 with ⟨p, -, hp⟩
            rw [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact hex ⟨p, (sup_id_insert_of_gt (hv_gt_left p)).symm.trans he.2⟩
            · exact hex ⟨p, (sup_id_insert_of_gt (hv_gt_right p)).symm.trans he.2⟩
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le 2
  have hsparse : ∀ X : Finset ℕ, X.Nonempty →
      ((F.hypergraphInduce X).card : ℝ) < c * (X.card : ℝ) := by
    intro X hX
    let m₀ : ℕ := X.min' hX
    let Y : Finset ℕ := X.erase m₀
    have hmaps : ∀ e ∈ F.hypergraphInduce X, e.sup id ∈ Y := by
      intro e he
      rw [Finset.hypergraphInduce, Finset.mem_filter] at he
      have hsup_in_e : e.sup id ∈ e := hF_sup_mem e he.1
      have hsup_in_X : e.sup id ∈ X := he.2 hsup_in_e
      have hecard : e.card = t := hF_card e he.1
      have her_pos : 0 < (e.erase (e.sup id)).card := by
        rw [Finset.card_erase_of_mem hsup_in_e, hecard]
        exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) ht)
      rcases Finset.card_pos.mp her_pos with ⟨y, hy⟩
      have hy_ne : y ≠ e.sup id := (Finset.mem_erase.mp hy).1
      have hy_in_e : y ∈ e := (Finset.mem_erase.mp hy).2
      have hy_le : y ≤ e.sup id := Finset.le_sup (f := id) hy_in_e
      have hy_lt : y < e.sup id := Nat.lt_of_le_of_ne hy_le hy_ne
      have hm₀_le : m₀ ≤ y := Finset.min'_le X y (he.2 hy_in_e)
      have hsup_ne : e.sup id ≠ m₀ := Nat.ne_of_gt (Nat.lt_of_le_of_lt hm₀_le hy_lt)
      exact Finset.mem_erase.mpr ⟨hsup_ne, hsup_in_X⟩
    have hnat_lt : (F.hypergraphInduce X).card < 2 * X.card := by
      have hX_pos : 1 ≤ X.card := Finset.card_pos.mpr hX
      have hY_card : Y.card = X.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem X hX)
      have hle_sum : (F.hypergraphInduce X).card ≤ 2 * (X.card - 1) := by
        calc
          (F.hypergraphInduce X).card
              = ∑ m ∈ Y, ((F.hypergraphInduce X).filter (fun e => e.sup id = m)).card :=
                Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ m ∈ Y, (F.filter (fun e => e.sup id = m)).card := by
                refine Finset.sum_le_sum fun m _ => Finset.card_le_card ?_
                intro e he
                rw [Finset.mem_filter] at he ⊢
                exact ⟨(Finset.mem_filter.mp he.1).1, he.2⟩
          _ ≤ ∑ _m ∈ Y, 2 := Finset.sum_le_sum fun m _ => hfiber_le m
          _ = Y.card * 2 := by simp
          _ = 2 * (X.card - 1) := by rw [hY_card, Nat.mul_comm]
      have h2lt : 2 * (X.card - 1) < 2 * X.card :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hX_pos (Nat.zero_lt_succ 0)) (Nat.zero_lt_succ 1)
      exact Nat.lt_of_le_of_lt hle_sum h2lt
    have hr_lt : ((F.hypergraphInduce X).card : ℝ) < 2 * (X.card : ℝ) := by
      exact_mod_cast hnat_lt
    have hr_le : 2 * (X.card : ℝ) ≤ c * (X.card : ℝ) :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X.card)
    linarith
  have hpropB : F.HasPropertyB :=
    hS F (fun e he => (hF_card e he).ge) hsparse
  rcases hpropB with ⟨f, hf⟩
  let C₀ : Finset ℕ := V₀.filter (fun x => f x = 0)
  let C₁ : Finset ℕ := V₀.filter (fun x => f x = 1)
  have hC_disj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [Finset.mem_filter] at hx0 hx1
    cases congrArg Fin.val (hx0.2.symm.trans hx1.2)
  have hC_union : C₀ ∪ C₁ = V₀ := by
    ext x
    simp only [C₀, C₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases fin2_eq_zero_or_one (f x) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hC_sum : C₀.card + C₁.card = 2 * t - 1 := by
    rw [← Finset.card_union_of_disjoint hC_disj, hC_union, Finset.card_range]
  have hbig : ∃ b : Fin 2, t ≤ (V₀.filter (fun x => f x = b)).card := by
    by_cases h0 : t ≤ C₀.card
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      by_contra h1
      have h0le : C₀.card ≤ t - 1 := Nat.le_sub_one_of_lt (Nat.not_le.mp h0)
      have h1le : C₁.card ≤ t - 1 := Nat.le_sub_one_of_lt (Nat.not_le.mp h1)
      have hsum_le : 2 * t - 1 ≤ (t - 1) + (t - 1) := by
        rw [← hC_sum]
        exact Nat.add_le_add h0le h1le
      have ht_eq : (t - 1) + 1 = t := Nat.sub_add_cancel ht1
      have h2t : 2 * t - 1 = (t - 1) + (t - 1) + 1 := by
        have h1' : 2 * t = ((t - 1) + (t - 1) + 1) + 1 := by
          calc
            2 * t = t + t := Nat.two_mul t
            _ = ((t - 1) + 1) + ((t - 1) + 1) := by rw [ht_eq]
            _ = ((t - 1) + (t - 1) + 1) + 1 := by
                  rw [Nat.add_assoc, Nat.add_comm 1 ((t - 1) + 1), ← Nat.add_assoc, ← Nat.add_assoc]
        rw [h1', Nat.add_sub_cancel]
      rw [h2t] at hsum_le
      exact Nat.not_succ_le_self ((t - 1) + (t - 1)) hsum_le
  rcases hbig with ⟨b, hb⟩
  let b' : Fin 2 := if b = 0 then 1 else 0
  have hbb' : b' ≠ b := by
    rcases fin2_eq_zero_or_one b with rfl | rfl
    · simp only [b', ↓reduceIte]; intro h; cases congrArg Fin.val h
    · have h10 : (1 : Fin 2) ≠ 0 := fun h => by cases congrArg Fin.val h
      simp only [b', h10, ↓reduceIte]; intro h; cases congrArg Fin.val h
  have hne_b_eq : ∀ y : Fin 2, y ≠ b → y = b' := by
    intro y hy
    rcases fin2_eq_zero_or_one b with rfl | rfl <;>
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · exact absurd rfl hy
    · simp [b']
    · have h10 : (1 : Fin 2) ≠ 0 := fun h => by cases congrArg Fin.val h
      simp [b', h10]
    · exact absurd rfl hy
  rcases Finset.exists_subset_card_eq hb with ⟨T, hTsub, hTcard⟩
  have hT_V0 : T ⊆ V₀ := fun x hx => (Finset.mem_filter.mp (hTsub hx)).1
  have hT_col : ∀ x ∈ T, f x = b := fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  have hTerase_S0 : ∀ x ∈ T, T.erase x ∈ S₀ := by
    intro x hx
    refine Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.erase_subset x T) hT_V0, ?_⟩
    rw [Finset.card_erase_of_mem hx, hTcard]
  have hw_col : ∀ (x : {a // a ∈ T}), f (w ⟨T.erase x.1, hTerase_S0 x.1 x.2⟩) = b' := by
    intro x
    let Ax : {A // A ∈ S₀} := ⟨T.erase x.1, hTerase_S0 x.1 x.2⟩
    have hedge : insert (w Ax) Ax.1 ∈ F :=
      Finset.mem_union_left F₂ (Finset.mem_image.mpr ⟨Ax, Finset.mem_univ Ax, rfl⟩)
    rcases hf (insert (w Ax) Ax.1) hedge with ⟨u, hu, y, hy, huy⟩
    apply hne_b_eq
    intro hwb
    have hall : ∀ z ∈ insert (w Ax) Ax.1, f z = b := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzA
      · exact hwb
      · exact hT_col z (Finset.mem_of_mem_erase hzA)
    exact huy ((hall u hu).trans (hall y hy).symm)
  let g : {a // a ∈ T} → ℕ := fun x => w ⟨T.erase x.1, hTerase_S0 x.1 x.2⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hAeq : T.erase x.1 = T.erase y.1 := congrArg Subtype.val (hw_inj hxy)
    apply Subtype.ext
    by_contra hne
    have hx_in : x.1 ∈ T.erase y.1 := Finset.mem_erase.mpr ⟨hne, x.2⟩
    rw [← hAeq] at hx_in
    exact (Finset.mem_erase.mp hx_in).1 rfl
  let U : Finset ℕ := T.attach.image g
  have hU_card : U.card = t := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach, hTcard]
  have hU_V1 : U ⊆ V₁ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, -, rfl⟩
    exact Finset.mem_range.mpr (hw_lt _)
  have hU_col : ∀ z ∈ U, f z = b' := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, -, rfl⟩
    exact hw_col x
  have hT_V1 : T ⊆ V₁ := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp (hT_V0 hx)) (Nat.le_add_right B₀ _))
  rcases Finset.exists_subset_card_eq (Nat.sub_le t 1 |>.trans_eq hTcard.symm) with
    ⟨A', hA'sub, hA'card⟩
  rcases Finset.exists_subset_card_eq (Nat.sub_le t 1 |>.trans_eq hU_card.symm) with
    ⟨B', hB'sub, hB'card⟩
  have hA'S1 : A' ∈ S₁ := Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hA'sub hT_V1, hA'card⟩
  have hB'S1 : B' ∈ S₁ := Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hB'sub hU_V1, hB'card⟩
  let p : {q // q ∈ P₁} := ⟨(A', B'), Finset.mem_product.mpr ⟨hA'S1, hB'S1⟩⟩
  by_cases hvb : f (v p) = b
  · have hedge : insert (v p) A' ∈ F :=
      Finset.mem_union_right F₁ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_insert_self _ _⟩)
    rcases hf (insert (v p) A') hedge with ⟨u, hu, y, hy, huy⟩
    have hall : ∀ z ∈ insert (v p) A', f z = b := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzA
      · exact hvb
      · exact hT_col z (hA'sub hzA)
    exact huy ((hall u hu).trans (hall y hy).symm)
  · have hvb' : f (v p) = b' := hne_b_eq (f (v p)) hvb
    have hedge : insert (v p) B' ∈ F :=
      Finset.mem_union_right F₁ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    rcases hf (insert (v p) B') hedge with ⟨u, hu, y, hy, huy⟩
    have hall : ∀ z ∈ insert (v p) B', f z = b' := by
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzB
      · exact hvb'
      · exact hU_col z (hB'sub hzB)
    exact huy ((hall u hu).trans (hall y hy).symm)

/--
For every `t : ℕ` and `c : ℝ`, `SparseImpliesPropertyB t c` implies `c < 2`.
-/
theorem erdos_1022.variants.lt_two :
    ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2 := by
  intro t c hS
  by_contra hnot
  have hc : 2 ≤ c := not_lt.mp hnot
  match t with
  | 0 =>
    let F : Finset (Finset ℕ) := {∅}
    have hpropB : F.HasPropertyB := by
      refine hS F (fun _ _ => Nat.zero_le _) fun X hX => ?_
      have hcard_le : (F.hypergraphInduce X).card ≤ 1 := by
        calc
          (F.hypergraphInduce X).card ≤ F.card := Finset.card_filter_le _ _
          _ = 1 := Finset.card_singleton _
      have hX_ge : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
      have hr_le : ((F.hypergraphInduce X).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
      nlinarith
    rcases hpropB with ⟨_, hf⟩
    rcases hf ∅ (Finset.mem_singleton_self ∅) with ⟨x, hx, -⟩
    exact Finset.notMem_empty x hx
  | 1 =>
    let F : Finset (Finset ℕ) := {{0}}
    have hpropB : F.HasPropertyB := by
      refine hS F (fun A hA => by rw [Finset.mem_singleton.mp hA]; exact le_rfl) fun X hX => ?_
      have hcard_le : (F.hypergraphInduce X).card ≤ 1 := by
        calc
          (F.hypergraphInduce X).card ≤ F.card := Finset.card_filter_le _ _
          _ = 1 := Finset.card_singleton _
      have hX_ge : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
      have hr_le : ((F.hypergraphInduce X).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
      nlinarith
    rcases hpropB with ⟨f, hf⟩
    rcases hf {0} (Finset.mem_singleton_self {0}) with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
    exact hxy rfl
  | t + 2 =>
    exact lt_two_of_ge_two (Nat.le_add_left 2 t) hc hS

end Erdos1022
