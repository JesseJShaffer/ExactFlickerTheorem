import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Peg Board Point #38 — Erdős Problem 318 (Part I: Positive Density Without Property `P₁`)

Unconditional Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Data/Set/Density.lean`
  - `Set.partialDensity`, `Set.HasDensity`, `Set.HasPosDensity`
- `FormalConjectures/ErdosProblems/318.lean`
  - `Erdos318.P₁`
  - `Erdos318.erdos_318.parts.i`

Note on imports: `ℝ` enters strictly through the verbatim upstream definitions of `Set.HasPosDensity`
and `Erdos318.P₁`. The witness is `A = {n : ℕ | Odd n} ∪ {2}`, which has natural density `1 / 2`
(squeezed cleanly between `1 / 2` and `1 / 2 + 1 / b` for all `b ≥ 3`) and fails `P₁` by the
odd-product denominator clearing contradiction with `f 2 = -1` and `f n = 1` for `n ≠ 2`.
-/

open Filter
open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
positive density (relative to a set `A`) if there exists a positive `α : ℝ` such that
`S` has density `α` (relative to a set `A`).
-/
def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

end Set

open Set

namespace Erdos318

/-- A set `A : Set ℕ` is said to have property `P₁` if for any nonconstant sequence
`f : A → {-1, 1}`, one can always select a finite, nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, fₙ / n = 0`. -/
def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

private def witnessSet : Set ℕ := {n : ℕ | Odd n} ∪ {2}

private lemma odd_prod_finset {T : Finset ℕ} (hodd : ∀ n ∈ T, Odd n) :
    Odd (∏ n ∈ T, n) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact odd_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact Odd.mul (hodd a (Finset.mem_insert_self a s))
      (ih fun n hn => hodd n (Finset.mem_insert_of_mem hn))

private lemma witnessSet_not_P1 : ¬ P₁ witnessSet := by
  intro hP
  have h2_mem : (2 : ℕ) ∈ witnessSet \ {0} :=
    ⟨Or.inr rfl, fun h => by cases Set.mem_singleton_iff.mp h⟩
  have h1_mem : (1 : ℕ) ∈ witnessSet \ {0} :=
    ⟨Or.inl odd_one, fun h => by cases Set.mem_singleton_iff.mp h⟩
  let f : ℕ → ℝ := fun n => if n = 2 then -1 else 1
  have hf_ne_one : f ∘ (Subtype.val : (witnessSet \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
    intro hfun
    have hv := congrFun hfun ⟨2, h2_mem⟩
    simp only [Function.comp_apply, f, ↓reduceIte] at hv
    linarith
  have hf_ne_neg_one : f ∘ (Subtype.val : (witnessSet \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
    intro hfun
    have hv := congrFun hfun ⟨1, h1_mem⟩
    simp only [Function.comp_apply, f] at hv
    have h12 : (1 : ℕ) ≠ 2 := fun h => by cases h
    simp only [h12, ↓reduceIte] at hv
    linarith
  have hf_range : Set.range f ⊆ {1, -1} := by
    rintro y ⟨n, rfl⟩
    by_cases hn : n = 2 <;> simp [f, hn]
  rcases hP f hf_ne_one hf_ne_neg_one hf_range with ⟨S, hSne, hSsub, hSsum⟩
  by_cases h2S : 2 ∈ S
  · let T : Finset ℕ := S.erase 2
    have hT_odd : ∀ n ∈ T, Odd n := by
      intro n hnT
      have hn_ne : n ≠ 2 := (Finset.mem_erase.mp hnT).1
      have hnS : n ∈ S := (Finset.mem_erase.mp hnT).2
      rcases (hSsub hnS).1 with hodd | h2eq
      · exact hodd
      · exact absurd h2eq hn_ne
    have hT_ne0 : ∀ n ∈ T, n ≠ 0 := by
      intro n hnT
      have hnS : n ∈ S := (Finset.mem_erase.mp hnT).2
      exact fun h0 => (hSsub hnS).2 (Set.mem_singleton_iff.mpr h0)
    have hsplit : f 2 / (2 : ℝ) + ∑ n ∈ T, f n / (n : ℝ) = 0 := by
      have h := Finset.add_sum_erase S (fun n => f n / (n : ℝ)) h2S
      rw [hSsum] at h
      simpa only [Nat.cast_ofNat] using h
    have hT_congr : ∑ n ∈ T, f n / (n : ℝ) = ∑ n ∈ T, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hnT => ?_
      have hn_ne : n ≠ 2 := (Finset.mem_erase.mp hnT).1
      simp only [f, hn_ne, ↓reduceIte]
    rw [hT_congr] at hsplit
    simp only [f, ↓reduceIte] at hsplit
    have hsum_eq : ∑ n ∈ T, (1 : ℝ) / (n : ℝ) = (1 : ℝ) / (2 : ℝ) := by linarith
    let M : ℕ := ∏ n ∈ T, n
    have hM_odd : Odd M := odd_prod_finset hT_odd
    have hterm_mul : ∀ n ∈ T, (M : ℝ) * ((1 : ℝ) / (n : ℝ)) = ((M / n : ℕ) : ℝ) := by
      intro n hnT
      have hn_dvd : n ∣ M := Finset.dvd_prod_of_mem id hnT
      have hcancel : n * (M / n) = M := Nat.mul_div_cancel' hn_dvd
      have hcancel_r : (n : ℝ) * ((M / n : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hcancel
      have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast hT_ne0 n hnT
      field_simp [hn_r]
      linarith
    have hmul_M : ∑ n ∈ T, ((M / n : ℕ) : ℝ) = (M : ℝ) / (2 : ℝ) := by
      have h1 := congrArg (fun x : ℝ => (M : ℝ) * x) hsum_eq
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm_mul, mul_one_div] at h1
      exact h1
    have hmul_2 : (2 : ℝ) * ∑ n ∈ T, ((M / n : ℕ) : ℝ) = (M : ℝ) := by linarith
    have hnat_eq : 2 * ∑ n ∈ T, (M / n) = M := by
      have hr : ((2 * ∑ n ∈ T, (M / n) : ℕ) : ℝ) = (M : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
        exact hmul_2
      exact Nat.cast_injective hr
    have hM_even : Even M := by
      rw [← hnat_eq]
      exact even_two.mul_right _
    exact (Nat.not_even_iff_odd.mpr hM_odd) hM_even
  · have hpos : 0 < ∑ n ∈ S, f n / (n : ℝ) := by
      refine Finset.sum_pos (fun n hnS => ?_) hSne
      have hn_ne : n ≠ 2 := fun h2 => h2S (h2 ▸ hnS)
      have hn_ne0 : n ≠ 0 := fun h0 => (hSsub hnS).2 (Set.mem_singleton_iff.mpr h0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn_ne0
      simp only [f, hn_ne, ↓reduceIte]
      exact div_pos zero_lt_one hn_pos
    linarith

private lemma odd_inter_Iio_ncard (b : ℕ) :
    ({n : ℕ | Odd n} ∩ Set.Iio b).ncard = b / 2 := by
  let S : Finset ℕ := (Finset.range (b / 2)).image (fun k => 2 * k + 1)
  have hEq : ({n : ℕ | Odd n} ∩ Set.Iio b) = (S : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, Finset.mem_coe, S,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, rfl⟩, hlt⟩
      refine ⟨k, ?_, rfl⟩
      have h2k2 : 2 * (k + 1) ≤ b := by
        rw [Nat.mul_add, Nat.mul_one]
        exact hlt
      have hk1 : k + 1 ≤ b / 2 :=
        (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 1)).mpr (by rw [Nat.mul_comm]; exact h2k2)
      exact hk1
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      have h1 : 2 * (k + 1) ≤ 2 * (b / 2) := Nat.mul_le_mul_left 2 hk
      have h2 : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
      have h3 : 2 * k + 2 ≤ b := by
        have hmul : 2 * (k + 1) = 2 * k + 2 := by rw [Nat.mul_add, Nat.mul_one]
        exact Nat.le_trans (hmul ▸ h1) h2
      exact h3
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro x y hxy
    have h2 : 2 * x = 2 * y := Nat.succ.inj hxy
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h2
  rw [hEq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma witnessSet_inter_Iio_ncard {b : ℕ} (hb : 3 ≤ b) :
    ((witnessSet ∩ Set.univ) ∩ Set.Iio b).ncard = b / 2 + 1 := by
  rw [Set.inter_univ]
  have h2lt : (2 : ℕ) < b := Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hb
  have hsplit : witnessSet ∩ Set.Iio b = insert 2 ({n : ℕ | Odd n} ∩ Set.Iio b) := by
    ext n
    simp only [witnessSet, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨hodd | rfl, hlt⟩
      · exact Or.inr ⟨hodd, hlt⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hodd, hlt⟩)
      · exact ⟨Or.inr rfl, h2lt⟩
      · exact ⟨Or.inl hodd, hlt⟩
  have h2not : (2 : ℕ) ∉ ({n : ℕ | Odd n} ∩ Set.Iio b) := by
    rintro ⟨hodd, -⟩
    exact (Nat.not_even_iff_odd.mpr hodd) even_two
  have hfin : ({n : ℕ | Odd n} ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  rw [hsplit, Set.ncard_insert_of_notMem h2not hfin, odd_inter_Iio_ncard b]

private lemma witnessSet_hasPosDensity : HasPosDensity witnessSet := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  rw [Set.HasDensity]
  have hupper_tendsto : Tendsto (fun b : ℕ => (1 / 2 : ℝ) + 1 / (b : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h1 : Tendsto (fun b : ℕ => (1 / 2 : ℝ) + 1 / (b : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) + 0)) :=
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    simpa only [add_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with b hb
    have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter]
      have hIio : Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
        ext k; simp
      rw [hIio, Set.ncard_coe_finset, Finset.card_range]
    have hnum : ((witnessSet ∩ Set.univ) ∩ Set.Iio b).ncard = b / 2 + 1 :=
      witnessSet_inter_Iio_ncard hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hb
    have hnat_lb : b ≤ 2 * (b / 2 + 1) := by
      have hdiv := Nat.div_add_mod b 2
      have hmod : b % 2 ≤ 2 := Nat.le_of_lt (Nat.mod_lt b (Nat.zero_lt_succ 1))
      calc
        b = 2 * (b / 2) + b % 2 := hdiv.symm
        _ ≤ 2 * (b / 2) + 2 := Nat.add_le_add_left hmod _
        _ = 2 * (b / 2 + 1) := (Nat.mul_add 2 (b / 2) 1).symm
    have hr_lb : (b : ℝ) ≤ 2 * ((b / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat_lb
    simp only [Set.partialDensity, hnum, hden]
    rw [le_div_iff₀ hb_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 3] with b hb
    have hden : (Set.univ ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter]
      have hIio : Set.Iio b = ((Finset.range b : Finset ℕ) : Set ℕ) := by
        ext k; simp
      rw [hIio, Set.ncard_coe_finset, Finset.card_range]
    have hnum : ((witnessSet ∩ Set.univ) ∩ Set.Iio b).ncard = b / 2 + 1 :=
      witnessSet_inter_Iio_ncard hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hb
    have hnat_ub : 2 * (b / 2 + 1) ≤ b + 2 := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le b 2) 2
    have hr_ub : 2 * ((b / 2 + 1 : ℕ) : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hnat_ub
    simp only [Set.partialDensity, hnum, hden]
    have hne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
    have hrhs : (1 / 2 : ℝ) + 1 / (b : ℝ) = ((b : ℝ) + 2) / (2 * (b : ℝ)) := by
      field_simp [hne]
    rw [hrhs, div_le_div_iff₀ hb_pos (by linarith : (0 : ℝ) < 2 * (b : ℝ))]
    nlinarith

/-- There exists a set `A` with positive density that does not have property `P₁`. -/
theorem erdos_318.parts.i : ∃ A : Set ℕ, HasPosDensity A ∧ ¬ P₁ A :=
  ⟨witnessSet, witnessSet_hasPosDensity, witnessSet_not_P1⟩

end Erdos318
