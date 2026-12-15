import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Peg Board Point #19 — Erdős Problem 318 (Single Positive Even Element)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/318.lean`
  - `Erdos318.P₁`
  - `Erdos318.erdos_318.variants.contain_single_even`

Note on imports: `Mathlib.Basic.Real.Basic` is imported strictly to match the verbatim
upstream signature of `Erdos318.P₁`, which quantifies over `f : ℕ → ℝ`. The core
contradiction clears denominators directly back to `ℕ` parity (`Even` vs `Odd`).
-/

namespace Erdos318

/-- A set `A : Set ℕ` is said to have property `P₁` if for any nonconstant sequence
`f : A → {-1, 1}`, one can always select a finite, nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, fₙ / n = 0`. -/
def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0

private theorem odd_prod_finset {T : Finset ℕ} (hodd : ∀ n ∈ T, Odd n) :
    Odd (∏ n ∈ T, n) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact odd_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact Odd.mul (hodd a (Finset.mem_insert_self a s))
      (ih fun n hn => hodd n (Finset.mem_insert_of_mem hn))

/-- For any infinite set `A` containing exactly one positive even number, `A` does not have
property `P₁`. -/
theorem erdos_318.variants.contain_single_even {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ P₁ A := by
  intro hP
  rcases Set.ncard_eq_one.mp hA' with ⟨e₀, he₀_eq⟩
  have he₀_in : e₀ ∈ {n | n ∈ A \ {0} ∧ Even n} := by
    rw [he₀_eq]
    exact Set.mem_singleton e₀
  have he₀_mem : e₀ ∈ A \ {0} := he₀_in.1
  have he₀_even : Even e₀ := he₀_in.2
  have he₀_ne0 : e₀ ≠ 0 := by
    intro h0
    exact he₀_mem.2 (Set.mem_singleton_iff.mpr h0)
  have hodd_other : ∀ n ∈ A \ {0}, n ≠ e₀ → Odd n := by
    intro n hn hne
    rw [← Nat.not_even_iff_odd]
    intro heven
    have hmem : n ∈ {k | k ∈ A \ {0} ∧ Even k} := ⟨hn, heven⟩
    rw [he₀_eq, Set.mem_singleton_iff] at hmem
    exact hne hmem
  have hdiff_inf : (A \ ({0, e₀} : Set ℕ)).Infinite := hA.sdiff (Set.toFinite {0, e₀})
  rcases hdiff_inf.nonempty with ⟨o₀, ho₀A, ho₀_not⟩
  have ho₀_ne0 : o₀ ≠ 0 := fun h0 => ho₀_not (by rw [h0]; left; rfl)
  have ho₀_nee₀ : o₀ ≠ e₀ := fun he => ho₀_not (by rw [he]; right; rfl)
  have ho₀_mem : o₀ ∈ A \ {0} := ⟨ho₀A, fun h => ho₀_ne0 (Set.mem_singleton_iff.mp h)⟩
  let f : ℕ → ℝ := fun n => if n = e₀ then -1 else 1
  have hf_ne_one : f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) := by
    intro hfun
    have hv := congrFun hfun ⟨e₀, he₀_mem⟩
    simp only [Function.comp_apply, f, ↓reduceIte] at hv
    norm_num at hv
  have hf_ne_neg_one : f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => -1) := by
    intro hfun
    have hv := congrFun hfun ⟨o₀, ho₀_mem⟩
    simp only [Function.comp_apply, f, ite_eq_right ho₀_nee₀] at hv
    norm_num at hv
  have hf_range : Set.range f ⊆ {1, -1} := by
    rintro y ⟨n, rfl⟩
    by_cases hn : n = e₀
    · simp [f, hn]
    · simp [f, hn]
  rcases hP f hf_ne_one hf_ne_neg_one hf_range with ⟨S, hSne, hSsub, hSsum⟩
  by_cases he₀S : e₀ ∈ S
  · set T : Finset ℕ := S.erase e₀
    have hT_odd : ∀ n ∈ T, Odd n := by
      intro n hnT
      have hn_ne : n ≠ e₀ := (Finset.mem_erase.mp hnT).1
      have hnS : n ∈ S := (Finset.mem_erase.mp hnT).2
      exact hodd_other n (hSsub hnS) hn_ne
    have hT_ne0 : ∀ n ∈ T, n ≠ 0 := by
      intro n hnT
      have hnS : n ∈ S := (Finset.mem_erase.mp hnT).2
      exact fun h0 => (hSsub hnS).2 (Set.mem_singleton_iff.mpr h0)
    have hsplit : f e₀ / (e₀ : ℝ) + ∑ n ∈ T, f n / (n : ℝ) = 0 := by
      rw [Finset.add_sum_erase S (fun n => f n / (n : ℝ)) he₀S, hSsum]
    have hT_congr : ∑ n ∈ T, f n / (n : ℝ) = ∑ n ∈ T, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hnT => ?_
      have hn_ne : n ≠ e₀ := (Finset.mem_erase.mp hnT).1
      simp only [f, ite_eq_right hn_ne]
    rw [hT_congr] at hsplit
    simp only [f, ↓reduceIte] at hsplit
    have hsum_eq : ∑ n ∈ T, (1 : ℝ) / (n : ℝ) = (1 : ℝ) / (e₀ : ℝ) := by
      have hneg : (-1 : ℝ) / (e₀ : ℝ) = -((1 : ℝ) / (e₀ : ℝ)) := neg_div (e₀ : ℝ) 1
      linarith
    set M : ℕ := ∏ n ∈ T, n
    have hM_odd : Odd M := odd_prod_finset hT_odd
    have hterm_mul : ∀ n ∈ T, (M : ℝ) * ((1 : ℝ) / (n : ℝ)) = ((M / n : ℕ) : ℝ) := by
      intro n hnT
      have hn_dvd : n ∣ M := Finset.dvd_prod_of_mem id hnT
      have hcancel : n * (M / n) = M := Nat.mul_div_cancel' hn_dvd
      have hcancel_r : (n : ℝ) * ((M / n : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hcancel
      have hn_r : (n : ℝ) ≠ 0 := by exact_mod_cast hT_ne0 n hnT
      field_simp [hn_r]
      linarith
    have hmul_M : ∑ n ∈ T, ((M / n : ℕ) : ℝ) = (M : ℝ) / (e₀ : ℝ) := by
      have h1 := congrArg (fun x : ℝ => (M : ℝ) * x) hsum_eq
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm_mul, mul_one_div] at h1
      exact h1
    have he₀_r : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀_ne0
    have hmul_e₀ : (e₀ : ℝ) * ∑ n ∈ T, ((M / n : ℕ) : ℝ) = (M : ℝ) := by
      have h2 := congrArg (fun x : ℝ => (e₀ : ℝ) * x) hmul_M
      rw [mul_div_cancel₀ _ he₀_r] at h2
      exact h2
    have hnat_eq : e₀ * ∑ n ∈ T, (M / n) = M := by
      have hr : ((e₀ * ∑ n ∈ T, (M / n) : ℕ) : ℝ) = (M : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_sum]
        exact hmul_e₀
      exact Nat.cast_injective hr
    have hM_even : Even M := by
      rw [← hnat_eq]
      exact he₀_even.mul_right (∑ n ∈ T, (M / n))
    exact (Nat.not_even_iff_odd.mpr hM_odd) hM_even
  · have hpos : 0 < ∑ n ∈ S, f n / (n : ℝ) := by
      refine Finset.sum_pos (fun n hnS => ?_) hSne
      have hn_ne : n ≠ e₀ := fun he => he₀S (he ▸ hnS)
      have hn_ne0 : n ≠ 0 := fun h0 => (hSsub hnS).2 (Set.mem_singleton_iff.mpr h0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn_ne0
      simp only [f, ite_eq_right hn_ne]
      exact div_pos zero_lt_one hn_pos
    linarith

end Erdos318
