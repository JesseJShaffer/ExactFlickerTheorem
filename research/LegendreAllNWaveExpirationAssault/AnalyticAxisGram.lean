import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

theorem gram_expand (S : Finset ℕ) (g : ℕ → ℂ) :
    ((‖∑ a ∈ S, g a‖^2:ℝ):ℂ) = ∑ a ∈ S, ∑ t ∈ S, g a*conj (g t) := by
  rw [Complex.sq_norm,←Complex.mul_conj,map_sum,sum_mul]
  simp_rw [mul_sum]

theorem axis_gram_upper (S B : Finset ℕ) (F : ℕ → ℕ → ℂ) {D E : ℝ} (he : 0 ≤ E)
    (diag : ∀ a ∈ S, ∑ b ∈ B, ‖F a b‖^2 ≤ D)
    (pair : ∀ a ∈ S, ∀ t ∈ S, a ≠ t →
      ‖∑ b ∈ B, F a b*conj (F t b)‖ ≤ E) :
    ∑ b ∈ B, ‖∑ a ∈ S, F a b‖^2 ≤ S.card*(D+S.card*E) := by
  have hr (a : ℕ) (ha : a ∈ S) :
      ‖∑ t ∈ S, ∑ b ∈ B, F a b * conj (F t b)‖ ≤ D+S.card*E := by
    rw [←add_sum_erase _ _ ha]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_sum_le _ _).trans
      simpa only [norm_mul,Complex.norm_conj,pow_two] using diag a ha
    apply (norm_sum_le_of_le _ (fun t ht => pair a ha t (mem_erase.mp ht).2
      (mem_erase.mp ht).1.symm)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset a S))) he
  have h0 : 0 ≤ ∑ b ∈ B, ‖∑ a ∈ S, F a b‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [←abs_of_nonneg h0,←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  simp_rw [gram_expand S (fun a => F a _)]
  rw [sum_comm]
  simp_rw [sum_comm (s := B) (t := S)]
  simpa only [sum_const,nsmul_eq_mul] using norm_sum_le_of_le S hr

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
