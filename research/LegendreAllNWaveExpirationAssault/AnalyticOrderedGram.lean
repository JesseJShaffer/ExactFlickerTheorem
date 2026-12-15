import AnalyticOrderedSquare
import AnalyticAxisGram
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

theorem restricted_axis_gram {S B : Finset ℕ} {F : ℕ → ℕ → ℂ} {D R : ℝ}
    (hr : 0 < R) (hd : 0 ≤ D) (hs : S.card ≤ R^4)
    (diag : ∀ a ∈ S, ∑ b ∈ B, ‖F a b‖^2 ≤ D)
    (pair : ∀ a ∈ S, ∀ t ∈ S, a ≠ t →
      ‖∑ b ∈ B, F a b*conj (F t b)‖ ≤ D/R^4)
    {A : Finset ℕ} (ha : A ⊆ S) :
    ∑ b ∈ B, ‖∑ a ∈ A, F a b‖^2 ≤ R^4*(2*D) := by
  have hw : (A.card:ℝ) ≤ R^4 := (Nat.cast_le.mpr (card_le_card ha)).trans hs
  have hx := axis_gram_upper A B F (by positivity : 0 ≤ D/R^4)
    (fun a h => diag a (ha h)) (fun a h t ht => pair a (ha h) t (ha ht))
  apply hx.trans
  have hv := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ D/R^4)
  rw [mul_div_cancel₀ _ (by positivity : R^4 ≠ 0)] at hv
  exact mul_le_mul hw (by linarith only [hv]) (by positivity) (by positivity)

theorem ordered_axis_cost {S B : Finset ℕ} {F : ℕ → ℕ → ℂ} {D R : ℝ}
    (hr : 0 < R) (hd : 0 ≤ D) (hs : S.card ≤ R^4)
    (diag : ∀ a ∈ S, ∑ b ∈ B, ‖F a b‖^2 ≤ D)
    (pair : ∀ a ∈ S, ∀ t ∈ S, a ≠ t →
      ‖∑ b ∈ B, F a b*conj (F t b)‖ ≤ D/R^4)
    (q r : ℕ → ℕ) :
    ∑ b ∈ B, ‖∑ a ∈ weakCut q S (r b), F a b‖^2 ≤ 4*R^6*D := by
  have h (a : ℕ) (ha : a ∈ S) (A : Finset ℕ) (hA : A ⊆ S) :
      ∑ b ∈ B, ‖F a b‖*‖∑ t ∈ A, F t b‖ ≤ 2*R^2*D := by
    have h0 := sum_mul_sq_le_sq_mul_sq B (fun b => ‖F a b‖)
      (fun b => ‖∑ t ∈ A, F t b‖)
    have he := restricted_axis_gram hr hd hs diag pair hA
    apply le_of_sq_le_sq _ (by positivity)
    exact h0.trans ((mul_le_mul (diag a ha) he (sum_nonneg fun _ _ => sq_nonneg _) hd).trans
      (by linarith only [show 0 ≤ R^4*D^2 by positivity]))
  apply (sum_le_sum (s:=B) (fun b _ => ordered_square_upper S (fun a => F a b) q (r b))).trans
  rw [sum_add_distrib,sum_comm,sum_comm (s:=B),←sum_add_distrib]
  have h' (a : ℕ) (ha : a ∈ S) := add_le_add (h a ha (weakCut q S (q a)) (filter_subset _ _))
    (h a ha (beforeCut q S (q a)) (filter_subset _ _))
  apply (sum_le_sum h').trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ R^2*D by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
