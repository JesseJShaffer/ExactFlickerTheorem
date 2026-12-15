import AnalyticOrderedGram
import AnalyticOrderedSquare
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

theorem ordered_axis_peak {S B : Finset ℕ} {F : ℕ → ℕ → ℂ} {D R : ℝ}
    (hr : 0 < R) (hb : (B.card:ℝ) ≤ D) (hs : S.card ≤ R^4)
    (hf : ∀ a ∈ S, ∀ b ∈ B, ‖F a b‖ ≤ 1)
    (pair : ∀ a ∈ S, ∀ t ∈ S, a < t →
      ‖∑ b ∈ B, F a b*conj (F t b)‖ ≤ D/R^4)
    (q r : ℕ → ℕ) :
    ‖∑ b ∈ B, ∑ a ∈ weakCut q S (r b), F a b‖ ≤ 2*R^3*D := by
  have hd : 0 ≤ D := (Nat.cast_nonneg _).trans hb
  have diag (a : ℕ) (ha : a ∈ S) : ∑ b ∈ B, ‖F a b‖^2 ≤ D := by
    have h := sum_le_sum (s:=B) (fun b h => pow_le_pow_left₀ (norm_nonneg _) (hf a ha b h) 2)
    simpa only [one_pow,sum_const,nsmul_eq_mul,mul_one] using h.trans
      (show (∑ _b ∈ B, (1:ℝ)^2) ≤ D by simpa using hb)
  have hp (a : ℕ) (ha : a ∈ S) (t : ℕ) (ht : t ∈ S) (h : a ≠ t) :
      ‖∑ b ∈ B, F a b*conj (F t b)‖ ≤ D/R^4 := by
    rcases lt_or_gt_of_ne h with h|h
    · exact pair a ha t ht h
    rw [←Complex.norm_conj,map_sum]
    simp only [map_mul,starRingEnd_self_apply,mul_comm (conj _)]
    exact pair t ht a ha h
  have hu := ordered_axis_cost hr hd hs diag hp q r
  let G := fun b => ∑ a ∈ weakCut q S (r b), F a b
  have hx : (∑ b ∈ B, ‖G b‖)^2 ≤ B.card*∑ b ∈ B, ‖G b‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun b => ‖G b‖)
  apply (norm_sum_le B G).trans
  apply le_of_sq_le_sq _ (by positivity)
  exact hx.trans ((mul_le_mul hb hu (sum_nonneg fun _ _ => sq_nonneg _) hd).trans
    (le_of_eq (by ring)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
