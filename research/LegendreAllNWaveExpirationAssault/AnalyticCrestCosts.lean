import AnalyticShiftCharge
import AnalyticPriceFrequency
import AnalyticHeldError
import LabelHeightControl
import OwnerPrice
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem sample_cost_polynomial {f n u : ℝ} (hf : 0 < f) (hn : f^2 ≤ n)
    (hu : u ≤ 2*f*n) :
    n*(f^8*(30*f^3)^2)+2*(u/f^3+1)*(f^8)^2 ≤ 906*n*f^14 := by
  have h : u/f^3+1 ≤ 3*n/f^2 := by
    rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    apply hu.trans
    field_simp
    linarith only [hn]
  refine (add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) _).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem crest_cost_polynomial {N U F : ℕ} (hf : 2 ≤ F) (hn : F^2 ≤ N)
    (hu : U ≤ 2*F*N) :
    4*((N:ℝ)*(↑(F^8:ℕ):ℝ)^3*toneCap N U (4*F) +
      (↑(F^10:ℕ):ℝ)*roundToll N U (F^3) (F^8)) ≤
    584960*((Nat.log 2 N:ℝ)+2)^2 * N^2 * (F:ℝ)^25 := by
  obtain ⟨hp,hl⟩ := price_height_flex (label_height hf hn hu)
  let K : ℝ := (Nat.log 2 N:ℝ)+2
  have hk : 0 ≤ K := by unfold K; positivity
  have hp' : (ownerPrice U:ℝ) ≤ 40*K := by unfold K; exact_mod_cast hp
  have hl' : (Nat.log 2 U:ℝ)+2 ≤ 2*K := by unfold K; exact_mod_cast hl
  have hu' : (U:ℝ) ≤ 2*(F:ℝ)*N := by exact_mod_cast hu
  have hf' : (0:ℝ)<F := by exact_mod_cast (by linarith : 0 < F)
  have hs : phaseErrorCap N U (F^3) (F^8) ≤ 906*(N:ℝ)*F^14 := by
    unfold phaseErrorCap
    push_cast
    exact sample_cost_polynomial hf' (by exact_mod_cast hn) hu'
  unfold roundToll toneCap
  push_cast
  trans 4*((N:ℝ)*((F:ℝ)^8)^3*(40*K*(8*(4*F)*K*N)) +
    (F:ℝ)^10*(40*K*(2*K*(2*F*N))*(906*(N:ℝ)*F^14)))
  · have h0 : 0 ≤ phaseErrorCap N U (F^3) (F^8) := by unfold phaseErrorCap; positivity
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp' (by positivity))
        (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul hp' (mul_le_mul hl' hu' (by positivity) (by positivity))
        (by positivity) (by positivity)) hs h0 (by positivity)) (by positivity)
  unfold K
  exact le_of_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
