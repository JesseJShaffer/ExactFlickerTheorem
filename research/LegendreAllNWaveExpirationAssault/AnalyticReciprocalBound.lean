import AnalyticReciprocalSteps
import AnalyticNearSlopes
import AnalyticPhaseMotion
import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Integer turns are counted over the whole interval, with no spacing
assumption on its starting phase. -/
theorem reciprocal_wave_bound {e g C B R K : ℝ} (he : 0 < e) (hg : e ≤ g)
    (hc : 0 < C) (hb : 0 < B) (L : ℕ) (hr : C/B^2 ≤ R)
    (hk : (B+L)^3/C ≤ K) :
    ‖∑ i ∈ range L, wavePhase (-C/(B+i))‖ ≤
      2/e + 8/e^2*R + L*(e/g) + (R+2)*(2*K*g+1) := by
  let t := fun i : ℕ => raySlope C (B+i)
  let f := fun i : ℕ => wavePhase (-C/(B+i))
  have hr0 := lt_of_lt_of_le (by positivity) hr
  have hk0 := lt_of_lt_of_le (by positivity) hk
  have ht (i : ℕ) : 0 ≤ t i ∧ t i ≤ R := by
    refine ⟨by unfold t raySlope; positivity,?_⟩
    apply (ray_descends hc hb (show B ≤ B+i by linarith)).trans
    exact (div_le_div_of_nonneg_left hc.le (by positivity : 0 < B^2)
      (show B^2 ≤ B*(B+1) by nlinarith)).trans hr
  have hs (i j : ℕ) (hi : i ≤ j) (hj : j < L) :
      (j:ℝ)-i ≤ K*(t i-t j) := by
    have h1 : B+i ≤ B+j := by exact_mod_cast add_le_add_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ j) B
    have h2 : B+j+1 ≤ B+L := by
      have h3 : (j:ℝ)+1 ≤ L := by exact_mod_cast hj
      linarith
    have h4 := ray_separation hc (by positivity) h1 h2
    rw [add_sub_add_left_eq_sub] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hk
      (sub_nonneg.mpr (ray_descends hc (by positivity) h1)))
  have hm (i : ℕ) : t (i+1) ≤ t i :=
    ray_descends hc (by positivity) (by push_cast; linarith)
  have hf (i : ℕ) : f (i+1) = f i * wavePhase (t i) := by
    unfold f t
    push_cast
    rw [←add_assoc,reciprocal_return (by positivity)]
  have hv := return_telescope he hg L t f (fun _ => phase_one _) hf hm
  have hw := near_count hr0.le hk0.le (he.le.trans hg) (fun i _ => ht i) hs
  have hu := mul_le_mul_of_nonneg_left (show t 0-t L ≤ R by
    linarith only [(ht 0).2,(ht L).1]) (by positivity : 0 ≤ 8/e^2)
  apply hv.trans
  linarith only [hw,hu]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
