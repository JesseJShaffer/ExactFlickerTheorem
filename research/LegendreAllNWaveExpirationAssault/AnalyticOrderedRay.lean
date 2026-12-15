import AnalyticOrderedPeak
import AnalyticOrderedSquare
import AnalyticPairedClips
import AnalyticAxisPhase
import AnalyticRulerPhase
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open scoped ComplexConjugate

theorem clipped_pair_saving {A Y H Z : ℝ} {a t U V : ℕ}
    (hA : 0 < A) (h : 1 ≤ H) (hy : 10^12*H^19 ≤ Y)
    (hl : Y ≤ 2*((U:ℝ)+1)) (hu : (V:ℝ)+1 ≤ H*Y)
    (hz : (A*Y)^2 ≤ 30*Z) (hz' : Z ≤ H*(A*Y)^2)
    (ha : A ≤ a) (ht : (t:ℝ) ≤ 2*A) (hlo : a < t) (hhi : (t:ℝ)-a ≤ H)
    {c : ℕ → ℂ} (hc : ‖c a‖ ≤ 1) (hc' : ‖c t‖ ≤ 1) (lo hi : ℕ) :
    ‖∑ b ∈ Ioc U V, clippedPhasor Z c lo hi a b * conj (clippedPhasor Z c lo hi t b)‖ ≤
      Y/H := by
  have ha' : 0 < a := by exact_mod_cast (hA.trans_le ha)
  rw [clip_gram_sum ha' hlo,norm_mul,norm_mul,Complex.norm_conj]
  have hw : ‖c a‖*‖c t‖ ≤ 1 := by nlinarith [norm_nonneg (c a)]
  apply (mul_le_of_le_one_left (norm_nonneg _) hw).trans
  apply interval_axis_saving hA h hy _ _ hz hz' ha ht hlo hhi
  · exact hl.trans (by gcongr;exact le_max_left _ _)
  · apply le_trans _ hu
    gcongr
    exact min_le_left _ _

theorem rectangular_phase_read {A Y R D Z : ℝ} {S : Finset ℕ} {U V : ℕ}
    (hA : 0 < A) (hR : 1 ≤ R) (hy : 10^12*(R^4)^19 ≤ Y)
    (hl : Y ≤ 2*((U:ℝ)+1)) (hu : (V:ℝ)+1 ≤ (R^4)*Y)
    (hd : Y ≤ D) (hb : ((Ioc U V).card:ℝ) ≤ D)
    (hz : (A*Y)^2 ≤ 30*Z) (hz' : Z ≤ (R^4)*(A*Y)^2)
    (hs : (S.card:ℝ) ≤ R^4) (ha : ∀ a ∈ S, A ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*A)
    (hw : ∀ a ∈ S, ∀ t ∈ S, (t:ℝ)-a ≤ R^4)
    {c : ℕ → ℂ} (hc : ∀ a ∈ S, ‖c a‖ ≤ 1) (lo hi : ℕ) (q r : ℕ → ℕ) :
    ‖∑ b ∈ Ioc U V, ∑ a ∈ weakCut q S (r b), clippedPhasor Z c lo hi a b‖ ≤
      2*R^3*D := by
  have hr : 0 < R := by linarith
  refine ordered_axis_peak hr hb hs ?_ ?_ q r
  · intro a h b _
    unfold clippedPhasor
    split
    · rw [norm_mul,axisPhase,phase_one,mul_one]
      exact hc a h
    simp
  intro a h t ht he
  exact (clipped_pair_saving hA (one_le_pow₀ hR) hy hl hu hz hz' (ha a h).1
    (ha t ht).2 he (hw a h t ht) (hc a h) (hc t ht) lo hi).trans
      (div_le_div_of_nonneg_right hd (by positivity))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
