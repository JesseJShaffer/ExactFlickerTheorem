import AnalyticRayClipBox
import AnalyticOrderedRay
import AxisSlotBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem local_axis_charge {N T lo hi A V R : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hr : 1 ≤ R) (hv : 1 ≤ V) (hv' : V ≤ R^4) (ha : R^4 ≤ A)
    (hy : 10^12*(R^4)^19*A ≤ N) (ht : T+A ≤ V*N) (hl : N ≤ lo) (hu : hi ≤ T)
    (hz : (N:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*N^2)
    (hs : S ⊆ Ioc A (A+R^4)) (l u : ℕ) {c : ℕ → ℂ}
    (hc : ∀ a ∈ S, ‖c a‖ ≤ 1) (q r : ℕ → ℕ) :
    (R:ℝ)*‖clippedAxisSum S (Ioc l u) Z c q r lo hi‖ ≤ 8*V*axisSlots N A (R^4) := by
  have hp := lt_of_lt_of_le (pow_pos hr 4) ha
  have ha' : 0 < (A:ℝ) := by exact_mod_cast hp
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hv0 : 1 ≤ (V:ℝ) := by exact_mod_cast hv
  have hv1 : (V:ℝ) ≤ R^4 := by exact_mod_cast hv'
  have hs' (a : ℕ) (h : a ∈ S) : A ≤ a ∧ a ≤ 2*A := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hs h)
    exact ⟨h1.le,by linarith⟩
  rw [restrict_clip_axis hp hl hu hs']
  let Y := (N:ℝ)/A
  have hY : 10^12*((R:ℝ)^4)^19 ≤ Y := by
    apply (le_div_iff₀ ha').mpr
    exact_mod_cast hy
  have hY' : 0 ≤ Y := by unfold Y;positivity
  have hV : (T:ℝ)+A ≤ V*N := by exact_mod_cast ht
  have hn : (A:ℝ)*Y=N := mul_div_cancel₀ _ ha'.ne'
  obtain ⟨h1,h2,h3⟩ := ray_box_width hp hV l u
  have hw : (S.card:ℝ) ≤ R^4 := by
    have h := card_le_card hs
    rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hb (a : ℕ) (h : a ∈ S) : (A:ℝ) ≤ a ∧ (a:ℝ) ≤ 2*A := by exact_mod_cast hs' a h
  have hdiam (a : ℕ) (h : a ∈ S) (t : ℕ) (h' : t ∈ S) : (t:ℝ)-a ≤ R^4 := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show t ≤ R^4+a by linarith [(mem_Ioc.mp (hs h')).2,(hs' a h).1])
  have he := rectangular_phase_read ha' hr' hY h1
    (h2.trans (mul_le_mul_of_nonneg_right hv1 hY')) (le_mul_of_one_le_left hY' hv0)
    h3 (by rw [hn];exact hz) (by rw [hn];exact hz') hw hb hdiam hc lo hi q r
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg R)).trans
  have hN : 2*A ≤ N := by
    apply le_trans _ hy
    exact Nat.mul_le_mul_right A (by linarith only
      [show 1 ≤ (R^4)^19 from Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hr)])
  have hh : (R:ℝ)^4*N ≤ 4*axisSlots N A (R^4)*A := by
    exact_mod_cast axis_budget_step ha hN
  have hw' : (R:ℝ)^4*Y ≤ 4*axisSlots N A (R^4) := by
    apply le_of_mul_le_mul_right _ ha'
    rw [mul_assoc,mul_comm Y,hn]
    exact hh
  linarith only [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg V)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
