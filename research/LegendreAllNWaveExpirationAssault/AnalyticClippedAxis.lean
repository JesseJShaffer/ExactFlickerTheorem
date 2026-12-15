import CrossingAxisSum
import CrossingAxisSets
import OwnerCrossingLabel
import LabelRankBalance
import AnalyticAxisAggregation
import AnalyticRayClipBox
import AnalyticPairedClips
import AnalyticOrderedSquare
import AnalyticAxisPhase
import AnalyticRulerPhase
import AxisSlotBudget
import LimitsAndBounds.LPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open LimitsAndBounds.LPFownershipRules

def axisRoom (N U D R V : ℕ) : Prop :=
  1 ≤ R ∧ 1 ≤ V ∧ V ≤ R^4 ∧ R^4 ≤ D ∧ D^4 ≤ N ∧
  10^12*(R^4)^19*U.sqrt ≤ N ∧ U+U.sqrt ≤ V*N

noncomputable def axisRead (N U D : ℕ) (f : ℕ → ℂ) :=
  ∑ p ∈ Ioc N U, (↑(∑ a ∈ crossingLabels p D, labelSpin a):ℂ) * f p

theorem axis_reshuffle {N U D L M : ℕ} (hd : 0 < D) (hn : D^4 ≤ N)
    (hl : N ≤ L) (hm : M ≤ U) (Z : ℝ) :
    axisRead N U D (fun p => if p ∈ Ioc L M then wavePhase (-Z/p) else 0) =
      clippedAxisSum (outerAxis U D) (innerAxis U D) Z (fun a => (labelSpin a:ℂ))
        lpfOf lpfOf L M := by
  let f := fun p a : ℕ => (labelSpin a:ℂ)*(if p ∈ Ioc L M then wavePhase (-Z/p) else 0)
  trans ∑ p ∈ Ioc N U, ∑ a ∈ crossingLabels p D, f p a
  · simp only [axisRead,Int.cast_sum,sum_mul,f]
  rw [axes_sum hd hn,axes_by_source]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  change (if a*b ∈ Ioc N U then f (a*b) a else 0) =
    clippedPhasor Z (fun a => (labelSpin a:ℂ)) L M a b
  by_cases he : a*b ∈ Ioc L M
  · have he' := mem_Ioc.mp he
    have ht := mem_Ioc.mpr ⟨hl.trans_lt he'.1,he'.2.trans hm⟩
    simp only [ht,he,f,clippedPhasor,axisPhase,ite_true,Nat.cast_mul]
  simp only [f,clippedPhasor,ite_eq_right he,mul_zero,ite_self]

theorem clipped_axis_phase {N U D R V L M : ℕ} {Z : ℝ} (h : axisRoom N U D R V)
    (hl : N ≤ L) (hm : M ≤ U)
    (hz : (N:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*N^2) :
    (R:ℝ)*‖axisRead N U D (fun p => if p ∈ Ioc L M then wavePhase (-Z/p) else 0)‖ ≤
      8*V*((Nat.log 2 N:ℝ)+2)*N := by
  obtain ⟨hr,hv,hv',hd,hn,hc,ht⟩ := h
  have hr4 := Nat.one_le_pow 4 R hr
  rw [axis_reshuffle (lt_of_lt_of_le (pow_pos hr 4) hd) hn hl hm]
  have hs : outerAxis U D ⊆ Ioc D (D+R^4*U.sqrt) := by
    intro a ha
    obtain ⟨hu,ha'⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    exact mem_Ioc.mpr ⟨hu,ha'.trans ((Nat.le_mul_of_pos_left _ hr4).trans (Nat.le_add_left ..))⟩
  refine (charge_blocks hr hv hv' hd hl hm hz hz' U.sqrt hs ?_ D (U/(D+1))
    (c:=fun a => (labelSpin a:ℂ)) ?_ lpfOf lpfOf).trans ?_
  · intro a ha
    have h0 := (mem_Ioc.mp (mem_filter.mp ha).1).2
    exact ⟨(Nat.mul_le_mul_left _ h0).trans hc,(Nat.add_le_add_left h0 U).trans ht⟩
  · intro a _
    simp [labelSpin,norm_pow]
  exact_mod_cast (show 8*V*axisSlots N D (R^4*U.sqrt) ≤ 8*V*(Nat.log 2 N+2)*N from by
    rw [mul_assoc (8*V) _ N]
    exact Nat.mul_le_mul_left _ (axis_slots_total ..))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
