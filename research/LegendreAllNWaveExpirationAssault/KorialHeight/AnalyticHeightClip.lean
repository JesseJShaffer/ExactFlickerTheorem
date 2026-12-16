import AnalyticRailBand
import AnalyticClipSupports
import AnalyticBeltReturn
import AnalyticBeltGain
import AnalyticRailWidth
import AnalyticRailGram
import AnalyticRailPrice
import AnalyticStrikeFold
import AnalyticStrikeClip
import AnalyticStrikeCost
import SupportCombs
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}
variable {c A B : ℕ}

/-- A larger test bank leaves the supported combinations intact. Any
new label costs more than the old ruler's entire available height. -/
theorem supported_area (hc : 0<c) (hcb : c ≤ b) (hl : L ≤ Real.log c)
    (f : Finset ℕ → ℝ) (hf : ∀ S, railTop L S = 0 → f S = 0) :
    railArea (pulseBank b) f = railArea (pulseBank c) f := by
  have hs : pulseBank c ⊆ pulseBank b := by
    intro p hp
    obtain ⟨h,ha⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.two_le,(mem_Icc.mp h).2.trans hcb⟩,ha⟩
  refine (sum_subset (powerset_mono.mpr hs) ?_).symm
  intro S hh hn
  suffices ht : railTop L S = 0 by simp only [hf S ht,mul_zero]
  refine max_eq_right (sub_nonpos.mpr ?_)
  by_contra! hm
  apply hn
  refine mem_powerset.mpr (fun p hp => ?_)
  have h := pulse_rails b p (mem_powerset.mp hh hp)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le,?_⟩,h⟩
  apply le_of_not_gt
  intro hg
  exact hm.not_ge (hl.trans ((Real.log_le_log (Nat.cast_pos.mpr hc)
    (Nat.cast_le.mpr hg.le)).trans (rail_inside hp)))

theorem supported_bill (hc : 10^12 ≤ Real.log c) (hcb : c ≤ b) :
    railBill (pulseBank b) (railTop (strikeHeight (Real.log c))) ≤ c := by
  have hv : 0<c := by linarith [bank_onset hc]
  have hl : strikeHeight (Real.log c) ≤ Real.log c := by unfold strikeHeight; linarith
  rw [railBill,supported_area hv hcb hl _ (fun S h => by simp [h])]
  exact rail_bill_upper hc

theorem supported_drop (hc : 10^12 ≤ Real.log c) (hcb : c ≤ b) (p : ℕ) :
    let L := strikeHeight (Real.log c)
    railArea ((pulseBank b).erase p) (fun S => railDrop L p S ^ 2) ≤ b ∧
    railBill ((pulseBank b).erase p) (railDrop L p)^2 ≤ (c:ℝ)^2 := by
  let L := strikeHeight (Real.log c)
  have hv : 0<c := by linarith [bank_onset hc]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hcb)
  have hi : ((pulseBank b).erase p).powerset ⊆ (pulseBank b).powerset :=
    powerset_mono.mpr (erase_subset ..)
  have hl (S : Finset ℕ) : railDrop L p S ≤ railTop L S := min_le_right ..
  have ha (S : Finset ℕ) (_ : S ∈ (pulseBank b).powerset) :
      0 ≤ railMass S * (railDrop L p S * combLength S) :=
    mul_nonneg (rail_mass_nonneg S) (mul_nonneg (rail_drop_pos ..) (Nat.cast_nonneg _))
  constructor
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun S _ _ =>
      mul_nonneg (rail_mass_nonneg S) (sq_nonneg (railDrop L p S)))) ?_
    exact rail_area_limit (hc.trans hlog) fun S => pow_le_pow_left₀ (rail_drop_pos ..)
      ((hl S).trans (((height_range (Real.log_natCast_nonneg c) S).2).trans hlog)) 2
  unfold railBill railArea
  refine pow_le_pow_left₀ (sum_nonneg fun S hh => ha _ (hi hh)) ?_ 2
  exact (sum_le_sum_of_subset_of_nonneg hi (fun S hh _ => ha S hh)).trans
    ((rail_area_mono (P:=pulseBank b) (f:=fun S => railDrop L p S * combLength S)
      (g:=fun S => railTop L S * combLength S)
      (fun S _ => mul_le_mul_of_nonneg_right (hl S) (Nat.cast_nonneg _))).trans
        (supported_bill hc hcb))

theorem supported_strike_cost (hc : 10^12 ≤ Real.log c) (hcb : c ≤ b)
    (hs : b ≤ c^2) (hab : A ≤ B) :
    let P := pulseBank b
    let L := strikeHeight (Real.log c)
    (∑ p ∈ P, ∑ x ∈ Ioc A B with p ∣ x, railRead P (railTop L) x ^ 2) ≤
      ((B:ℝ)-A)*(∑ p ∈ P, railArea (P.erase p) (fun S => railDrop L p S ^ 2)/p) +
        2*(b:ℝ)*(c:ℝ)^2 := by
  let P := pulseBank b
  let L := strikeHeight (Real.log c)
  have ht (p : ℕ) (hp : p ∈ P) :
      (∑ x ∈ Ioc A B with p ∣ x, railRead P (railTop L) x ^ 2) ≤
        ((B:ℝ)-A)*(railArea (P.erase p) (fun S => railDrop L p S ^ 2)/p) + 2*(c:ℝ)^2 := by
    apply (strike_square_clip hab (pulse_rails b) hp L).trans
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    obtain ⟨ha,he⟩ := supported_drop hc hcb p
    have hv : (b:ℝ) ≤ (c:ℝ)^2 := by exact_mod_cast hs
    dsimp only [L,P] at *
    linarith only [ha,he,hv]
  have he := sum_le_sum ht
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
  have hh : P.card ≤ b := (card_le_card (filter_subset _ _)).trans
    (by rw [Nat.card_Icc]; exact Nat.sub_le_iff_le_add.mpr (by linarith))
  exact he.trans (add_le_add_right (by
    have hm : (P.card:ℝ) ≤ b := by exact_mod_cast hh
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (c:ℝ))]) _)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
