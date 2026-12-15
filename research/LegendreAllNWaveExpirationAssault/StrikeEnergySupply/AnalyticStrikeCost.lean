import AnalyticClipSupports
import AnalyticStrikeFold
import AnalyticRailGram
import AnalyticStrikeClip
import AnalyticRailPrice
import AnalyticRailWidth
import AnalyticBeltGain
import AnalyticBeltReturn
import AnalyticHeadGain
import AnalyticRailBand
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {A B b p : ℕ}

theorem rail_area_limit (hx : 10^12 ≤ Real.log b) {f : Finset ℕ → ℝ}
    (hf : ∀ S, f S ≤ (Real.log b)^2) :
    railArea (pulseBank b) f ≤ b := by
  let X := Real.log b
  have h0 : 0 ≤ X := Real.log_natCast_nonneg _
  have hb : 0 < b := by linarith [bank_onset hx]
  have hu := (rail_area_mono (P:=pulseBank b) (f:=f) (g:=fun _ => X^2) fun S _ => hf S)
  unfold railArea at hu
  rw [←sum_mul,mass_all] at hu
  have he := log_height_cut hx
  rw [Real.exp_log (Nat.cast_pos.mpr hb)] at he
  have h1 : 1 ≤ Real.exp (strikeHeight X) := Real.one_le_exp (by unfold strikeHeight; positivity)
  have hx' : 5*X ≤ X^3 := by
    have : 5 ≤ X^2 := by unfold X; nlinarith
    linarith only [mul_le_mul_of_nonneg_right this h0]
  refine hu.trans (le_trans ?_ he)
  have hh := mul_le_mul_of_nonneg_right ((gain_log_limit (bank_onset hx)).trans hx') (sq_nonneg X)
  change _ ≤ Real.exp (strikeHeight X) * X^5
  linarith only [hh,mul_le_mul_of_nonneg_right h1 (show 0 ≤ X^5 by positivity)]

theorem strike_cost (hx : 10^12 ≤ Real.log b) :
    let L := strikeHeight (Real.log b)
    railArea ((pulseBank b).erase p) (fun S => railDrop L p S ^ 2) ≤ b ∧
    railBill ((pulseBank b).erase p) (railDrop L p)^2 ≤ (b:ℝ)^2 := by
  let L := strikeHeight (Real.log b)
  have hi : ((pulseBank b).erase p).powerset ⊆ (pulseBank b).powerset :=
    powerset_mono.mpr (erase_subset ..)
  have hl (S : Finset ℕ) : railDrop L p S ≤ railTop L S := min_le_right ..
  have ha (S : Finset ℕ) : 0 ≤ railMass S * (railDrop L p S * combLength S) :=
    mul_nonneg (rail_mass_nonneg S) (mul_nonneg (rail_drop_pos ..) (Nat.cast_nonneg _))
  constructor
  · refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun S _ _ =>
      mul_nonneg (rail_mass_nonneg S) (sq_nonneg (railDrop L p S)))) ?_
    exact rail_area_limit hx fun S => pow_le_pow_left₀ (rail_drop_pos ..)
      ((hl S).trans (height_range (Real.log_natCast_nonneg b) S).2) 2
  unfold railBill railArea
  apply pow_le_pow_left₀ (sum_nonneg fun S _ => ha S)
  exact (sum_le_sum_of_subset_of_nonneg hi (fun S _ _ => ha S)).trans
    ((rail_area_mono (P:=pulseBank b) (f:=fun S => railDrop L p S * combLength S)
      (g:=fun S => railTop L S * combLength S)
      (fun S _ => mul_le_mul_of_nonneg_right (hl S) (Nat.cast_nonneg _))).trans (rail_bill_upper hx))

theorem bank_strike_cost (hx : 10^12 ≤ Real.log b) (hab : A ≤ B) :
    let P := pulseBank b
    let L := strikeHeight (Real.log b)
    (∑ p ∈ P, ∑ x ∈ Ioc A B with p ∣ x, railRead P (railTop L) x ^ 2) ≤
      ((B:ℝ)-A)*(∑ p ∈ P, railArea (P.erase p) (fun S => railDrop L p S ^ 2)/p) + 2*(b:ℝ)^3 := by
  let P := pulseBank b
  let L := strikeHeight (Real.log b)
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by linarith [bank_onset hx])
  have ht (p : ℕ) (hp : p ∈ P) :
      (∑ x ∈ Ioc A B with p ∣ x, railRead P (railTop L) x ^ 2) ≤
        ((B:ℝ)-A)*(railArea (P.erase p) (fun S => railDrop L p S ^ 2)/p) + 2*(b:ℝ)^2 := by
    apply (strike_square_clip hab (pulse_rails b) hp L).trans
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    obtain ⟨ha,hb'⟩ := strike_cost (p:=p) hx
    dsimp only [L,P] at *
    nlinarith only [ha,hb',hb]
  have he := sum_le_sum ht
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
  have hc : P.card ≤ b := (card_le_card (filter_subset _ _)).trans
    (by rw [Nat.card_Icc]; exact Nat.sub_le_iff_le_add.mpr (by linarith))
  exact he.trans (add_le_add_right (by
    have hc' : (P.card:ℝ) ≤ b := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg (b:ℝ))]) _)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
