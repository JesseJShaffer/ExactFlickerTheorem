import AnalyticClipSupports
import AnalyticRailGram
import AnalyticRailBand
import AnalyticRailWidth
import AnalyticBeltGain
import AnalyticBeltReturn
import AnalyticSignedHead
import AnalyticHeadGain
import SupportCombs
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
open CubicRSCTrapezoidGrammar
variable {P S : Finset ℕ} {b : ℕ}

theorem log_height_cut {X : ℝ} (hx : 10^12 ≤ X) :
    Real.exp (strikeHeight X) * X^5 ≤ Real.exp X := by
  have h : 0 < X := by linarith
  have hh := Real.log_le_sub_one_of_pos (show 0 < X/10^10 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hh
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_exp]
  norm_num at hh ⊢
  unfold strikeHeight
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]

theorem rail_length_bound (hs : S ∈ (pulseBank b).powerset) :
    (combLength S:ℝ) ≤ Real.exp (railLog S) * headGain b := by
  have hr := rail_sub (pulse_rails _) hs
  have he : (∏ p ∈ S, ((p:ℝ)+1)) ≤ ∏ p ∈ S, (p:ℝ)*(1+(((p-1:ℕ):ℝ))⁻¹) := by
    have hpair (p : ℕ) (hp : p ∈ S) : (p:ℝ)+1 ≤ p*(1+(((p-1:ℕ):ℝ))⁻¹) := by
      have ht : (1:ℝ) < p := by exact_mod_cast (hr p hp).one_lt
      have hh : (0:ℝ) < p-1 := by linarith
      rw [Nat.cast_sub (hr p hp).one_le,Nat.cast_one]
      field_simp
      linarith
    suffices hm : ∀ U ⊆ S, (∏ p ∈ U, ((p:ℝ)+1)) ≤
        ∏ p ∈ U, (p:ℝ)*(1+(((p-1:ℕ):ℝ))⁻¹) from hm S (Subset.refl S)
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U hp ih =>
      intro hu
      rw [prod_insert hp,prod_insert hp]
      apply mul_le_mul (hpair _ (hu (mem_insert_self ..))) (ih ((subset_insert ..).trans hu))
        (prod_nonneg fun _ _ => by positivity) (by positivity)
  have hm : (∏ p ∈ S, (1+(((p-1:ℕ):ℝ))⁻¹)) ≤ headGain b := by
    rw [prod_one_add,←mass_all]
    have hi : S.powerset ⊆ (pulseBank b).powerset := powerset_mono.mpr (mem_powerset.mp hs)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => rail_mass_nonneg _))
    exact le_of_eq (sum_congr rfl fun _ _ => by
      simp only [railMass,combLoad,Nat.cast_prod,prod_inv_distrib])
  have hl : 0 < (∏ p ∈ S, (p:ℝ)) := prod_pos fun p hp => Nat.cast_pos.mpr (hr p hp).pos
  rw [prod_mul_distrib] at he
  rw [combLength,Nat.cast_prod,←rail_support_log hr,Nat.cast_prod,Real.exp_log hl]
  push_cast
  exact he.trans (mul_le_mul_of_nonneg_left hm hl.le)

theorem active_price (hx : 10^12 ≤ Real.log b) (hs : S ∈ (pulseBank b).powerset) :
    railTop (strikeHeight (Real.log b)) S * combLength S ≤
      Real.log b * (Real.exp (strikeHeight (Real.log b)) * headGain b) := by
  have hh := gain_pos b
  obtain ⟨h0,h1⟩ := height_range (Real.log_natCast_nonneg b) S
  by_cases h : railLog S ≤ strikeHeight (Real.log b)
  · exact mul_le_mul h1 ((rail_length_bound hs).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr h) hh.le)) (by positivity) (by linarith)
  rw [railTop,max_eq_right (by linarith),zero_mul]
  exact mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hh.le)

theorem rail_bill_upper (hx : 10^12 ≤ Real.log b) :
    railBill (pulseBank b) (railTop (strikeHeight (Real.log b))) ≤ b := by
  let X := Real.log b
  have he := sum_le_sum (s:=(pulseBank b).powerset) fun S hs =>
    mul_le_mul_of_nonneg_left (active_price hx hs) (rail_mass_nonneg S)
  rw [←sum_mul,mass_all] at he
  have h1 : 0 < b := by linarith [bank_onset hx]
  have h2 := gain_log_limit (bank_onset hx)
  have hg := gain_pos b
  have h0 : 0 < X := by unfold X; linarith
  have ht : headGain b * (X * (Real.exp (strikeHeight X) * headGain b)) ≤
      Real.exp (strikeHeight X)*X^5 := by
    have hv : (headGain b)^2 ≤ (5*X)^2 := pow_le_pow_left₀ hg.le h2 _
    have hu : (5*X)^2 ≤ X^4 := by
      rw [show X^4 = (X^2)^2 by ring]
      apply pow_le_pow_left₀ (by positivity)
      unfold X
      nlinarith
    linarith only [mul_le_mul_of_nonneg_left (hv.trans hu)
      (show 0 ≤ Real.exp (strikeHeight X) * X by positivity)]
  have hm := log_height_cut hx
  rw [Real.exp_log (by positivity : (0:ℝ) < b)] at hm
  exact he.trans (ht.trans hm)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
