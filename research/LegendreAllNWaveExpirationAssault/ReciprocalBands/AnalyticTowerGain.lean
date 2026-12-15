import AnalyticBankTower
import AnalyticTowerCharge
import AnalyticTowerWidth
import AnalyticSignedHead
import AnalyticNearPrice

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

noncomputable section
variable {b : ℕ}

theorem tower_price_bound (hb : 32 ≤ b) (hl : 2000 ≤ Real.log b) :
    towerPrice b ≤ 21/20 * Real.log b := by
  have he : ∑ p ∈ pulseBank b, Real.log p / p ≤ Real.log b + 3 := by
    have hu := (near_price_control (le_refl 1) (le_trans (by norm_num) hb)).2
    have hh : (Ioc 1 b).filter Nat.Prime = pulseBank b := by
      ext p
      simp only [pulseBank,mem_filter,mem_Ioc,mem_Icc,Nat.lt_iff_add_one_le]
    simpa only [nearPrice,one_mul,hh] using hu
  have ht : ∑ p ∈ pulseBank b, (if p ≤ 32 then (1:ℝ) else 0) ≤ 32 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hs : (pulseBank b).filter (· ≤ 32) ⊆ Icc 1 32 :=
      fun _ h => mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2.one_le,(mem_filter.mp h).2⟩
    have hh := card_le_card hs
    rw [Nat.card_Icc] at hh
    exact_mod_cast hh
  have hc : towerPrice b ≤ ∑ p ∈ pulseBank b, (33/32*(Real.log p / p) +
      if p ≤ 32 then (1:ℝ) else 0) := by
    apply sum_le_sum
    intro p hp
    have h1 : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have h2 := Real.log_natCast_nonneg p
    have hp0 : 0 < (p:ℝ)-1 := by linarith
    have hp1 : 0 < (p:ℝ) := by linarith
    by_cases h : p ≤ 32
    · rw [ite_eq_left h]
      exact ((div_le_one hp0).mpr (Real.log_le_sub_one_of_pos hp1)).trans
        (le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right h,add_zero]
    have ha : (33:ℝ) ≤ p := by exact_mod_cast (Nat.lt_of_not_ge h)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ha h2]
  rw [sum_add_distrib,←mul_sum] at hc
  linarith only [hc,he,ht,hl]

/-- A finite upper bound for the normalization using every prime-power rung,
    cut at the square of the bank endpoint. -/
theorem tower_gain (hb : 32 ≤ b) (hl : 2000 ≤ Real.log b) :
    headGain b ≤ 17/8 * Real.log b := by
  have h : 0 < b := Nat.zero_lt_of_lt hb
  have he := (tower_charge
    (Real.log_le_log (by positivity : 0 < (↑(b^2:ℕ):ℝ))
      (le_add_of_nonneg_right zero_le_one)) b).trans (tower_width _ _ (by positivity))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  have hp := mul_le_mul_of_nonneg_left (tower_price_bound hb hl) (gain_pos b).le
  have h0 : 0 < Real.log b := by linarith
  apply le_of_mul_le_mul_right _ h0
  linarith only [he,hp,h0,mul_le_mul_of_nonneg_right hl h0.le]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
