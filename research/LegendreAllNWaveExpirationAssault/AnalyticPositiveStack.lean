import AnalyticPositiveStep
import AnalyticColumnScale
import AnalyticClockBand
import AnalyticLayerDensity
import BandSchedule
import LayeredBank
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


theorem stack_seed_room (d i : ℕ) :
    layerWeight i * (3*d) ≤ d*2^layerRoom i := by
  rw [show layerWeight i * (3*d) = d*(layerWeight i*3) by ring]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ (by norm_num : 3 ≤ 2^2)).trans ?_
  rw [layerWeight,←pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  unfold layerRoom
  linarith

/-- Ruler promotion with a moving strike d. The support constraint pays for
every subcolumn used by the incidence sums. -/
theorem weighted_stack {A : (ℕ → ℤ) →+ ℝ} {T B : ℝ} {F i a d : ℕ}
    (ht : 0 ≤ T) (htb : T ≤ B) (hf : 1 ≤ F)
    (ha : ∀ f g : ℕ → ℤ, (∀ j, 1 ≤ j → |f j| ≤ g j) → |A f| ≤ A g)
    (hbase : ∀ v : ℕ, 1 ≤ v → 2*v ≤ F → v.Coprime (primorialUpTo 2) →
      |v*A (waveGate 2 v)-unitShare 2*T| ≤ 3*v*B/F)
    (hd : 1 ≤ d) (hc : d.Coprime (primorialUpTo (2^(2^a))))
    (hr : d*(2^(2^a))^layerRoom i ≤ F) :
    |d*A (waveGate (2^(2^a)) d)-unitShare (2^(2^a))*T| ≤ columnSlack (2^a) i B := by
  have hb0 := ht.trans htb
  induction a generalizing i d with
  | zero =>
    rw [pow_zero,pow_one] at hc hr ⊢
    have hh := (stack_seed_room d i).trans hr
    have hm : 2*d ≤ F := by
      have hw := Nat.mul_le_mul_right (3*d) (layer_weight_pos i)
      linarith only [hh,hw,Nat.zero_le d]
    apply le_trans (hbase d hd hm hc)
    have h : (0:ℝ) < layerWeight i := by exact_mod_cast layer_weight_pos i
    rw [columnSlack,Nat.cast_one,one_mul,div_le_div_iff₀
      (by exact_mod_cast hf : (0:ℝ)<F) h]
    have hh' : (layerWeight i:ℝ)*(3*d) ≤ F := by exact_mod_cast hh
    linarith only [mul_le_mul_of_nonneg_right hh' hb0]
  | succ a ih =>
    let b := 2^a
    have hb : 1 ≤ b := Nat.one_le_pow _ _ (by norm_num)
    have hh : 2^(a+1) = b+b := by rw [pow_succ,mul_two]
    rw [hh] at hc hr ⊢
    have hy := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_add_right b b)
    apply positive_column_scale hb hb0
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htb (unit_share_bounds b).1) (by norm_num))) (by norm_num)))
    apply positive_geode_step ha hd hy hc (clock_square_band hb)
      (by unfold columnSlack;positivity) (mul_nonneg (unit_share_bounds b).1 ht)
    intro k hk S hs
    have hsub := (mem_powersetCard.mp hs).1
    exact ih (Nat.mul_pos hd (band_product_bounds hsub).1)
      (band_product_coprime hsub hy hc).2 (room_subproduct hk hr hs)

theorem positive_stack {A : (ℕ → ℤ) →+ ℝ} {T i a d : ℕ}
    (ha : ∀ f g : ℕ → ℤ, (∀ j, 1 ≤ j → |f j| ≤ g j) → |A f| ≤ A g)
    (hbase : ∀ v : ℕ, 1 ≤ v → v.Coprime (primorialUpTo 2) →
      |v*A (waveGate 2 v)-unitShare 2*T| ≤ 3*v)
    (hd : 1 ≤ d) (hc : d.Coprime (primorialUpTo (2^(2^a))))
    (hr : d*(2^(2^a))^layerRoom i ≤ T) :
    |d*A (waveGate (2^(2^a)) d)-unitShare (2^(2^a))*T| ≤ columnSlack (2^a) i T := by
  have h : 0 < T := lt_of_lt_of_le (by positivity) hr
  apply weighted_stack (Nat.cast_nonneg T) le_rfl h ha _ hd hc hr
  intro v hv _ hc'
  rw [mul_div_cancel_right₀ _ (by positivity : (T:ℝ) ≠ 0)]
  exact hbase v hv hc'

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
