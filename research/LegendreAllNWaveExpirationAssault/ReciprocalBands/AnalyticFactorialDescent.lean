import AnalyticSignedHead
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

/-- Includes every prime-power rung in the factorial valuation. -/
def descentScale (b : ℕ) : ℝ := 1 + recipPrimePowerMass b

theorem descent_range (b : ℕ) :
    1 ≤ descentScale b ∧ Real.log b ≤ descentScale b ∧ descentScale b ≤ Real.log b + 3 := by
  cases b with
  | zero => norm_num [descentScale,recipPrimePowerMass]
  | succ b =>
    have h : 0 ≤ recipPrimePowerMass (b+1) := by
      refine sum_nonneg fun d _ => div_nonneg ?_ (by positivity)
      unfold mangoldtReal
      split
      · rename_i h
        exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime h.ne_one).one_le)
      exact le_rfl
    have ha := reciprocal_primePower_log_sandwich (Nat.succ_pos b)
    unfold descentScale
    exact ⟨by linarith,by linarith [ha.1],by linarith [ha.2]⟩

theorem descent_price {p : ℕ} (hp : p.Prime) : descentScale (p-1) ≤ 4*Real.log p := by
  rcases eq_or_lt_of_le hp.two_le with h|h
  · subst p
    have he : descentScale 1 = 1 := by
      simp [descentScale,recipPrimePowerMass,mangoldtReal]
    norm_num
    linarith only [he,log_two_atanh_threeTerm_sandwich.1]
  have hx : (3:ℝ) ≤ p := by exact_mod_cast h
  have hl : 1 ≤ Real.log p := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)
    have h2 : Real.log 3 = Real.log 2 + Real.log (3/2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    norm_num at h1
    linarith only [h1,h2,Real.log_le_log (by norm_num) hx,
      log_two_atanh_threeTerm_sandwich.1]
  have hi := Real.log_le_log (by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt) : 0 < ((p-1:ℕ):ℝ))
    (show ((p-1:ℕ):ℝ) ≤ p by exact_mod_cast Nat.sub_le p 1)
  linarith only [hl,hi,(descent_range (p-1)).2.2]

theorem descent_step (b : ℕ) :
    descentScale b + mangoldtReal (b+1)/((b+1:ℕ):ℝ) = descentScale (b+1) := by
  unfold descentScale recipPrimePowerMass
  rw [sum_Icc_succ_top (Nat.succ_pos b),add_assoc]

theorem descent_step_cost {b : ℕ} (hp : (b+1).Prime) :
    2*(descentScale b)^8/((b+1:ℕ):ℝ) + (descentScale b)^8 ≤ (descentScale (b+1))^8 := by
  have h := descent_step b
  rw [mangoldtReal,ite_eq_left hp.isPrimePow,hp.minFac_eq] at h
  have h0 := (descent_range b).1
  have hd : 0 ≤ descentScale b := by linarith
  have hc := descent_price hp
  rw [Nat.add_sub_cancel] at hc
  have hx := Real.log_nonneg (show (1:ℝ) ≤ ((b+1:ℕ):ℝ) by exact_mod_cast hp.one_le)
  let a := Real.log ((b+1:ℕ):ℝ) / ((b+1:ℕ):ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : 2*(descentScale b)^8/((b+1:ℕ):ℝ) ≤ 8*(descentScale b)^7*a := by
    unfold a
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg hd 7)]
  rw [← h]
  change _ ≤ (descentScale b+a)^8
  refine (add_le_add_left hm _).trans ?_
  ring_nf
  linarith only [show 0 ≤ a^8 + 8*descentScale b*a^7 + 28*(descentScale b)^2*a^6 +
      56*(descentScale b)^3*a^5 + 70*(descentScale b)^4*a^4 +
      56*(descentScale b)^5*a^3 + 28*(descentScale b)^6*a^2 by positivity]

/-- Price *all* first-owner descendants, using the same cofactor scale that
    is passed to each child. The sum takes at most half the parent's weight. -/
theorem factorial_descent (b : ℕ) :
    ∑ p ∈ pulseBank b, (descentScale (p-1))^8 / (p:ℝ) ≤ (descentScale b)^8 / 2 := by
  induction b with
  | zero => simp [pulseBank]; positivity
  | succ b ih =>
    have hw : b+1 ∉ pulseBank b := fun h =>
      (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
    rw [head_step]
    by_cases hp : (b+1).Prime
    · rw [ite_eq_left hp,sum_insert hw,Nat.add_sub_cancel]
      have hh := descent_step_cost hp
      rw [mul_div_assoc] at hh
      linarith only [hh,ih]
    rw [ite_eq_right hp]
    have hh : 0 ≤ mangoldtReal (b+1) := by
      unfold mangoldtReal
      split
      · rename_i h
        exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime h.ne_one).one_le)
      exact le_rfl
    have h0 := (descent_range b).1
    refine ih.trans ?_
    rw [←descent_step]
    have hd : 0 ≤ descentScale b := by linarith
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd
      (le_add_of_nonneg_right (by positivity)) _) (by norm_num)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
