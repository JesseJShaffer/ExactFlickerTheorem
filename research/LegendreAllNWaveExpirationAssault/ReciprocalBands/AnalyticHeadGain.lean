import AnalyticSignedHead
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

variable {a b : ℕ}

theorem gain_tick (b : ℕ) :
    headGain (b+1) = (if (b+1).Prime then (((b+1:ℕ):ℝ)/b) else 1)*headGain b := by
  have hw : b+1 ∉ pulseBank b := fun m =>
    (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp m).1).2
  unfold headGain
  rw [head_step]
  by_cases hp : (b+1).Prime
  · rw [ite_eq_left hp,ite_eq_left hp,prod_insert hw]
    simp
  rw [ite_eq_right hp,ite_eq_right hp,one_mul]

theorem gain_log_cost (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (headGain b) ≤ Real.log (headGain a) + recipPrimeSum a b +
      1/(a:ℝ) - 1/(b:ℝ) := by
  induction b,hab using Nat.le_induction with
  | base => simp [recipPrimeSum]
  | succ b hb ih =>
    have h : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by linarith)
    have hr : recipPrimeSum a (b+1) = recipPrimeSum a b +
        (if (b+1).Prime then 1/((b+1:ℕ):ℝ) else 0) := by
      simp only [recipPrimeSum,sum_filter,sum_Ioc_succ_top hb]
    rw [gain_tick b,hr]
    by_cases hp : (b+1).Prime
    · rw [ite_eq_left hp,ite_eq_left hp,Real.log_mul (by positivity) (gain_pos _).ne']
      push_cast
      have hc := Real.log_le_sub_one_of_pos (show 0 < ((b:ℝ)+1)/b by positivity)
      rw [show ((b:ℝ)+1)/b = 1 + 1/b by field_simp] at hc ⊢
      linarith
    rw [ite_eq_right hp,ite_eq_right hp,one_mul]
    push_cast
    linarith [one_div_le_one_div_of_le h (by linarith : (b:ℝ) ≤ b+1)]

theorem gain_base : headGain 32 = 86822723 / 13271040 := by
  have h : pulseBank 2 = {2} := by
    ext p
    simp only [pulseBank,mem_filter,mem_Icc,mem_singleton]
    exact ⟨fun ⟨⟨a,b⟩,_⟩ => le_antisymm b a, by rintro rfl; norm_num⟩
  have hg : headGain 2 = 2 := by norm_num [headGain,h]
  rw [gain_tick 31,gain_tick 30,gain_tick 29,gain_tick 28,gain_tick 27,gain_tick 26,
    gain_tick 25,gain_tick 24,gain_tick 23,gain_tick 22,gain_tick 21,gain_tick 20,
    gain_tick 19,gain_tick 18,gain_tick 17,gain_tick 16,gain_tick 15,gain_tick 14,
    gain_tick 13,gain_tick 12,gain_tick 11,gain_tick 10,gain_tick 9,gain_tick 8,
    gain_tick 7,gain_tick 6,gain_tick 5,gain_tick 4,gain_tick 3,gain_tick 2,hg]
  norm_num

theorem gain_log_limit (hb : 32 ≤ b) : headGain b ≤ 5*Real.log b := by
  have h0 := Real.log_pos (show (1:ℝ) < b by exact_mod_cast (show 1 < b by linarith))
  have hlog : Real.log 32 = 5*Real.log 2 :=
    by have hx := Real.log_pow (2:ℝ) (5:ℕ); norm_num at hx; exact hx
  have ht := log_two_atanh_threeTerm_sandwich.1
  have h1 : 69/20 ≤ Real.log 32 := by linarith
  have h2 : 3/Real.log 32 + 1/32 ≤ Real.log (13/5) := by
    have hm := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 13/10)
    have hw : Real.log (13/5) = Real.log 2 + Real.log (13/10) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at hm
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
      (by norm_num : (0:ℝ) < 69/20) h1,ht,hm,hw]
  have hr := (reciprocal_prime_sum_elementary_bounds (by norm_num : 2 ≤ 32) hb).2
  have hm := gain_log_cost (by norm_num : 2 ≤ 32) hb
  have hp : (0:ℝ) < Real.log 32 := by linarith
  norm_num only [Nat.cast_ofNat] at hr hm
  have hs : headGain b ≤ headGain 32 * ((Real.log b)/(Real.log 32)) * (13/5) := by
    apply (Real.log_le_log_iff (gain_pos b) (by have := gain_pos 32; positivity)).mp
    rw [Real.log_mul (by have := gain_pos 32; positivity) (by norm_num),
      Real.log_mul (gain_pos _).ne' (by positivity)]
    linarith only [hm,hr,h2,one_div_nonneg.mpr (Nat.cast_nonneg b : 0 ≤ (b:ℝ))]
  refine hs.trans ?_
  rw [gain_base]
  field_simp
  linarith only [h1]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
