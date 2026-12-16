import AnalyticSlopeSteps
import AnalyticRailWidth
import AnalyticStrikeFold
import AnalyticBeltGain
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

def dropCost (t : ℝ) (p : ℕ) := (min (Real.log p) t)^2 / p

theorem drop_head_round (hb : 2 ≤ b) (ht : 0 ≤ t) (hu : t ≤ Real.log b) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ b ∧ t ≤ Real.log a ∧ Real.log a ≤ t+1 := by
  let n := ⌊Real.exp t⌋₊+1
  have he := Real.one_le_exp ht
  have hn : 2 ≤ n := Nat.succ_le_succ ((Nat.le_floor_iff (Real.exp_pos t).le).mpr
    (by simpa using he))
  refine ⟨min n b,le_min hn hb,min_le_right ..,?_,?_⟩
  · rw [Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by linarith [le_min hn hb] : 0 < min n b)),
      Nat.cast_min]
    exact le_min (Nat.lt_floor_add_one (Real.exp t) |>.le.trans (by simp [n]))
      ((Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by linarith))).mp hu)
  have hp : (0:ℝ) < (min n b:ℕ) := Nat.cast_pos.mpr (by linarith [le_min hn hb])
  have ha : ((min n b:ℕ):ℝ) ≤ Real.exp t*2 := by
    refine (Nat.cast_le.mpr (min_le_left n b)).trans ?_
    unfold n
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (Real.exp_pos t).le]
  have hi := Real.log_le_log hp ha
  rw [Real.log_mul (Real.exp_pos t).ne' (by norm_num),Real.log_exp] at hi
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem drop_head_cost {a : ℕ} (ha : 2 ≤ a) (ht : 0 ≤ t)
    (hl : t ≤ Real.log a) (hh : Real.log a ≤ t+1)
    (hu : Real.log a ≤ X) (hx : 10^12 ≤ X) :
    (∑ p ∈ pulseBank a, dropCost t p) ≤ t^2/2+(X/500000+4)*t := by
  have ho : 1 ≤ a := by linarith
  have he := ramp_total (fun p => Real.log p/p) (k:=1) le_rfl ht hl ho
    (C:=X/500000) (fun m hm hi => by
      obtain ⟨h1,h2,h3⟩ := slope_inputs hx hu hm hi
      exact ⟨h1,h2.trans h3⟩)
  have hstep (p : ℕ) (_ : p ∈ pulseBank a) :
      dropCost t p + Real.log p/p * rampTail t p ^ 1 ≤ t*(Real.log p/p) := by
    rw [pow_one,dropCost,rampTail]
    rcases le_total (Real.log p) t with h|h
    · rw [min_eq_left h,max_eq_left (by linarith)]
      apply le_of_eq
      simp only [div_eq_mul_inv]
      ring
    rw [min_eq_right h,max_eq_right (by linarith),mul_zero,add_zero,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hg := sum_le_sum hstep
  rw [sum_add_distrib,←mul_sum] at hg
  simp only [pow_one] at hg
  have he' := (abs_le.mp he).1
  norm_num only [Nat.cast_one,one_add_one_eq_two,pow_one] at he'
  have ht' := mul_le_mul_of_nonneg_left ((railSlope_le ho).trans
    (by linarith : Real.log a + 3 ≤ t+4)) ht
  unfold railSlope at ht'
  linarith only [hg,ht',he']

theorem drop_full_cost (hx : 10^12 ≤ Real.log b) (ht : 0 ≤ t) (hu : t ≤ Real.log b) :
    (∑ p ∈ pulseBank b, dropCost t p) ≤
      t^2/2 + t^2 * Real.log (Real.log b/t) + (Real.log b/500000+7)*t := by
  have hb : 2 ≤ b := by linarith [bank_onset hx]
  obtain ⟨a,ha,hab,hl,hh⟩ := drop_head_round hb ht hu
  have h0 : (1:ℝ)<a := by exact_mod_cast ha
  have ha' := Real.log_pos h0
  have he : pulseBank b = pulseBank a ∪ ((Ioc a b).filter Nat.Prime) := by
    ext p
    simp only [pulseBank,mem_filter,mem_union,mem_Ioc,mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,hp⟩
      exact (le_or_gt p a).imp (fun h => ⟨⟨h1,h⟩,hp⟩) (fun h => ⟨⟨h,h2⟩,hp⟩)
    rintro (⟨⟨h1,h2⟩,hp⟩|⟨⟨h1,h2⟩,hp⟩)
    · exact ⟨⟨h1,h2.trans hab⟩,hp⟩
    exact ⟨⟨hp.two_le,h2⟩,hp⟩
  have hd : Disjoint (pulseBank a) ((Ioc a b).filter Nat.Prime) :=
    disjoint_left.mpr fun p hp hp' =>
      (mem_Ioc.mp (mem_filter.mp hp').1).1.not_ge (mem_Icc.mp (mem_filter.mp hp).1).2
  have ht' : (∑ p ∈ (Ioc a b).filter Nat.Prime, dropCost t p) = t^2 * recipPrimeSum a b := by
    rw [recipPrimeSum,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have h := Real.log_le_log (by linarith : 0 < (a:ℝ))
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
    rw [dropCost,min_eq_right (hl.trans h),←mul_div_assoc,mul_one]
  rw [he,sum_union hd,ht']
  have hm := drop_head_cost ha ht hl hh (Real.log_le_log (by linarith) (Nat.cast_le.mpr hab)) hx
  rcases ht.eq_or_lt with he'|hp
  · subst t
    simpa using hm
  have hlog := Real.log_le_log (div_pos (show 0 < Real.log b by linarith) ha')
    (div_le_div_of_nonneg_left (by linarith) hp hl)
  have h1 := (reciprocal_prime_sum_elementary_bounds ha hab).2.trans
    (add_le_add hlog (div_le_div_of_nonneg_left (by norm_num) hp hl))
  have hf := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
  rw [mul_add,show t^2*(3/t)=3*t by field_simp] at hf
  linarith only [hm,hf]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
