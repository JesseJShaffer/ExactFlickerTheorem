import ContactScale
import ContactStackScale
import CrossingRulerThreshold
import ReciprocalPhaseDepth
import AnalyticPhaseRays
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
variable {N k : ℕ}

theorem stack_strip_log (h : stackFits N k) :
    40 ≤ Real.log (stackWidth N k) ∧
      128 * k * Real.log (stackWidth N k) ≤ Real.log (phaseFactor N) := by
  obtain ⟨ha,hb⟩ := stack_index_room h
  have he : 64 ≤ stackIndex N k := by linarith only [ha,Nat.zero_le (k^2)]
  have hg : (64:ℝ) ≤ stackIndex N k := by exact_mod_cast he
  have hu : (128:ℝ) * k * stackIndex N k ≤ ((Nat.log 2 N / 2840 : ℕ):ℝ) := by
    exact_mod_cast hb
  rw [stackWidth,phaseFactor,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  obtain ⟨hl,_⟩ := log_two_atanh_threeTerm_sandwich
  have h0 : 0 ≤ Real.log 2 := by linarith only [hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hg h0,hl]
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hu h0

theorem stack_strip_mass (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    35000 * (k:ℝ) * recipPrimeSum (stackCut N k) (contactTop N) ≤ 1 := by
  let K := stackCut N k
  let H := stackWidth N k
  let Y := contactTop N
  obtain ⟨he,hs,_⟩ := stack_cut_exact h
  have hf := (phase_bank_size hl).1
  have hb : phaseFactor N ≤ K := (Nat.le_self_pow
    (by norm_num : (3:ℕ) ≠ 0) _).trans hs
  have hk : 2 ≤ K := (le_trans (by norm_num) hf).trans hb
  have hh : 0 < H := Nat.two_pow_pos _
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hH : 0 < (H:ℝ) := by exact_mod_cast hh
  have hy : K ≤ Y := (Nat.le_mul_of_pos_right K (Nat.pow_pos hh)).trans he.le
  have ht := congrArg (Nat.cast (R:=ℝ)) he
  rw [Nat.cast_mul,Nat.cast_pow] at ht
  have he' : Real.log Y = Real.log K + 4 * Real.log H := by
    change (K:ℝ) * (H:ℝ)^4 = Y at ht
    rw [←ht,Real.log_mul hk'.ne' (by positivity),Real.log_pow,Nat.cast_ofNat]
  have hy' : Real.log Y = 1260 * Real.log (phaseFactor N) := by
    rw [show Y = contactTop N from rfl,contactTop,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  obtain ⟨ha,hb'⟩ := stack_strip_log h
  have hu : (1:ℝ) ≤ k := by exact_mod_cast h.1
  have hv := mul_le_mul_of_nonneg_right hu (Real.log_natCast_nonneg H)
  have h0 : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  have h1 : 0 < Real.log Y := by linarith only [h0,he',ha]
  have hr := (reciprocal_prime_sum_elementary_bounds hk hy).2.trans
    (add_le_add_left (Real.log_le_sub_one_of_pos (div_pos h1 h0)) _)
  apply le_trans (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 35000 * (k:ℝ)))
  rw [sub_add_eq_add_sub,←add_div]
  field_simp
  change 40 ≤ Real.log H at ha
  change 128 * (k:ℝ) * Real.log H ≤ Real.log (phaseFactor N) at hb'
  linarith only [hb',hv,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) k),
    congrArg ((k:ℝ) * ·) he',he',hy',Nat.cast_nonneg (α:=ℝ) k]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
