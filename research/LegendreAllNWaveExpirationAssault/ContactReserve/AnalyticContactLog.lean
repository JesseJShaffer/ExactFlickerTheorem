import ContactScale
import LagScale
import AnalyticPhaseRays
import ReciprocalPhaseDepth
import CrossingRulerThreshold
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

variable {N : ℕ}

theorem contact_log_scale (hl : 4000000000 ≤ Nat.log 2 N) :
    4000 * Real.log (phaseFactor N) ≤ lagScale N ∧
      (lagScale N:ℝ) ≤ 4200 * Real.log (phaseFactor N) := by
  let j := Nat.log 2 N/2840
  have hu := Nat.lt_mul_div_succ (Nat.log 2 N) (by norm_num : 0 < 2840)
  have hd : 2840*j ≤ Nat.log 2 N := Nat.mul_div_le _ _
  have hu' : (Nat.log 2 N:ℝ) < 2840*((j:ℝ)+1) := by exact_mod_cast hu
  have hd' : 2840*(j:ℝ) ≤ (Nat.log 2 N:ℝ) := by exact_mod_cast hd
  have hl' : (4000000000:ℝ) ≤ Nat.log 2 N := by exact_mod_cast hl
  have hh := log_two_atanh_threeTerm_sandwich
  have ha := mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg (α:=ℝ) j)
  have hb := mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg (α:=ℝ) j)
  rw [lagScale,phaseFactor,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_ofNat]
  change 4000 * ((j:ℝ) * Real.log 2) ≤ (Nat.log 2 N:ℝ)+2 ∧
    (Nat.log 2 N:ℝ)+2 ≤ 4200 * ((j:ℝ) * Real.log 2)
  constructor <;> linarith only [hu',hd',hl',ha,hb]

theorem contact_top_mass (hl : 4000000000 ≤ Nat.log 2 N) :
    recipPrimeSum (contactTop N) N ≤ 814/1000 := by
  obtain ⟨hf,hlog⟩ := phase_bank_size hl
  have hn := contact_top_le hl
  have ht := (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) _).trans (contact_order hl).1
  have hw := hf.trans ht
  have hh := Nat.zero_lt_of_lt hw
  have h1 := hh.trans_le hn
  have he := (Nat.cast_lt (α:=ℝ)).mpr (contact_order hl).2.2
  rw [Nat.cast_pow] at he
  have ha := Real.log_le_log (show 0 < (N:ℝ) by positivity) he.le
  rw [Real.log_pow] at ha
  have hb : Real.log (contactTop N) = 1260 * Real.log (phaseFactor N) := by
    rw [contactTop,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have hw' : 2520000 ≤ Real.log (contactTop N) := by linarith only [hb,hlog]
  have h0 : 0 < Real.log (contactTop N) := by linarith only [hw']
  have ht' : 0 < Real.log N := h0.trans_le (Real.log_le_log (by exact_mod_cast hh) (by exact_mod_cast hn))
  have hr : Real.log N / Real.log (contactTop N) ≤ 2841/1260 := by
    rw [div_le_iff₀ h0]
    norm_num at ha
    linarith only [hb,ha]
  have hc := Real.log_le_log (div_pos ht' h0) hr
  have hs := (log_atanh_threeTerm_sandwich (by norm_num : (1:ℝ) ≤ 2841/1260)).2
  have hv : 3 / Real.log (contactTop N) ≤ 1/800000 := by
    rw [div_le_iff₀ h0]
    linarith only [hw']
  refine (reciprocal_prime_sum_elementary_bounds (le_trans (by norm_num) hw) hn).2.trans ?_
  linarith only [hc,hs,hv]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
