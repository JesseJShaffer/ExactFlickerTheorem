import AnalyticFirstStrike
import AnalyticSignedHead
import AnalyticTerminalBill
import AnalyticFactorialDescent
import ReciprocalColumnLimit
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

noncomputable section

variable {b L U : ℕ} {w : ℝ}

theorem gain_covers_harmonic (b : ℕ) : (harmonicQ b:ℝ) ≤ headGain b := by
  have hi : ∀ d ∈ Icc 1 b, d.primeFactors ∈ (pulseBank b).powerset := by
    intro d hd
    refine mem_powerset.mpr fun p hp => ?_
    have h := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le,
      (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hd).2⟩,h⟩
  have he : headGain b = ∏ p ∈ pulseBank b, (1+(((p-1:ℕ):ℝ))⁻¹) := by
    refine prod_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    have hh : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
    rw [Nat.cast_sub h.one_le,Nat.cast_one]
    field_simp
    ring
  rw [he,prod_one_add,harmonicQ,←sum_fiberwise_of_maps_to hi,Rat.cast_sum]
  refine sum_le_sum fun s hs => ?_
  have h := (radical_fiber_inv_sum_eq_inv_phi s
    (fun _ h => (mem_filter.mp (mem_powerset.mp hs h)).2) b).2
  rw [prod_inv_distrib]
  simpa only [phiProd,Rat.cast_inv,Rat.cast_div,Rat.cast_one,Rat.cast_prod,Rat.cast_natCast,one_div] using
    (Rat.cast_le (K := ℝ)).mpr h

theorem harmonic_unit (hb : 1 ≤ b) : (1:ℝ) ≤ (harmonicQ b:ℝ) := by
  have h := single_le_sum (f := fun d : ℕ => (1:ℚ)/d) (fun d _ => by positivity)
    (show 1 ∈ Icc 1 b from mem_Icc.mpr ⟨le_rfl,hb⟩)
  norm_num at h
  simpa only [harmonicQ,one_div,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr h

theorem harmonic_descent (hb : 1 ≤ b) : descentScale b ≤ 4*(harmonicQ b:ℝ) := by
  have he := Real.log_le_log (by exact_mod_cast hb : (0:ℝ)<b)
    (show (b:ℝ) ≤ b+1 by linarith)
  linarith only [(descent_range b).2.2,he,log_rung_below b,harmonic_unit hb]

theorem short_clip_upper (hb : 1 ≤ b) (hl : L ≤ U) (hw : (b:ℝ)^2 ≤ w)
    (hi : |(U:ℝ)-L-w| ≤ 1) : (cleanClip b L U:ℝ) * (harmonicQ b:ℝ) ≤ 6*w := by
  have hh := column_gram_limit hl (Nat.zero_lt_one) hb le_rfl
  have hx : (cleanClip b L U:ℝ) ≤
      (((U:ℝ)-L)*(harmonicQ b:ℝ)+4*(b:ℝ)^2)/(harmonicQ b:ℝ)^2 := by
    simpa only [one_dvd,true_and,Nat.div_one,cleanClip,clipBill,
      Rat.cast_natCast,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have h1 := harmonic_unit hb
  have h2 : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h3 : 1 ≤ w := (one_le_pow₀ h2).trans hw
  have hp := h1.trans' zero_lt_one.le
  have hp' := lt_of_lt_of_le zero_lt_one h1
  rw [le_div_iff₀ (by positivity)] at hx
  apply le_of_mul_le_mul_right _ hp'
  have hz : (U:ℝ)-L ≤ 2*w := by linarith only [h3,(abs_le.mp hi).2]
  linarith only [hx,mul_le_mul_of_nonneg_right hz hp,hw,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ w by linarith)]

theorem short_clip_error (hb : 1 ≤ b) (hl : L ≤ U) (hw : (b:ℝ)^2 ≤ w)
    (hi : |(U:ℝ)-L-w| ≤ 1) :
    |cutError b L U w| * descentScale b ≤ 24*w := by
  have h0 : 0 ≤ w := (sq_nonneg _).trans hw
  have hc := short_clip_upper hb hl hw hi
  have he : descentScale b ≤ 4*headGain b :=
    (harmonic_descent hb).trans (by gcongr; exact gain_covers_harmonic b)
  have hh := gain_pos b
  have hs := (descent_range b).1
  have hg : 0 ≤ descentScale b := by linarith
  have hm := mul_le_mul_of_nonneg_left he (div_nonneg h0 hh.le)
  rw [←mul_assoc, mul_right_comm _ 4, div_mul_cancel₀ _ hh.ne'] at hm
  rw [cutError,←abs_of_nonneg hg,←abs_mul,sub_mul,abs_le]
  have cc := mul_le_mul_of_nonneg_left (harmonic_descent hb)
    (Nat.cast_nonneg (cleanClip b L U) : 0 ≤ (cleanClip b L U:ℝ))
  exact ⟨by linarith only [hm,h0,show 0 ≤ (cleanClip b L U:ℝ) * descentScale b by positivity],
    by linarith only [cc,hc,show 0 ≤ w / headGain b * descentScale b by positivity]⟩

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
