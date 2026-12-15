import LagScale
import CrossingRulerThreshold
import ReciprocalBankScale
import AnalyticNearPrice
import AnalyticShortWindow
import AnalyticBandReserve
import AnalyticTerminalPower
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

variable {N D : ℕ}

theorem lag_log_range (hn : 1 ≤ N) :
    (2:ℝ)/3 * Nat.log 2 N ≤ Real.log N ∧ Real.log N ≤ (Nat.log 2 N:ℝ)+1 := by
  have h1 := Real.log_le_log (by positivity : (0:ℝ)<2^Nat.log 2 N)
    (show (2:ℝ)^Nat.log 2 N ≤ N by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn))
  have h2 := Real.log_le_log (show 0 < (N:ℝ) by exact_mod_cast hn)
    (show (N:ℝ) ≤ (2:ℝ)^(Nat.log 2 N+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le)
  rw [Real.log_pow] at h1 h2
  rw [Nat.cast_add,Nat.cast_one] at h2
  obtain ⟨lo,hi⟩ := log_two_atanh_threeTerm_sandwich
  have ht := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)
  constructor
  · linarith only [h1,ht,mul_le_mul_of_nonneg_left lo ht]
  linarith only [h2,ht,hi,mul_le_mul_of_nonneg_left hi ht]

theorem lag_harmonic_range (hl : 568000 ≤ Nat.log 2 N) :
    let H : ℝ := harmonicQ (phaseFactor N).sqrt
    1 ≤ H ∧ (lagScale N:ℝ) ≤ 10000 * H ∧
    (lagScale N:ℝ) ≤ 2*Real.log N ∧ Real.log N ≤ lagScale N := by
  intro H
  have hn : 1 ≤ N := (shifted_strip_room hl).1.trans (shifted_strip_room hl).2.1
  let k := Nat.log 2 N / 2840
  have hk : 200 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2840)).mpr hl
  have hf : 32 ≤ phaseFactor N :=
    Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 5 ≤ k by linarith)
  have hh : Real.log (phaseFactor N) ≤ 2*H := harmonic_half_scale hf le_rfl
  have hw : Real.log (phaseFactor N) = k*Real.log 2 := by
    rw [phaseFactor,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hb : (lagScale N:ℝ) ≤ 2840*((k:ℝ)+1)+2 := by
    exact_mod_cast Nat.add_le_add_right (Nat.lt_mul_div_succ (Nat.log 2 N)
      (by norm_num : 0 < 2840)).le 2
  have hm := mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1
    (Nat.cast_nonneg (α:=ℝ) k)
  have hkc : (200:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by linarith only [hh,hw,hm,hkc],by linarith only [hh,hw,hb,hm,hkc],?_⟩
  have ht : (568000:ℝ) ≤ Nat.log 2 N := by exact_mod_cast hl
  rw [lagScale,Nat.cast_add,Nat.cast_ofNat]
  obtain ⟨h1,h2⟩ := lag_log_range hn
  constructor <;> linarith only [ht,h1,h2]

theorem lag_price (hl : 568000 ≤ Nat.log 2 N) (hd : 1 ≤ D) (hf : D ≤ phaseFactor N ^ 3) :
    shortStart N ≤ N/D ∧ 0 ≤ internalPrice N (N/D) ∧
      internalPrice N (N/D) ≤ (Nat.log 2 D:ℝ) + 5 := by
  have hn : D ≤ N := hf.trans ((Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt (short_scale_room hl).1) (by norm_num : 3 ≤ 9)).trans
    (short_scale_room hl).2.1)
  obtain ⟨ha,hm⟩ := lag_div_room hd hn
  have hs : priceBand (N/D) N ⊆ priceBand (N/D) (N/D*(2*D)) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Ioc_subset_Ioc le_rfl hm hi,hp⟩
  refine ⟨Nat.div_le_div_left hf hd, sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (by positivity),?_⟩
  have ht : internalPrice N (N/D) ≤ nearPrice (N/D) (2*D) :=
    sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (by positivity))
  refine (ht.trans (near_price_control ha (by positivity : 0 < 2*D)).2).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  linarith only [(lag_log_range hd).2,log_two_atanh_threeTerm_sandwich.2]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
