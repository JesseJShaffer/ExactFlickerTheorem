import AnalyticReturnScale
import AnalyticRulerPhase
import AnalyticClippedAxis
import StrikeQuotientRows
import ExactSpecies.SignedRSC_CarrierBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open ExactSpecies.SignedRSC_CarrierBridge

theorem short_strike_saving {A U D R V L d : ℕ} {Z : ℝ}
    (h : axisRoom A U D R V) (he : D=R^4) (ha : A ≤ L) (hu : L ≤ U)
    (hd : d ∈ Icc 1 D) (hz : (A:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*A^2) :
    (D:ℝ)*‖∑ p ∈ powerStrikeInterval L U d, wavePhase (-Z/p)‖ ≤ (A:ℝ)/d := by
  obtain ⟨hR,hV,hv,_,hc,hs,hg⟩ := h
  rw [←he] at hv hs
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hd1 := (mem_Icc.mp hd).2
  have hD : 0 < D := hd0.trans_le hd1
  have hd2 : d ≤ U.sqrt := Nat.le_sqrt.mpr (by
    rw [←sq]
    exact (Nat.pow_le_pow_left hd1 _).trans ((Nat.pow_le_pow_right hD
      (by norm_num : 2 ≤ 4)).trans (hc.trans (ha.trans hu))))
  let B := L/d+1
  let n := U/d-L/d
  have hp : (0:ℝ) < d := by exact_mod_cast hd0
  have hq : (0:ℝ) < D := by exact_mod_cast hD
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have h2 : (d:ℝ) ≤ D := by exact_mod_cast hd1
  have h3 : 10^12*(D:ℝ)^19 ≤ (A:ℝ)/d := by
    rw [le_div_iff₀ hp]
    exact_mod_cast (Nat.mul_le_mul_left _ hd2).trans hs
  have h4 : (A:ℝ)/d ≤ 2*B := by
    have hh : A ≤ B*d := ha.trans ((Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self _)).le
    rw [div_le_iff₀ hp]
    exact_mod_cast hh.trans (Nat.mul_le_mul_right d (by linarith : B ≤ 2*B))
  have h5 : (B:ℝ)+n ≤ D*((A:ℝ)/d) := by
    rw [←mul_div_assoc,le_div_iff₀ hp]
    have hh : B+n=U/d+1 := by
      unfold B n
      linarith only [Nat.sub_add_cancel (Nat.div_le_div_right (c:=d) hu)]
    have ht : (B+n)*d ≤ D*A := by
      rw [hh,add_mul,one_mul]
      exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hd2).trans (hg.trans (Nat.mul_le_mul_right A hv))
    exact_mod_cast ht
  have h6 : ((A:ℝ)/d)^2 ≤ 120*(Z/d) := by
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    have h0 : 0 ≤ Z := by linarith only [sq_nonneg (A:ℝ),hz]
    have hh := mul_le_mul_of_nonneg_right hz hp.le
    linarith only [hh,mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ (d:ℝ)^2 by nlinarith) h0,
      mul_nonneg hp.le h0]
  have h7 : Z/d ≤ (D:ℝ)^2*((A:ℝ)/d)^2 := by
    have hh : Z ≤ (D:ℝ)*A^2 := by rw [he,Nat.cast_pow];exact hz'
    rw [div_pow,←mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    have h8 := mul_le_mul_of_nonneg_right hh (sq_nonneg (d:ℝ))
    linarith only [h8,mul_le_mul_of_nonneg_left h2
      (show 0 ≤ (D:ℝ)*A^2*d by positivity)]
  rw [strike_quotient_rows hd0]
  have heq (i : ℕ) : -Z/(((L/d+1+i)*d:ℕ):ℝ) = -(Z/d)/(B+(i:ℝ)) := by
    change -Z/(((B+i)*d:ℕ):ℝ) = _
    rw [Nat.cast_mul,Nat.cast_add,div_eq_mul_inv,mul_inv_rev]
    ring
  simp_rw [heq]
  rw [mul_comm,←le_div_iff₀ hq]
  exact reciprocal_saving (by unfold B; positivity) (h1.trans h2) h3 h4 h5 h6 h7

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
