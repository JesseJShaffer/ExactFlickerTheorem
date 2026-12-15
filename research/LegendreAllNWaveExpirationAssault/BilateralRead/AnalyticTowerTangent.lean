import AnalyticGridReserve
import AnalyticTowerWidth
import AnalyticTowerExterior
import AnalyticSignedHead
import AnalyticTerminalBill
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

variable {z u : ℕ}

/-- Upper support at the middle of the two log rungs. -/
theorem tower_log_support {X L : ℝ} (hx : 0 < X) (hl : 0 < L) :
    L * Real.log (X/L) ≤ 11/150 * L + 2/3*(X-L) := by
  have he := (log_atanh_threeTerm_sandwich (by norm_num : (1:ℝ) ≤ 3/2)).2
  norm_num at he
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < X/L/(3/2))
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have ht := mul_le_mul_of_nonneg_left h hl.le
  rw [mul_sub L,mul_sub L,←mul_div_assoc, mul_div_cancel₀ X hl.ne'] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left he hl.le,hl]

theorem tower_fiber_price (hz : 2 ≤ z) (hu : u ∈ Icc 1 z) :
    Real.log z * recipPrimeSum z (z*z/u) ≤ 11/150*Real.log z + 3 +
      2/3*(Real.log z - Real.log u) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hu
  have h3 : z ≤ z*z/u := (Nat.le_div_iff_mul_le h1).mpr (Nat.mul_le_mul_left _ h2)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < z from hz) : (1:ℝ) < z)
  have hx := Real.log_pos (by exact_mod_cast (show 1 < z*z/u from hz.trans h3) :
    (1:ℝ) < (↑(z*z/u:ℕ):ℝ))
  have ht := mul_le_mul_of_nonneg_left (reciprocal_prime_sum_elementary_bounds hz h3).2 hl.le
  rw [mul_add,mul_div_cancel₀ _ hl.ne'] at ht
  have h0 : 0 < (u:ℝ) := by exact_mod_cast h1
  have hv : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by linarith)
  have hm : 0 < (↑(z*z/u:ℕ):ℝ) := h0.trans_le (by exact_mod_cast h2.trans h3)
  have hh := Real.log_le_log hm (show (↑(z*z/u:ℕ):ℝ) ≤ (z:ℝ)*z/u by
    rw [le_div_iff₀ h0]
    exact_mod_cast Nat.div_mul_le_self ..)
  rw [Real.log_div (by positivity) h0.ne',Real.log_mul hv.ne' hv.ne'] at hh
  linarith only [hh,ht,tower_log_support hx hl]

theorem tower_simple_width (hz : 1 ≤ z) :
    ∑ u ∈ Icc 1 z, 1/(u:ℝ) ≤ 1+Real.log z := by
  have he : Icc 1 z = insert 1 (Ioc 1 z) := by
    ext u
    rw [mem_insert,mem_Ioc,mem_Icc]
    exact ⟨fun h => (eq_or_lt_of_le h.1).elim (fun e => Or.inl e.symm)
      (fun e => Or.inr ⟨e,h.2⟩),by rintro (rfl|h); exact ⟨le_rfl,hz⟩; exact ⟨h.1.le,h.2⟩⟩
  have hr := grid_recip_interval (by norm_num : 0 < 1) hz
  rw [he,sum_insert (by simp)]
  norm_num at hr ⊢
  linarith

theorem tower_external_cost (hz : 2 ≤ z) (hl : 2000 ≤ Real.log z) :
    (∑ u ∈ Icc 1 z, recipPrimeSum z (z*z/u) / (u:ℝ)) ≤ 41/100 * Real.log z := by
  have hp : 0 < Real.log z := by linarith
  have h1 : 1 ≤ z := by linarith
  set L := Real.log z
  have h : L*(∑ u ∈ Icc 1 z, recipPrimeSum z (z*z/u)/(u:ℝ)) ≤
      (11/150*L + 3)*(∑ u ∈ Icc 1 z, 1/(u:ℝ)) +
        2/3*(∑ u ∈ Icc 1 z, (L-Real.log u)/(u:ℝ)) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun u hu => ?_
    rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,mul_one,←add_div]
    exact div_le_div_of_nonneg_right (tower_fiber_price hz hu) (by positivity)
  have ht := mul_le_mul_of_nonneg_left (tower_simple_width h1)
    (by positivity : 0 ≤ 11/150*L+3)
  have he := log_tower_sum (B:=z) (a:=L) h1 le_rfl
  rw [sub_self] at he
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ _ * (1+L) at ht
  nlinarith only [h,ht,he,hl,mul_le_mul_of_nonneg_left hl hp.le]

theorem tower_gain_floor (hz : 2 ≤ z) (hl : 2000 ≤ Real.log z) :
    159/100 * Real.log z ≤ headGain z := by
  have he := Real.log_le_log (by have hz' := Nat.zero_lt_of_lt hz; positivity :
      (0:ℝ) < ↑(z*z:ℕ)) (le_add_of_nonneg_right zero_le_one)
  have hm := he.trans (log_rung_below _)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hm
  linarith only [hm,joint_tower_cover z,tower_external_cost hz hl]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
