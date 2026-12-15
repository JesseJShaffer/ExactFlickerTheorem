import AnalyticRootLimit
import ReciprocalRootOrders
import LimitsAndBounds.GPFownershipRules
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

variable {N k : ℕ}

/-- An explicit order and address, with no fitted onset or density input. -/
theorem order_window_limit (hk : 3 ≤ k) (hn : 2^(360*k*k) ≤ N) :
    let extra := ((orderWindow N k).card:ℝ) - (((shellSet N).filter Nat.Prime).card:ℝ)
    0 ≤ extra ∧ k * (extra * Real.log N) ≤ 14*N := by
  have hn' : 1 ≤ N := le_trans (by positivity : 0 < (2:ℕ)^(360*k*k)) hn
  have hi : 1 ≤ k := by linarith
  have hd := Nat.sub_add_cancel hi
  obtain ⟨_,ht,hb,ho,hy⟩ := order_bounds hn' hi
  have he : 2^(360*k) ≤ irootExec N k :=
    (le_irootExec_iff hi).mpr (by rwa [←pow_mul])
  have h2 : 2 ≤ irootExec N k :=
    le_trans ((pow_one (2:ℕ)).symm.le.trans
      (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 360*k by linarith))) he
  have hp := Real.log_le_log (by positivity : 0 < (2:ℝ)^(360*k))
    (show (2:ℝ)^(360*k) ≤ irootExec N k by exact_mod_cast he)
  rw [Real.log_pow] at hp
  push_cast at hp
  have hc : (↑(k-1:ℕ):ℝ)+1 = k := by exact_mod_cast hd
  have hl : 120*(2*(↑(k-1:ℕ):ℝ)+1) ≤ Real.log (irootExec N k) := by
    linarith only [hp,hc,Nat.cast_nonneg (α := ℝ) k,
      mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.1 (Nat.cast_nonneg (α := ℝ) k)]
  have hcut : 2*(k-1)+1 = 2*k-1 := by
    linarith [Nat.sub_add_cancel (by linarith : 1 ≤ 2*k)]
  have hu := uniform_root_window (show 2 ≤ k-1 by linarith) h2
    (N := N) (by rwa [hd]) (y := irootExec (N*N) (2*k-1)) (by rwa [hcut]) ht hn' hl
  rw [hc] at hu
  exact ⟨windowExcess_nonneg _ _ hb,hu⟩

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
