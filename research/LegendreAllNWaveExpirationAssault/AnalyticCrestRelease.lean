import AnalyticCrestCosts
import AnalyticFullCrestBound
import AnalyticReciprocalRoom
import ReciprocalCrestScale
import CrossingPriceBand
import PricedCrestTurns
import OwnerTurnoverRead
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- The entire priced crossing signal, including both shifted boundary errors. -/
theorem uniform_crossing_saving {F N e : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) :
    (F:ℤ)*|paidChunk crestSign (crossingPrice (F^40)) N (N/F+1) (N-N/F)| ≤
      584960*((Nat.log 2 N:ℤ)+2)^2*N^2 := by
  have h : 0 < F := by linarith
  obtain ⟨ha,hj,_⟩ := scale_bands hf he hs
  have hn : F^2 ≤ N := (Nat.pow_le_pow_right h (by linarith : 2 ≤ e)).trans hs
  have hu := band_height_bound h (hf.trans
    ((Nat.le_self_pow (by norm_num : 2 ≠ 0) F).trans hn))
  have hm : F^8 ≤ (F^10)^4 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right h (by norm_num)
  have ht := (full_crest_saving ha hj (band_room hf he hs)
    (by positivity) hm (by positivity : 0 < F^3)).trans (crest_cost_polynomial hf hn hu)
  push_cast at ht
  rw [show (F:ℝ)^10*((F:ℝ)^8)^2=(F:ℝ)*(F:ℝ)^25 by ring,
    mul_right_comm (F:ℝ)] at ht
  have ht' := le_of_mul_le_mul_right ht (by positivity)
  exact_mod_cast ht'

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
