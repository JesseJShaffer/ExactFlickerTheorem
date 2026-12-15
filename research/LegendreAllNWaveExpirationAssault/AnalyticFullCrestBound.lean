import AnalyticCrestSample
import AnalyticPriceFrequency
import AnalyticBandReassembly
import AnalyticHeldError
import AnalyticClippedAxis
import ClippedLabelWave
import OwnerTurnoverRead
import PricedCrestTurns
import CrossingPriceBand
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem price_difference_scheduled {N U D R V m : ℕ}
    (hn : 5 ≤ N) (h : axisRoom N U D R V) (hg : m ≤ R^4) :
    (R:ℝ)*|sampleWaveHeld N U D m (N*N+(2*N-N/3)) -
      sampleWaveHeld N U D m (N*N)| ≤ (N:ℝ)*m^3*(2*toneCap N U V) := by
  unfold sampleWaveHeld
  simp only [mul_sum,←sum_sub_distrib,←mul_sub]
  rw [sum_comm]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg R)).trans
  rw [mul_sum]
  trans ∑ _s ∈ range (N/3), (m:ℝ)^3*(2*toneCap N U V)
  · refine sum_le_sum fun s hs => ?_
    refine crest_sample_saving h le_rfl hg ?_ ?_ ?_ ?_ <;> norm_cast
    all_goals nlinarith [mem_range.mp hs, Nat.div_le_self N 3,
      Nat.sub_le (2*N) (N/3)]
  rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self N 3) (by positivity))
    (mul_nonneg (by norm_num) (tone_cap_nonneg ..))

theorem full_crest_saving {N J D R V m B : ℕ}
    (hl : 5 ≤ J) (hj : 2*J ≤ N)
    (h : axisRoom N (bandTop N J) D R V) (hm : 0 < m) (hg : m ≤ R^4) (hb : 0 < B) :
    (R:ℝ)*m^2*|(paidChunk crestSign (crossingPrice D) N (J+1) (N-J):ℝ)| ≤
      4*((N:ℝ)*m^3*toneCap N (bandTop N J) V + R*roundToll N (bandTop N J) B m) := by
  have hg' := price_difference_scheduled (by linarith : 5 ≤ N) h hg
  have hs (X : ℕ) := held_error_bound hm hb N (bandTop N J) D X
  let err := heldError N (bandTop N J) D m
  have he : (R:ℝ)*|err (N*N+(2*N-N/3))-err (N*N)| ≤
      R*(roundToll N (bandTop N J) B m+roundToll N (bandTop N J) B m) :=
    mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (hs _) (hs _))) (Nat.cast_nonneg _)
  rw [mul_assoc,←abs_of_nonneg (sq_nonneg (m:ℝ)),←abs_mul,
    crest_band_reassembly hl hj,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le ..)
    (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg _)).trans
  unfold err at he
  linarith only [hg',he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
