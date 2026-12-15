import AnalyticRootSeries
import AnalyticRootCost
import ReciprocalRootCover
import ReciprocalRootWindows
import ReciprocalRootOverlap
import RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge

noncomputable section

variable {N b y d : ℕ}

/-- The exceptional mass is measured on the actual physical shell. -/
def windowExcess (N b y : ℕ) : ℝ :=
  ((rootWindow N b y).card:ℝ) - (((shellSet N).filter Nat.Prime).card:ℝ)

theorem windowExcess_nonneg (N y : ℕ) (hb : b ≤ N) : 0 ≤ windowExcess N b y := by
  have hi : (shellSet N).filter Nat.Prime ⊆ rootWindow N b y := by
    intro x hx
    exact prime_in_window (mem_filter.mp hx).1 (mem_filter.mp hx).2 hb _
  exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hi))

theorem root_window_price (hn : 1 ≤ N) (hb : N < (b+1)^(d+1))
    (hy : y^(2*d+1) ≤ N*N) (h1 : 1 ≤ y) (hl : 120 ≤ Real.log y)
    (ha : recipPrimeSum b y ≤ 1) :
    (1-recipPrimeSum b y)^2 * (windowExcess N b y * Real.log N) ≤
      13*N*recipPrimeSum b y := by
  have ht := (Rat.cast_le (K := ℝ)).mpr (window_gram_cover hb hy h1)
  simp only [Rat.cast_natCast,Rat.cast_add,Rat.cast_sum] at ht
  have hu := sub_le_iff_le_add'.mpr ht
  have hh : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn)
  have hsum : windowExcess N b y * Real.log N ≤
      (13*N:ℝ) * (∑ j ∈ Icc 1 d, (j:ℝ)*(∑ m ∈ rootColumns b y j, (1:ℝ)/m)) := by
    refine le_trans (mul_le_mul_of_nonneg_right hu hh) ?_
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [sum_mul,←mul_assoc,mul_sum]
    exact sum_le_sum fun m hm => root_column_cost hn hy h1 hl hj hm
  refine le_trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weighted_columns b y d ha) (by positivity)

theorem root_gap_price (hd : 2 ≤ d) (h2 : 2 ≤ b) (hb : N < (b+1)^(d+1))
    (hy : y^(2*d+1) ≤ N*N) (ht : b ≤ y) (hn : 1 ≤ N)
    (hl : 120*(2*(d:ℝ)+1) ≤ Real.log b) :
    (2*(d:ℝ)+1)*recipPrimeSum b y ≤ 21/20 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast h2
  have hB : 0 < Real.log b := by linarith
  have hY : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by linarith))
  have h1 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by linarith)
  have hc := Real.log_le_log (show 0 < (y:ℝ)^(2*d+1) by positivity)
    (show (y:ℝ)^(2*d+1) ≤ (N:ℝ)^2 by exact_mod_cast (by rw [sq]; exact hy : y^(2*d+1) ≤ N^2))
  have he := Real.log_le_log (by exact_mod_cast hn : 0 < (N:ℝ))
    (show (N:ℝ) ≤ ((b:ℝ)+1)^(d+1) by exact_mod_cast hb.le)
  rw [Real.log_pow,Real.log_pow] at hc
  rw [Real.log_pow] at he
  push_cast at hc he
  have hh := Real.log_le_sub_one_of_pos (show 0 < ((b:ℝ)+1)/b by positivity)
  rw [Real.log_div (by positivity) (by positivity), add_div, div_self (by positivity)] at hh
  have hi : 1/(b:ℝ) ≤ 1 := (div_le_self (by norm_num) (by linarith))
  have hj : (2*(d:ℝ)+1)*Real.log y ≤ (2*d+2)*(Real.log b+1) := by
    linarith only [hc,he,mul_le_mul_of_nonneg_left (show Real.log ((b:ℝ)+1) ≤ Real.log b+1
      by linarith only [hh,hi]) (show 0 ≤ (d:ℝ)+1 by positivity)]
  have h := (reciprocal_prime_sum_elementary_bounds h2 ht).2
  have hp := Real.log_le_sub_one_of_pos (div_pos hY hB)
  have hw : recipPrimeSum b y * Real.log b ≤ Real.log y - Real.log b + 3 := by
    have h0 : recipPrimeSum b y ≤ Real.log y / Real.log b - 1 + 3/Real.log b :=
      by linarith only [h,hp]
    field_simp at h0
    linarith only [h0]
  apply le_of_mul_le_mul_right _ hB
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*(d:ℝ)+1 by positivity),hj,hl,hd']

/-- The unpriced part falls inversely with the order. The same estimate
    includes prime powers and every mixed cofactor with repetitions. -/
theorem uniform_root_window (hd : 2 ≤ d) (h2 : 2 ≤ b) (hb : N < (b+1)^(d+1))
    (hy : y^(2*d+1) ≤ N*N) (ht : b ≤ y) (hn : 1 ≤ N)
    (hl : 120*(2*(d:ℝ)+1) ≤ Real.log b) :
    ((d:ℝ)+1) * (windowExcess N b y * Real.log N) ≤ 14*N := by
  let a := recipPrimeSum b y
  have ha : 0 ≤ a := sum_nonneg fun _ _ => by positivity
  have hc : (2*(d:ℝ)+1)*a ≤ 21/20 := root_gap_price hd h2 hb hy ht hn hl
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha' : a ≤ 21/100 := by nlinarith only [hc,ha,hd']
  have hm : ((d:ℝ)+1)*a ≤ 63/100 := by linarith only [ha',hc]
  have hr : 120 ≤ Real.log y := le_trans (by linarith : 120 ≤ Real.log b)
    (Real.log_le_log (by exact_mod_cast (show 0 < b by linarith)) (by exact_mod_cast ht))
  have he := root_window_price hn hb hy (show 1 ≤ y by linarith) hr
    (show a ≤ 1 by linarith)
  have hg : (79/100:ℝ)^2 ≤ (1-a)^2 := by nlinarith only [ha']
  apply le_of_mul_le_mul_left _ (by nlinarith : 0 < (1-a)^2)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (d:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N : (0:ℝ) ≤ N),Nat.cast_nonneg (α := ℝ) N]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
