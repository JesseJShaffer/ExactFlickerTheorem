import Goldbach.Research.LegendreContactSweep.TiltedError
import Goldbach.Research.LegendreContactSweep.ReciprocalStep
import Goldbach.Research.CubicRSC.OperationalBlockSums

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}
open CubicRSCTrapezoidGrammar

theorem clip_difference (hd : 0 < d) (he : 0 < e) (hs : 0 < S) (X H i : ℕ) :
    |centeredSweep X d e S H - centeredSweep X d e (S+i) H| ≤ 2*(i:ℚ) := by
  have add (L h : ℕ) : centeredSweep X d e S (L+h) =
      centeredSweep X d e S L + centeredSweep X d e (S+L) h := by
    simp only [centeredSweep,sum_range_add,clippedSaw,Nat.add_assoc]
  have h : centeredSweep X d e S H - centeredSweep X d e (S+i) H =
      centeredSweep X d e S i - centeredSweep X d e (S+H) i := by
    have hi := add H i
    rw [add_comm H i,add] at hi
    linarith only [hi]
  rw [h,two_mul]
  exact (abs_sub _ _).trans (add_le_add (centered_trivial hd he hs X i)
    (centered_trivial hd he (show 0 < S+H by positivity) X i))

/-- Sliding by all K offsets retains the actual endpoint digit.
    The price of both ends is K*(K-1) from the two triangles. -/
theorem sweep_averaging (hd : 0 < d) (he : 0 < e) (hs : 0 < S) (X H K : ℕ) :
    K * |centeredSweep X d e S H| + (K:ℚ) ≤
      (∑ s ∈ Ico S (S+H), |centeredSweep X d e s K|) + (K:ℚ)^2 := by
  have ha : ∑ i ∈ range K, centeredSweep X d e (S+i) H =
      ∑ s ∈ Ico S (S+H), centeredSweep X d e s K := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simp only [centeredSweep,clippedSaw]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [show S+i+j=S+j+i by ac_rfl]
  have hdif : |(K:ℚ)*centeredSweep X d e S H -
      ∑ s ∈ Ico S (S+H), centeredSweep X d e s K| ≤ 2*∑ i ∈ range K, (i:ℚ) := by
    have hb := (abs_sum_le_sum_abs (fun i => centeredSweep X d e S H -
      centeredSweep X d e (S+i) H) (range K)).trans (sum_le_sum fun i _ =>
        clip_difference hd he hs X H i)
    rwa [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,ha] at hb
  have hi : 2*(∑ i ∈ range K, (i:ℚ)) + (K:ℚ) = (K:ℚ)^2 := by
    rw [sq,← Nat.cast_sum]
    exact_mod_cast two_mul_x2HalfSum_add_self K
  have hu := (abs_sub_abs_le_abs_sub _ _).trans hdif
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg K : (0:ℚ) ≤ K)] at hu
  linarith only [hi,hu,abs_sum_le_sum_abs (fun s => centeredSweep X d e s K) (Ico S (S+H))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
