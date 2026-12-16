import Goldbach.Research.LegendreContactSweep.ClipAveraging
import Goldbach.Research.LegendreContactSweep.QuietSlope
import Goldbach.Research.LegendreContactSweep.SweepExceptions
import Goldbach.Research.LegendreContactSweep.TiltedError

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}

theorem sum_local_sweeps (hd : 0 < d) (he : 0 < e) (hs : 0 < S)
    (ha : 0 < A) (hB : 2 ≤ B) (hH : H ≤ S) (hlo : d*A*S^2 ≤ 2*X)
    (hx : X ≤ d*A*S^2) (hl : ∀ s ∈ Ico S (S+H), d*s^2 ≤ X) (hroom : 4*A*e*B^7 ≤ S) :
    (∑ s ∈ Ico S (S+H), |centeredSweep X d e s (e*B^4)|) ≤
      (36:ℚ)*S*e*B^3 := by
  let I := Ico S (S+H)
  let E := I.filter fun s => ¬quietSlope X d s B A
  let C := I.filter fun s => quietSlope X d s B A
  let f := fun s => |centeredSweep X d e s (e*B^4)|
  have hp : 0 < B := by linarith
  have hq : ∑ s ∈ C, f s ≤ ∑ _s ∈ C, 3*e*(B:ℚ)^3 := by
    apply sum_le_sum
    intro s h
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    have hu := (mem_Ico.mp hi).1
    exact quiet_sweep hd he (hs.trans_le hu) hB (hl s hi)
      (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))) (hroom.trans hu) hc
  have hz : ∑ s ∈ E, f s ≤ ∑ _s ∈ E, ((e*B^4:ℕ):ℚ) :=
    sum_le_sum fun s hi => centered_trivial hd he (hs.trans_le (mem_Ico.mp (mem_filter.mp hi).1).1) X _
  rw [sum_const,nsmul_eq_mul] at hq hz
  have hc0 : C.card ≤ S := (card_filter_le _ _).trans (by
    rw [show I = Ico S (S+H) from rfl,Nat.card_Ico,Nat.add_sub_cancel_left]; exact hH)
  have he0 : B*(E.card:ℚ) ≤ 33*S := by
    exact_mod_cast sweep_exceptions hd hs hp ha hH hlo (sweep_scales ha he hp hroom).1
  have hey := mul_le_mul_of_nonneg_right he0 (show (0:ℚ) ≤ e*(B:ℚ)^3 by positivity)
  have hcy := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc0 : (C.card:ℚ) ≤ S)
    (show (0:ℚ) ≤ 3*e*(B:ℚ)^3 by positivity)
  have hr : (∑ s ∈ C, f s) + ∑ s ∈ E, f s = ∑ s ∈ I, f s :=
    sum_filter_add_sum_filter_not _ _ _
  rw [Nat.cast_mul,Nat.cast_pow] at hz
  change (∑ s ∈ I, f s) ≤ _
  linarith only [hr,hq,hz,hey,hcy]

/-- No exclusion of rational slopes. H may be any final clip of this band. -/
theorem sweep_bound (hd : 0 < d) (he : 0 < e) (hs : 0 < S) (ha : 0 < A)
    (hB : 2 ≤ B) (hH : H ≤ S) (hlo : d*A*S^2 ≤ 2*X) (hx : X ≤ d*A*S^2)
    (hl : ∀ s ∈ Ico S (S+H), d*s^2 ≤ X) (hroom : 4*A*e*B^7 ≤ S) :
    B * |centeredSweep X d e S H| ≤ (37:ℚ)*S := by
  have hp : 0 < B := by linarith
  have ht := sweep_averaging hd he hs X H (e*B^4)
  have hu := sum_local_sweeps hd he hs ha hB hH hlo hx hl hroom
  have hw := (sweep_scales ha he hp hroom).2
  have hv : (e:ℚ)*B^4*B ≤ S := by exact_mod_cast hw
  have hf := mul_le_mul_of_nonneg_right hv (show 0 ≤ (e:ℚ)*B^3 by positivity)
  simp only [Nat.cast_mul,Nat.cast_pow] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (e:ℚ)*B^3 by positivity)
  linarith only [ht,hu,hf,show 0 ≤ (e:ℚ)*B^4 by positivity]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
