import Goldbach.Research.LegendreContactSweep.UniformSweep
import Goldbach.Research.LegendreContactSweep.TiltedError
import Goldbach.Research.LegendreContactSweep.ReciprocalStep
import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}
open DirectRHMabsFiberSawtooth
variable {L U : ℕ}

def rectangleContacts (L U d e S H : ℕ) : ℚ :=
  ∑ i ∈ range H, ∑ x ∈ Ioc L U, divPulseQ (d*e*(S+i)) x

def rectangleMean (L U d e S H : ℕ) : ℚ :=
  ∑ i ∈ range H, ((U-L:ℕ):ℚ) / ((d*e*(S+i):ℕ):ℚ)

theorem rectangle_contact_lift (hd : 0 < d) (he : 0 < e) (hs : 0 < S)
    (hl : L ≤ U) (H : ℕ) :
    2*(rectangleContacts L U d e S H - rectangleMean L U d e S H) =
      centeredSweep U d e S H - centeredSweep L d e S H := by
  rw [rectangleContacts,rectangleMean,centeredSweep,centeredSweep,
    ← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [flicker_sawtooth_window_telescope (show 0 < d*e*(S+i) by positivity) hl,clippedSaw,clippedSaw]
  ring

theorem clipped_sweep_bound (hd : 0 < d) (he : 0 < e) (hs : 0 < S)
    (hB : 2 ≤ B) (hH : H ≤ S) (hx : d*S^2 ≤ X)
    (hl : ∀ s ∈ Ico S (S+H), d*s^2 ≤ X) (hspace : 8*e*B^7*X ≤ d*S^3) :
    B * |centeredSweep X d e S H| ≤ (37:ℚ)*S := by
  let A := X/(d*S^2)+1
  have hm : 0 < d*S^2 := by positivity
  have ha : 0 < A := Nat.succ_pos _
  have hu : d*A*S^2 ≤ 2*X := by
    unfold A
    linarith only [Nat.mul_div_le X (d*S^2),hx]
  have hr : X ≤ d*A*S^2 := by
    unfold A
    linarith only [Nat.lt_mul_div_succ X hm]
  refine sweep_bound hd he hs ha hB hH hu hr hl ?_
  apply Nat.le_of_mul_le_mul_right _ hm
  linarith only [hspace,Nat.mul_le_mul_left (4*e*B^7) hu]

/-- Both endpoints may have exceptional slopes. No generic-origin average. -/
theorem rectangle_uniform (hd : 0 < d) (he : 0 < e) (hs : 0 < S)
    (hB : 2 ≤ B) (hH : H ≤ S) (hl : L ≤ U)
    (hx : d*S^2 ≤ L) (hp : ∀ s ∈ Ico S (S+H), d*s^2 ≤ L)
    (hspace : 8*e*B^7*U ≤ d*S^3) :
    B * |rectangleContacts L U d e S H - rectangleMean L U d e S H| ≤ (37:ℚ)*S := by
  have hu := clipped_sweep_bound hd he hs hB hH (hx.trans hl)
    (fun s hs => (hp s hs).trans hl) hspace
  have hv := clipped_sweep_bound hd he hs hB hH hx hp
    ((Nat.mul_le_mul_left _ hl).trans hspace)
  have hf := mul_le_mul_of_nonneg_left
    (abs_sub (centeredSweep U d e S H) (centeredSweep L d e S H)) (Nat.cast_nonneg B)
  rw [← rectangle_contact_lift hd he hs hl,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)] at hf
  linarith only [hu,hv,hf]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
