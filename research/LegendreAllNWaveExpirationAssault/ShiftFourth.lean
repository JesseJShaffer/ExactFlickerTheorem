import DyadicLoss
import ReversePrices
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Adjacent disjoint groups of m shifts at arbitrary offset b. -/
def localTilt (N m b : ℕ) :=
  ∑ i ∈ range m, (clipScore N (b+i) - clipScore N (b+i+m))

theorem local_zero (N m : ℕ) : localTilt N m 0 = tilt N m := by
  rw [tilt_balance]
  simp [localTilt,add_comm]

/-- Promote every level to the same integral denominator. -/
def scaleRead (N k i j : ℕ) : ℤ :=
  2^(k-(i+1))*localTilt N (shiftLength N i) (2*j*shiftLength N i)

theorem signed_read (N k : ℕ) :
    ∑ i ∈ range k, scaleRead N k i 0 =
      2^k * clipMass N (firstWidth N) - clipMass N (shiftLength N k) := by
  induction k with
  | zero => simp [shiftLength]
  | succ k ih =>
    have he : shiftLength N (k+1) = 2*shiftLength N k := by
      rw [shiftLength,shiftLength,pow_succ]; ring
    have hs : ∑ i ∈ range k, scaleRead N (k+1) i 0 =
        2* ∑ i ∈ range k, scaleRead N k i 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hv := mem_range.mp hi
      rw [scaleRead,scaleRead,← mul_assoc,← pow_succ',
        Nat.succ_sub (show i+1 ≤ k from hv)]
    rw [sum_range_succ,hs,ih,scaleRead,Nat.sub_self,pow_zero,one_mul,mul_zero,
      zero_mul,local_zero,tilt,he,pow_succ]
    ring

theorem fourth_mean (k : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ range k, f i)^4 ≤ (k:ℤ)^3 * ∑ i ∈ range k, f i^4 := by
  have h (g : ℕ → ℤ) : (∑ i ∈ range k, g i)^2 ≤ (k:ℤ) * ∑ i ∈ range k, g i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℤ)) g
  have he := pow_le_pow_left₀ (sq_nonneg _) (h f) 2
  have hu := mul_le_mul_of_nonneg_left (h (fun i => (f i)^2)) (sq_nonneg (k:ℤ))
  simp only [← pow_mul,show 2*2=4 by rfl,mul_pow] at he hu
  linarith only [he,hu]

/-- Include the entire near half of the ruler at every finer resolution
and its full width at the last comparison. There is no sign test. -/
def scaleCost (N k : ℕ) :=
  ∑ i ∈ range k, ∑ j ∈ range (2^(k-(i+2))), (scaleRead N k i j)^4

theorem signed_fourth (N k : ℕ) :
    (2^k * clipMass N (firstWidth N) - clipMass N (shiftLength N k))^4 ≤
      (k:ℤ)^3 * scaleCost N k := by
  rw [← signed_read]
  apply (fourth_mean k (fun i => scaleRead N k i 0)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  exact single_le_sum (f := fun j => (scaleRead N k i j)^4)
    (fun _ _ => by positivity) (mem_range.mpr (by positivity))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
