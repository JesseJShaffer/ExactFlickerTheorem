import Goldbach.Research.LegendreContactSweep.ReciprocalCurvature
import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}
open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
variable {u : ℕ}

theorem shear_inversion {a v w : ℚ} (ha : 0 ≤ a) (hv : 0 < v) (hl : v ≤ w) :
    a/(w*w) * (w-v) ≤ (a/(v*v) - a/(w*w))*v := by
  have hw := hv.trans_le hl
  rw [reciprocal_slope_drop a v w hv hw]
  field_simp
  linarith only [mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hl) hw.le),
    mul_nonneg ha (sub_nonneg.mpr hl)]

theorem slope_on_band (hd : 0 < d) (hs : 0 < s)
    (hu : s ≤ 2*S) (hlo : d*A*S^2 ≤ 2*X) (k : ℕ) :
    (k:ℚ)*A ≤ 8*raySlope X d s k := by
  rw [ray_slope_pulse,← mul_div_assoc,le_div_iff₀ (by positivity)]
  suffices h : k*A*(d*s^2) ≤ 8*(k*X) by exact_mod_cast h
  have hu' := Nat.pow_le_pow_left hu 2
  linarith only [Nat.mul_le_mul_left k hlo,Nat.mul_le_mul_left (k*A*d) hu']

/-- Two starts with the same lifted quotient j lie in one narrow strip. -/
theorem close_start_span (hd : 0 < d) (hs : 0 < s) (hB : 0 < B)
    (hl : s ≤ u) (hu : u ≤ 2*S) (hlo : d*A*S^2 ≤ 2*X)
    (hsj : |(j:ℚ)-raySlope X d s k| < 1/(B:ℚ)^2)
    (huj : |(j:ℚ)-raySlope X d u k| < 1/(B:ℚ)^2) :
    B^2*(k*A)*(u-s) ≤ 32*S := by
  have h0 := hs.trans_le hl
  have hr : (s:ℚ) ≤ u := Nat.cast_le.mpr hl
  have he : raySlope X d u k*((u:ℚ)-s) ≤
      (raySlope X d s k-raySlope X d u k)*s :=
    shear_inversion (by positivity) (by positivity) hr
  have hi := mul_le_mul_of_nonneg_right (slope_on_band hd h0 hu hlo k) (sub_nonneg.mpr hr)
  rw [abs_lt] at hsj huj
  have hh : raySlope X d s k-raySlope X d u k ≤ 2/(B:ℚ)^2 := by
    rw [show 2/(B:ℚ)^2 = 1/(B:ℚ)^2 + 1/(B:ℚ)^2 by ring]
    linarith only [hsj,huj]
  have h2 := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left (show (s:ℚ) ≤ 2*(S:ℚ) by
    exact_mod_cast hl.trans hu) (show (0:ℚ) ≤ 2/(B:ℚ)^2 by positivity)
  have hw : (k:ℚ)*A*((u:ℚ)-s) ≤ 32*(S:ℚ)/B^2 := by
    rw [show 32*(S:ℚ)/B^2 = 8*(2/(B:ℚ)^2*(2*S)) by ring]
    linarith only [hi,he,h2,h3]
  rw [le_div_iff₀ (by positivity),mul_comm _ ((B:ℚ)^2),← mul_assoc,← Nat.cast_sub hl] at hw
  exact_mod_cast hw

def resonantStarts (X d S H B k j : ℕ) : Finset ℕ :=
  (Ico S (S+H)).filter fun u => |(j:ℚ)-raySlope X d u k| < 1/(B:ℚ)^2

theorem resonant_card (hd : 0 < d) (hs : 0 < S) (hB : 0 < B) (ha : 0 < A)
    (hk : 0 < k) (hH : H ≤ S) (hlo : d*A*S^2 ≤ 2*X) (j : ℕ) :
    (resonantStarts X d S H B k j).card ≤ 32*S/(B^2*(k*A)) + 1 := by
  let T := resonantStarts X d S H B k j
  by_cases h : T.Nonempty
  · let s := T.min' h
    have hm : s ∈ T := min'_mem T h
    have h0 := hs.trans_le (mem_Ico.mp (mem_filter.mp hm).1).1
    have hb : T ⊆ Icc s (s+32*S/(B^2*(k*A))) := by
      intro u hu
      have hl : s ≤ u := min'_le T u hu
      have hi : u ≤ 2*S := by linarith only [(mem_Ico.mp (mem_filter.mp hu).1).2,hH]
      have hh := close_start_span hd h0 hB hl hi hlo (mem_filter.mp hm).2 (mem_filter.mp hu).2
      rw [mul_comm] at hh
      have hv := (Nat.le_div_iff_mul_le (by positivity : 0 < B^2*(k*A))).mpr hh
      exact mem_Icc.mpr ⟨hl,by linarith only [hv,Nat.sub_add_cancel hl]⟩
    refine (card_le_card hb).trans ?_
    rw [Nat.card_Icc,add_assoc,Nat.add_sub_cancel_left]
  · rw [show resonantStarts X d S H B k j = ∅ from not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
