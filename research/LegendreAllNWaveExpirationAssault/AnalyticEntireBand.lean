import AnalyticCrestRelease
import ReciprocalCrestScale
import CrossingPriceBand
import PrefixColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem full_band_removal {F N e : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) :
    (F:ℤ)*|cutExcess N N-cutExcess N (N/F)| ≤
      294000*((Nat.log 2 N:ℤ)+2)^2*N^2 := by
  have hf0 : 0 < F := by linarith
  obtain ⟨ha,_,hh,hb,ht⟩ := scale_bands hf he hs
  have h₁ := crossing_price_transfer (by positivity) hb ht ha hh (Nat.div_le_self N F)
  have h₂ := uniform_crossing_saving hf he hs
  push_cast at h₁
  have hF : (1:ℤ) ≤ F := by exact_mod_cast hf0
  let K := Nat.log 2 N
  have hK : (0:ℤ) ≤ K := Int.natCast_nonneg _
  have h0 : (1:ℤ) ≤ (F:ℤ)^40 := one_le_pow₀ hF
  have h3 : 1720*(F:ℤ)^40*(K+1)+1218 ≤ 3000*(F:ℤ)^40*((K:ℤ)+2)^2 := by
    nlinarith only [h0,mul_nonneg (show 0 ≤ (F:ℤ)^40 by positivity) hK,
      mul_nonneg (show 0 ≤ (F:ℤ)^40 by positivity) (sq_nonneg (K:ℤ))]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (N:ℤ))
  have h5 : (F:ℤ)^40*F ≤ (F:ℤ)^85 := by
    rw [←pow_succ]
    exact pow_le_pow_right₀ hF (by norm_num)
  have h6 := le_trans (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)) (h₁.trans h4)
  rw [mul_assoc ((F:ℤ)^40),show 3000*(F:ℤ)^40*((K:ℤ)+2)^2*N^2 =
    (F:ℤ)^40*(3000*((K:ℤ)+2)^2*N^2) by ring] at h6
  have h7 := le_of_mul_le_mul_left h6 (show 0 < (F:ℤ)^40 by positivity)
  have h12 := add_le_add h7 h₂
  rw [←mul_add] at h12
  have h8 := (mul_le_mul_of_nonneg_left (abs_add_le ..) (Int.natCast_nonneg F)).trans h12
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<2)] at h8
  unfold K at h8
  linarith only [h8,mul_nonneg (sq_nonneg ((Nat.log 2 N:ℤ)+2)) (sq_nonneg (N:ℤ))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
