import ClippedLabelWave
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem band_height_bound {N F : ℕ} (hf : 1 ≤ F) (hn : 2 ≤ N) :
    bandTop N (N/F) ≤ 2*F*N := by
  have hh : N ≤ F*(N/F+1) := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hf).mp (Nat.lt_succ_self _)).le
  rw [bandTop]
  exact Nat.div_le_of_le_mul (by
    have h := Nat.mul_le_mul_left (2*N) hh
    nlinarith only [h,Nat.mul_le_mul_right N hn])

theorem scale_bands {N F e : ℕ} (hf : 2 ≤ F) (he : 2840 ≤ e) (hs : F^e ≤ N) :
    5 ≤ N/F ∧ 2*(N/F) ≤ N ∧ N ≤ F^85*(N/F+1) ∧
    (F^40)^2*30 ≤ F^85 ∧ 16*(F^85)^33 ≤ N := by
  have h : 0 < F := by linarith
  have step (a b : ℕ) (hab : a ≤ b) := Nat.pow_le_pow_right h hab
  refine ⟨(Nat.le_div_iff_mul_le h).mpr ?_,?_,?_,?_,?_⟩
  · have ha : F^(3+1) ≤ F^e := step (3+1) e (by linarith only [he])
    rw [pow_succ] at ha
    exact (Nat.mul_le_mul_right F
      (le_trans (by norm_num : 5 ≤ 2^3) (Nat.pow_le_pow_left hf 3))).trans (ha.trans hs)
  · exact (Nat.mul_le_mul_right _ hf).trans (Nat.mul_div_le ..)
  · rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)).le.trans
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num : 85 ≠ 0) F))
  · rw [←pow_mul,show 85=40*2+5 by norm_num,pow_add]
    exact Nat.mul_le_mul_left _ (le_trans (by norm_num : 30 ≤ 2^5) (Nat.pow_le_pow_left hf 5))
  · rw [←pow_mul]
    have h4 := Nat.pow_le_pow_left hf 4
    have hgen (a : ℕ) (hgen' : 4+a ≤ e) : 16*F^a ≤ N := by
      have hh := step (4+a) e hgen'
      rw [pow_add] at hh
      exact (Nat.mul_le_mul_right _ h4).trans (hh.trans hs)
    exact hgen (85*33) (by linarith only [he])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
