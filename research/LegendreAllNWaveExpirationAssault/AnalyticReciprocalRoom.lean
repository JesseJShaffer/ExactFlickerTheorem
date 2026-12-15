import ReciprocalCrestScale
import ClippedLabelWave
import AnalyticClippedAxis
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem scaled_label_room {F U N e : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hu : U ≤ 2*F*N) :
    axisRoom N U (F^40) (F^10) (4*F) := by
  have h : 0 < F := by linarith
  have step (a : ℕ) (ha : a ≤ e) := (Nat.pow_le_pow_right h ha).trans hs
  have ha : 4*F ≤ F^40 := by
    have h0 : 4 ≤ F^2 := Nat.pow_le_pow_left hf 2
    exact (Nat.mul_le_mul_right F h0).trans
      (by rw [←pow_succ]; exact Nat.pow_le_pow_right h (by norm_num))
  unfold axisRoom
  rw [←pow_mul,show 10*4=40 by norm_num]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),by linarith,ha,le_rfl,?_,?_,?_⟩
  · rw [←pow_mul]
    exact step _ (by linarith only [he])
  · have hg : 10^12*10^12*2 ≤ F^81 :=
      (by norm_num : 10^12*10^12*2 ≤ (2:ℕ)^81).trans (Nat.pow_le_pow_left hf 81)
    have scale (a : ℕ) (hle : 81+(a+a+1) ≤ e) :
        10^12*F^a*(10^12*F^a)*(2*F) ≤ N := by
      have hs' := step _ hle
      rw [pow_add,pow_succ,pow_add] at hs'
      exact le_trans (by ring_nf;exact le_refl _) ((Nat.mul_le_mul_right _ hg).trans hs')
    rw [←pow_mul]
    have hs' := scale (40*19) (by linarith only [he])
    let C := 10^12*F^(40*19)
    have hh : C*C*(U.sqrt*U.sqrt) ≤ N*N := calc
      _ ≤ C*C*(2*F*N) := Nat.mul_le_mul_left _ ((Nat.sqrt_le _).trans hu)
      _ = C*C*(2*F)*N := by rw [←mul_assoc (C*C)]
      _ ≤ N*N := Nat.mul_le_mul_right _ hs'
    rw [mul_mul_mul_comm] at hh
    exact le_of_not_gt fun ht => hh.not_gt (Nat.mul_self_lt_mul_self ht)
  · have h1 : U.sqrt ≤ 2*F*N := (Nat.sqrt_le_self _).trans hu
    linarith only [h1,hu]

theorem band_room {F N e : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) :
    axisRoom N (bandTop N (N/F)) (F^40) (F^10) (4*F) :=
  scaled_label_room hf he hs (band_height_bound (by linarith)
    (hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
