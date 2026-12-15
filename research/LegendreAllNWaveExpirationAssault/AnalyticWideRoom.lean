import AnalyticClippedAxis
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem wide_label_room {F N e D : ℕ} (hd : D ≤ F) (hd0 : 1 ≤ D) (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) :
    axisRoom (N/F^3) (N*D) (F^64) (F^16) (4*F^3*D) := by
  have h : 0 < F := by linarith
  have hm : 0 < F^3 := pow_pos h _
  let A := N/F^3
  have step (a : ℕ) (ha : a+3 ≤ e) : F^a ≤ A := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [←pow_add]
    exact (Nat.pow_le_pow_right h ha).trans hs
  have ha : 1 ≤ A := by simpa using step 0 (by linarith)
  have ht : N ≤ 2*F^3*A := calc
    N ≤ (A+1)*F^3 := ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)).le
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (F^3) ha]
  have hnd : N*D ≤ 2*F^4*A :=
    (Nat.mul_le_mul ht hd).trans_eq (by ring)
  have hd1 : 1 ≤ F^3*D := Nat.mul_pos hm hd0
  unfold axisRoom
  rw [←pow_mul,show 16*4=64 by norm_num]
  refine ⟨Nat.one_le_pow _ _ h,by linarith only [hd1],?_,le_rfl,?_,?_,?_⟩
  · have h0 : 4 ≤ F^2 := Nat.pow_le_pow_left hf 2
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ h0) hd).trans ?_
    rw [←pow_add,←pow_succ]
    exact Nat.pow_le_pow_right h (by norm_num)
  · rw [←pow_mul]
    exact step _ (by linarith only [he])
  · have hg : 10^12*10^12*2 ≤ F^81 :=
      (by norm_num : 10^12*10^12*2 ≤ (2:ℕ)^81).trans (Nat.pow_le_pow_left hf 81)
    have scale (a : ℕ) (hle : 81+(a+a)+4+3 ≤ e) :
        10^12*F^a*(10^12*F^a)*(2*F^4) ≤ A := by
      have hs' := step _ hle
      rw [pow_add,pow_add,pow_add,mul_assoc (F^81)] at hs'
      exact le_trans (by ring_nf;exact le_refl _) ((Nat.mul_le_mul_right (F^a*F^a*F^4) hg).trans hs')
    rw [←pow_mul]
    have hs' := scale (64*19) (by linarith only [he])
    let C := 10^12*F^(64*19)
    have hh : C*C*((N*D).sqrt*(N*D).sqrt) ≤ A*A := calc
      _ ≤ C*C*(2*F^4*A) := Nat.mul_le_mul_left _ ((Nat.sqrt_le _).trans hnd)
      _ = C*C*(2*F^4)*A := by rw [←mul_assoc (C*C)]
      _ ≤ A*A := Nat.mul_le_mul_right _ hs'
    rw [mul_mul_mul_comm] at hh
    exact le_of_not_gt fun hgt => hh.not_gt (Nat.mul_self_lt_mul_self hgt)
  · have hn' := Nat.mul_le_mul_right D ht
    change N*D+(N*D).sqrt ≤ 4*F^3*D*A
    linarith only [Nat.sqrt_le_self (N*D),hn']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
