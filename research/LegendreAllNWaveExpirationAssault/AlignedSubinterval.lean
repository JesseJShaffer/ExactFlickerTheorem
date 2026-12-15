import VerticalCrest
import TurnBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

theorem factorial_short {x y Y : ℕ} (hxy : x ≤ y) (hy : y ≤ Y) (hp : 0 < Y)
    (h : y ≤ x+30) : y.factorial ≤ x.factorial * Y^30 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [← Nat.factorial_mul_ascFactorial]
  exact Nat.mul_le_mul_left _ ((Nat.ascFactorial_le_pow_add x k).trans
    ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hp (by linarith))))

theorem crest_short {x y Y : ℕ} (hxy : x ≤ y) (hy : y ≤ Y) (hp : 0 < Y)
    (h : y ≤ x+30) : crestValue x ≤ crestValue y * Y^90 := by
  have hs (d : ℕ) (hd : 0 < d) : (y/d).factorial ≤ (x/d).factorial * Y^30 := by
    apply factorial_short (Nat.div_le_div_right hxy) ((Nat.div_le_self _ _).trans hy) hp
    have hi := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (x/d))
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by linarith))
  have he : crestBase y ≤ crestBase x * Y^90 := by
    have ha := Nat.mul_le_mul (Nat.mul_le_mul (hs 2 (by norm_num))
      (hs 3 (by norm_num))) (hs 5 (by norm_num))
    refine ha.trans_eq ?_
    unfold crestBase
    rw [show (90:ℕ) = 30 + 30 + 30 by norm_num,pow_add,pow_add]
    ac_rfl
  have ht : crestTop x ≤ crestTop y :=
    Nat.mul_le_mul (Nat.factorial_le hxy) (Nat.factorial_le (Nat.div_le_div_right hxy))
  apply Nat.le_of_mul_le_mul_left _ (crestBase_pos x)
  rw [crest_eq]
  refine ht.trans ?_
  apply Nat.le_of_mul_le_mul_right _ (crestBase_pos y)
  rw [← crest_eq y]
  have hh := Nat.mul_le_mul_left (crestBase y * crestValue y) he
  exact hh.trans_eq (by ac_rfl)

/-- Incomplete edge turns cost only a fixed endpoint power. -/
theorem interval_lower {X Y : ℕ} (hw : X+60 ≤ Y) (hy : Y ≤ 2*X) :
    let k := Y/30 - (X/30+1)
    crestValue X * 2^(39*k) ≤ crestValue Y * Y^180 * 2^31 := by
  intro k
  let i := X/30+1
  have hu : X < 30*i := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self _)
  have ht : 30*i ≤ X+30 := by
    unfold i; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le X 30) _
  have hi : i ≤ Y/30 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 30)).mpr (by linarith)
  have he : i+k = Y/30 := Nat.add_sub_of_le hi
  have hv : 30*(i+k) ≤ Y := by rw [he]; exact Nat.mul_div_le Y 30
  have hr : Y ≤ 30*(i+k)+30 := by
    rw [he]
    have e := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self (Y/30))
    linarith
  have h₀ := crest_short hu.le (show 30*i ≤ Y by linarith) (by linarith) ht
  have h₁ := crest_short hv le_rfl (by linarith) hr
  have h₂ := crest_lower (show 0 < i by unfold i; positivity) (show k ≤ i by linarith)
  calc
    _ ≤ crestValue (30*i) * Y^90 * 2^(39*k) := Nat.mul_le_mul_right _ h₀
    _ = crestValue (30*i) * 2^(39*k) * Y^90 := mul_right_comm _ _ _
    _ ≤ crestValue (30*(i+k)) * 2^31 * Y^90 := Nat.mul_le_mul_right _ h₂
    _ ≤ crestValue Y * Y^90 * 2^31 * Y^90 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)
    _ = _ := by rw [show (180:ℕ)=90+90 by norm_num,pow_add]; ac_rfl

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
