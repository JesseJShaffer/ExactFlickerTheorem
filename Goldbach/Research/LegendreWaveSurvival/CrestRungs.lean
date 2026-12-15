import Goldbach.Research.LegendreWaveSurvival.VerticalCrest

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-- A complete 30-slot factorial increment before division. -/
def stride (d i : ℕ) := (d*i+1).ascFactorial d

def riseNum (i : ℕ) := stride 30 i * stride 1 i
def riseDen (i : ℕ) := stride 15 i * stride 10 i * stride 6 i

def riseBase : ℕ := 15^15 * 10^10 * 6^6
def riseRate : ℕ := 1007769600000

theorem rise_ratio : riseBase * riseRate = 30^30 := by
  norm_num [riseBase,riseRate]

theorem stride_sandwich (d i : ℕ) :
    d^d * i^d ≤ stride d i ∧ stride d i ≤ d^d * (i+1)^d := by
  rw [← mul_pow,← mul_pow,Nat.mul_add_one]
  exact ⟨(Nat.pow_le_pow_left (Nat.le_succ _) d).trans (Nat.pow_succ_le_ascFactorial _ d),
    Nat.ascFactorial_le_pow_add _ d⟩

theorem rise_sandwich (i : ℕ) :
    (30^30*i^31 ≤ riseNum i ∧ riseNum i ≤ 30^30*(i+1)^31) ∧
    (riseBase*i^31 ≤ riseDen i ∧ riseDen i ≤ riseBase*(i+1)^31) := by
  have hn (a : ℕ) : 30^30*a^31 = 30^30*a^30*(1^1*a^1) := by ring
  have hd (a : ℕ) : riseBase*a^31 = 15^15*a^15*(10^10*a^10)*(6^6*a^6) := by
    unfold riseBase
    ring
  rw [hn,hn (i+1),hd,hd (i+1)]
  exact ⟨⟨Nat.mul_le_mul (stride_sandwich 30 i).1 (stride_sandwich 1 i).1,
    Nat.mul_le_mul (stride_sandwich 30 i).2 (stride_sandwich 1 i).2⟩,
    ⟨Nat.mul_le_mul (Nat.mul_le_mul (stride_sandwich 15 i).1 (stride_sandwich 10 i).1)
      (stride_sandwich 6 i).1,
    Nat.mul_le_mul (Nat.mul_le_mul (stride_sandwich 15 i).2 (stride_sandwich 10 i).2)
      (stride_sandwich 6 i).2⟩⟩

theorem factorial_stride (d i : ℕ) :
    (d*(i+1)).factorial = (d*i).factorial * stride d i := by
  rw [Nat.mul_add_one, stride, Nat.factorial_mul_ascFactorial]

theorem crest_parts (i : ℕ) :
    crestTop (30*i) = (30*i).factorial * (1*i).factorial ∧
    crestBase (30*i) = (15*i).factorial * (10*i).factorial * (6*i).factorial := by
  have h (a b : ℕ) (ha : 0 < a) (he : a*b = 30) : 30*i/a = b*i := by
    rw [← he,mul_assoc,Nat.mul_div_cancel_left _ ha]
  simp only [crestTop,crestBase,h 30 1 (by norm_num) (by norm_num),
    h 2 15 (by norm_num) (by norm_num), h 3 10 (by norm_num) (by norm_num),
    h 5 6 (by norm_num) (by norm_num),and_self]

theorem crest_step (i : ℕ) :
    crestValue (30*(i+1)) * riseDen i = crestValue (30*i) * riseNum i := by
  apply Nat.eq_of_mul_eq_mul_left (crestBase_pos (30*i))
  have ht : crestTop (30*(i+1)) = crestTop (30*i) * riseNum i := by
    rw [(crest_parts _).1,(crest_parts i).1,factorial_stride,factorial_stride,riseNum]
    exact mul_mul_mul_comm _ _ _ _
  have hb : crestBase (30*(i+1)) = crestBase (30*i) * riseDen i := by
    rw [(crest_parts _).2,(crest_parts i).2,factorial_stride,factorial_stride,
      factorial_stride,riseDen]
    rw [mul_mul_mul_comm (15*i).factorial, mul_mul_mul_comm]
  rw [mul_comm (crestValue (30*(i+1))),← mul_assoc,← hb,crest_eq,ht,← mul_assoc,crest_eq]

theorem crest_growth_step (i : ℕ) :
    crestValue (30*i)*riseRate*i^31 ≤ crestValue (30*(i+1))*(i+1)^31 ∧
    crestValue (30*(i+1))*i^31 ≤ crestValue (30*i)*riseRate*(i+1)^31 := by
  have he := crest_step i
  have hb : 0 < riseBase := by norm_num [riseBase]
  have h (a b : ℕ) : riseBase * (a * riseRate * b^31) = a * (30^30*b^31) := by
    rw [← rise_ratio]; ac_rfl
  have j (a b : ℕ) : riseBase * (a * b^31) = a * (riseBase*b^31) := by ac_rfl
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := rise_sandwich i
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hb
    rw [h,j]
    exact (Nat.mul_le_mul_left _ h₁).trans (he.symm.le.trans (Nat.mul_le_mul_left _ h₄))
  · apply Nat.le_of_mul_le_mul_left _ hb
    rw [h,j]
    exact (Nat.mul_le_mul_left _ h₃).trans (he.le.trans (Nat.mul_le_mul_left _ h₂))

/-- The denominator telescopes, so the cost does not grow with the number of waves. -/
theorem crest_growth {i : ℕ} (hi : 0 < i) (k : ℕ) :
    crestValue (30*i)*riseRate^k*i^31 ≤ crestValue (30*(i+k))*(i+k)^31 ∧
    crestValue (30*(i+k))*i^31 ≤ crestValue (30*i)*riseRate^k*(i+k)^31 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < i+k := by linarith
    have hb := pow_pos hp 31
    obtain ⟨h₁,h₂⟩ := crest_growth_step (i+k)
    rw [← add_assoc,pow_succ]
    constructor
    · calc
        _ = crestValue (30*i)*riseRate^k*i^31*riseRate := by rw [← mul_assoc, mul_right_comm _ riseRate]
        _ ≤ crestValue (30*(i+k))*(i+k)^31*riseRate := Nat.mul_le_mul_right _ ih.1
        _ = crestValue (30*(i+k))*riseRate*(i+k)^31 := mul_right_comm _ _ _
        _ ≤ _ := h₁
    · apply Nat.le_of_mul_le_mul_right _ hb
      calc
        _ = crestValue (30*(i+k+1))*(i+k)^31*i^31 := mul_right_comm _ _ _
        _ ≤ crestValue (30*(i+k))*riseRate*(i+k+1)^31*i^31 := Nat.mul_le_mul_right _ h₂
        _ = crestValue (30*(i+k))*i^31*(riseRate*(i+k+1)^31) := by
          rw [mul_assoc _ riseRate, mul_right_comm]
        _ ≤ crestValue (30*i)*riseRate^k*(i+k)^31*(riseRate*(i+k+1)^31) :=
          Nat.mul_le_mul_right _ ih.2
        _ = _ := by rw [mul_right_comm _ ((i+k)^31), ← mul_assoc _ riseRate, ← mul_assoc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
