module

public import ExteriorUnitRecovery

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Each binary level reads a complete set of physical multipliers. -/
def dyadicAverage (i : ℕ) (F : ℕ → ℚ) : ℚ :=
  ((2 : ℚ)^i)⁻¹ * ∑ t ∈ Finset.range (2^i), F (2^i+t)

def dyadicBox (i j : ℕ) (F : ℕ → ℚ) : ℚ :=
  dyadicAverage i fun a => dyadicAverage j fun b => F (a*b)

def dyadicAdjacent (K : ℕ) (F : ℕ → ℚ) : ℚ :=
  dyadicBox K 0 F + ∑ i ∈ Finset.range K, (dyadicBox i (K-i) F - dyadicBox (i+1) (K-i) F)

def dyadicStep (Z d : ℕ) : ℕ := Nat.log 2 (Z/d) + 1

def dyadicShift (Z d : ℕ) (T : ℕ → ℚ) : ℚ :=
  T d - dyadicAdjacent (dyadicStep Z d) (fun n => (n : ℚ)*T (d*n))

theorem dyadic_constant (i : ℕ) (C : ℚ) : dyadicAverage i (fun _ => C) = C := by
  simp only [dyadicAverage, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

theorem dyadic_difference (i : ℕ) (F G : ℕ → ℚ) :
    dyadicAverage i (fun a => F a - G a) = dyadicAverage i F - dyadicAverage i G := by
  simp only [dyadicAverage,Finset.sum_sub_distrib,mul_sub]

/-- The two factors may have different additive offsets. -/
theorem dyadic_pair_affine (K : ℕ) (C : ℚ) (F f g : ℕ → ℚ)
    (h : ∀ a b : ℕ, 0 < a → 0 < b → F (a*b) = C - f a - g b) :
    dyadicAdjacent K F = C - f 1 - g 1 := by
  have hb (i j : ℕ) : dyadicBox i j F = C - dyadicAverage i f - dyadicAverage j g := by
    have h0 : dyadicBox i j F =
        dyadicAverage i (fun a => dyadicAverage j (fun b => C - f a - g b)) := by
      unfold dyadicBox dyadicAverage
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      exact h _ _ (by positivity) (by positivity)
    rw [h0]
    simp_rw [dyadic_difference j (fun _ => C - f _) g, dyadic_constant]
    rw [dyadic_difference i (fun a => C - f a) (fun _ => dyadicAverage j g),
        dyadic_difference i (fun _ => C) f,dyadic_constant,dyadic_constant]
  have ht : (∑ i ∈ Finset.range K, (dyadicBox i (K-i) F - dyadicBox (i+1) (K-i) F)) =
      dyadicAverage K f - dyadicAverage 0 f := by
    rw [← Finset.sum_range_sub (fun i => dyadicAverage i f)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb, hb]
    ring
  have hz (a : ℕ → ℚ) : dyadicAverage 0 a = a 1 := by simp [dyadicAverage]
  rw [dyadicAdjacent,ht,hb,hz,hz]
  ring

theorem dyadic_shift_exact (Z d : ℕ) (T f : ℕ → ℚ)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (h : ∀ n : ℕ, 0 < n → (n : ℚ)*T (d*n) = T d - f n) :
    dyadicShift Z d T = 0 := by
  have hz : f 1 = 0 := by simpa using hf 1 1 (by norm_num) (by norm_num)
  unfold dyadicShift
  rw [dyadic_pair_affine _ (T d) _ f f (by
    intro a b ha hb
    rw [h _ (Nat.mul_pos ha hb),hf a b ha hb]
    ring),hz]
  ring

theorem dyadic_step_range {Z d : ℕ} (hd : 1 ≤ d) (hz : d ≤ Z) :
    Z < d*2^dyadicStep Z d ∧ d*2^dyadicStep Z d ≤ 2*Z := by
  have hl := Nat.lt_pow_succ_log_self Nat.one_lt_two (Z/d)
  have hu := Nat.pow_log_le_self 2 (show Z/d ≠ 0 from Nat.ne_of_gt
    ((Nat.le_div_iff_mul_le hd).mpr (show 1*d ≤ Z by simpa using hz)))
  rw [dyadicStep]
  refine ⟨?_,?_⟩
  · rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp hl
  · rw [pow_succ]
    have h0 := (Nat.le_div_iff_mul_le hd).mp hu
    nlinarith

theorem dyadic_partner_window {Z d i j a b : ℕ} (hd : 1 ≤ d) (hz : d ≤ Z)
    (hij : dyadicStep Z d ≤ i+j) (hij' : i+j ≤ dyadicStep Z d + 1)
    (ha : a < 2^i) (hb : b < 2^j) :
    Z < d*((2^i+a)*(2^j+b)) ∧ d*((2^i+a)*(2^j+b)) < 16*Z := by
  obtain ⟨hl,hu⟩ := dyadic_step_range hd hz
  constructor
  · refine hl.trans_le (Nat.mul_le_mul_left _ ?_)
    refine (Nat.pow_le_pow_right (by norm_num : 0 < 2) hij).trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · have ht : (2^i+a)*(2^j+b) < 4*2^(i+j) := by
      rw [pow_add]
      have hp := Nat.mul_lt_mul_of_lt_of_lt (show 2^i+a < 2*2^i by linarith)
        (show 2^j+b < 2*2^j by linarith)
      nlinarith
    have ht' := Nat.pow_le_pow_right (by norm_num : 0 < 2) hij'
    rw [pow_succ] at ht'
    have h0 := Nat.mul_lt_mul_of_pos_left ht hd
    nlinarith [Nat.mul_le_mul_left d ht']

/-- Shift length exponent h = (2-m)/4 on the extended terminal axis. -/
theorem dyadic_shift_reserve {m a b : ℚ} (hm : 1 ≤ m) (ha : 0 ≤ a)
    (hle : 9*m+8*a < 10) (hb : b ≤ m/2) :
    let t := m+a-1
    let h := (2-m)/4
    0 < h ∧ h ≤ m/4 ∧ t+1/2-3*m/4 < 0 ∧ t-(2-m-a)/2 < 0 ∧
    t-h/2 < 0 ∧ t+(1+h+b)/4-(m+a)/2 < 0 ∧
    t+(b-(2-m-a)-h)/4 < 0 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

