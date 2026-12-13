module

public import ExteriorMovingWindow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
@[expose] public section

private theorem jump_partner {s d : ℕ} (hd : 1 ≤ d) (hs : d ≤ s) (T T' : ℕ → ℚ)
    (he : ∀ m, s < m → m < 16*s → T m = T' m) :
    dyadicShift s d T - dyadicShift s d T' = T d - T' d := by
  let K := dyadicStep s d
  let F (n : ℕ) := (n:ℚ) * T (d*n)
  let G (n : ℕ) := (n:ℚ) * T' (d*n)
  have hb (i j : ℕ) (hl : K ≤ i+j) (hu : i+j ≤ K+1) :
      dyadicBox i j F = dyadicBox i j G := by
    unfold dyadicBox dyadicAverage
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    dsimp only
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨h1,h2⟩ := dyadic_partner_window hd hs hl hu
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
    unfold F G
    rw [he _ h1 h2]
  have h : dyadicAdjacent K F = dyadicAdjacent K G := by
    rw [dyadicAdjacent,dyadicAdjacent,hb K 0 (by simp) (by simp)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hv := Nat.add_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hi))
    rw [hb i (K-i) (by linarith) (by linarith),hb (i+1) (K-i) (by linarith) (by linarith)]
  change T d - dyadicAdjacent K F - (T' d - dyadicAdjacent K G) = _
  rw [h]
  ring

/-- At the step from i to i+1 the old head cancels on the same column.
A change anywhere outside the displayed interval has exactly zero effect. -/
theorem moving_jump_local (i : ℕ) (T T' : ℕ → ℚ)
    (he : ∀ m, i < m → m < 16*(i+1) → T m = T' m) :
    movingCalibration (i+1) T - movingCalibration i T =
    movingCalibration (i+1) T' - movingCalibration i T' := by
  let mu := (ArithmeticFunction.moebius : ArithmeticFunction ℚ)
  have ha (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i+1) :
      movingCalibration j T - movingCalibration j T' =
      ∑ d ∈ Finset.Icc 1 j, mu d * (T d - T' d) := by
    rw [movingCalibration,movingCalibration,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hd
    rw [← mul_sub,jump_partner h1 h2 T T' (fun m hm hu =>
      he m (hj.trans_lt hm) (hu.trans_le (Nat.mul_le_mul_left 16 hj')))]
  have h0 := ha i le_rfl (Nat.le_succ i)
  have h1 := ha (i+1) (Nat.le_succ i) le_rfl
  have hb : (∑ d ∈ Finset.Icc 1 i, mu d * (T d - T' d)) =
      ∑ d ∈ Finset.Icc 1 (i+1), mu d * (T d - T' d) := by
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc_right (Nat.le_succ _)
    · intro d hd he'
      obtain ⟨hx,hy⟩ := Finset.mem_Icc.mp hd
      have h : i < d := lt_of_not_ge fun ht => he' (Finset.mem_Icc.mpr ⟨hx,ht⟩)
      rw [he d h (by linarith),sub_self,mul_zero]
  linarith

theorem moving_affine_zero (i : ℕ) (T f : ℕ → ℚ)
    (hf : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (ht : ∀ d n : ℕ, 0 < d → 0 < n → (n:ℚ)*T (d*n) = T d - f n / d) :
    movingCalibration i T = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  have h := dyadic_shift_exact i d T (fun n => f n / d)
    (by intro a b ha hb; rw [hf a b ha hb,add_div]) (fun n hn => ht d n (Finset.mem_Icc.mp hd).1 hn)
  rw [h,mul_zero]

/-- The active step forces a physical quotient short of the moving threshold. -/
theorem moving_quotient_cap {s m l R b U : ℕ} (hs : s ≤ m) (hr : R < b)
    (hx : m*l*b ≤ U) : s*l*(R+1) ≤ U :=
  (Nat.mul_le_mul (Nat.mul_le_mul_right l hs) hr).trans hx

/-- The actual floor permits an exact power comparison, even in the last slot. -/
theorem moving_quotient_power {s m l R b N U : ℕ} (hs : s ≤ m) (hr : R < b)
    (hx : m*l*b ≤ U) (hl : 1 ≤ l) (hn : 1 ≤ s)
    (hcut : N^159 < (R+1)^140 * s^120) :
    N^159 * s^20 * l^140 < U^140 := by
  have hp := moving_quotient_cap hs hr hx
  calc
    _ < (R+1)^140 * s^120 * s^20 * l^140 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hcut
        (by positivity)) (by positivity)
    _ = (s*l*(R+1))^140 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hp _

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
