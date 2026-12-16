import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge

variable {b C : ℚ} {h K : ℕ}

theorem shear_slide (F : ℕ → ℚ) (h i : ℕ) :
    (∑ j ∈ range h, F (i+1+j)) - ∑ j ∈ range h, F (i+j) =
      F (i+h) - F i := by
  rw [← sum_sub_distrib]
  simpa only [Nat.add_zero,show ∀ j : ℕ, i+1+j = i+(j+1) from fun j => by ac_rfl] using
    sum_range_sub (fun j => F (i+j)) h

theorem bounded_abel (w g : ℕ → ℚ)
    (hw : ∀ i ≤ K, |w i| ≤ b) (hg : ∀ i ≤ K, |g i| ≤ C)
    (hd : ∀ i < K, g (i+1) ≤ g i)
    (hs : (0 ≤ g 0 ∧ 0 ≤ g K) ∨ (g 0 ≤ 0 ∧ g K ≤ 0)) :
    |∑ i ∈ range K, (w (i+1)-w i)*g i| ≤ 2*b*C := by
  have he : ∑ i ∈ range K, (w (i+1)-w i)*g i =
      w K*g K - w 0*g 0 + ∑ i ∈ range K, w (i+1)*(g i - g (i+1)) := by
    rw [shell_abel_summation_by_parts_Q (fun i => w (i+1)-w i) g K]
    simp only [sum_range_sub,shellForwardDiff]
    have H : ∑ i ∈ range K, (w (i+1)-w 0)*(g (i+1)-g i) =
        w 0 * (g 0-g K) - ∑ i ∈ range K, w (i+1)*(g i-g (i+1)) := by
      rw [← sum_range_sub' g K,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [H]
    ring
  have hb := (abs_nonneg _).trans (hw 0 (Nat.zero_le K))
  have hc : |∑ i ∈ range K, w (i+1)*(g i - g (i+1))| ≤ b*(g 0-g K) := by
    rw [← sum_range_sub' g K,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have h := hd i (mem_range.mp hi)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right (hw _ (mem_range.mp hi)) (sub_nonneg.mpr h)
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hc).trans ?_)
  rw [abs_mul,abs_mul]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hw K le_rfl) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hw 0 (Nat.zero_le _)) (abs_nonneg _))) le_rfl) ?_
  rcases hs with h|h
  · rw [abs_of_nonneg h.1,abs_of_nonneg h.2]
    linarith only [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hg 0 (Nat.zero_le _))) hb]
  · rw [abs_of_nonpos h.1,abs_of_nonpos h.2]
    linarith only [mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (hg K le_rfl)) hb]

/-- Slide the whole h-cell shadow. Only the two ends enter the variation charge. -/
theorem shift_abel (F g : ℕ → ℚ) (h : ℕ) (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1/4)
    (hg : ∀ i ≤ K, |g i| ≤ C) (hd : ∀ i < K, g (i+1) ≤ g i)
    (hs : (0 ≤ g 0 ∧ 0 ≤ g K) ∨ (g 0 ≤ 0 ∧ g K ≤ 0)) :
    |∑ i ∈ range K, (F (i+h)-F i)*g i| ≤ h*C/4 := by
  let w := fun i => ∑ j ∈ range h, F (i+j)
  have hw : ∀ i ≤ K, |w i - (h:ℚ)/8| ≤ (h:ℚ)/8 := by
    intro i _
    have h0 : 0 ≤ w i := sum_nonneg fun _ _ => (hf _).1
    have h1 : w i ≤ ∑ _j ∈ range h, (1:ℚ)/4 := sum_le_sum fun _ _ => (hf _).2
    rw [sum_const,card_range,nsmul_eq_mul] at h1
    rw [abs_le]
    constructor <;> linarith only [h0,h1]
  have he := bounded_abel (fun i => w i - h/8) g hw hg hd hs
  simp only [sub_sub_sub_cancel_right,w,shear_slide] at he
  exact he.trans_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
