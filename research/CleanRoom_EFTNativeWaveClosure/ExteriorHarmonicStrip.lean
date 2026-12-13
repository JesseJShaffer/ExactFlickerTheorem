module

public import ExteriorDyadicWindow

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def reciprocalMass (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.Ioc 0 n, 1 / (j : ℚ)

theorem reciprocal_segment {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    ((n:ℚ)-m)/n ≤ reciprocalMass n - reciprocalMass m ∧
      reciprocalMass n - reciprocalMass m ≤ ((n:ℚ)-m)/m := by
  have he : reciprocalMass n - reciprocalMass m =
      ∑ j ∈ Finset.Ioc m n, 1/(j:ℚ) := by
    unfold reciprocalMass
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) h, add_sub_cancel_left]
  have hc (v : ℕ) : (∑ _j ∈ Finset.Ioc m n, 1/(v:ℚ)) = ((n:ℚ)-m)/v := by
    rw [Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub h]
    ring
  rw [he,← hc m,← hc n]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hi).1)
      (by exact_mod_cast (Finset.mem_Ioc.mp hi).2)
  · apply Finset.sum_le_sum
    intro i hi
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m from hm))
      (by exact_mod_cast (Finset.mem_Ioc.mp hi).1.le)

private theorem harmonic_full_steps {b M : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ M) (t : ℕ) (ht : M ≤ t) :
    reciprocalMass (b*M) - reciprocalMass M ≤ reciprocalMass (b*t) - reciprocalMass t ∧
    reciprocalMass (b*t) - reciprocalMass t ≤
      reciprocalMass (b*M) - reciprocalMass M + 1/(M:ℚ) - 1/(t:ℚ) := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have h0 : 0 < t := hm.trans ht
    have h1 := reciprocal_segment (show 1 ≤ b*t from Nat.mul_pos hb h0)
      (Nat.mul_le_mul_left b (Nat.le_succ t))
    have h2 : reciprocalMass (t+1) = reciprocalMass t + 1/((t:ℚ)+1) := by
      simp only [reciprocalMass,Finset.sum_Ioc_succ_top (Nat.zero_le t),Nat.cast_add,Nat.cast_one]
    have h3 : ((↑(b*(t+1)):ℚ)-↑(b*t))/↑(b*(t+1)) = 1/((t:ℚ)+1) := by
      push_cast
      field_simp
      ring
    have h4 : ((↑(b*(t+1)):ℚ)-↑(b*t))/↑(b*t) = 1/(t:ℚ) := by
      push_cast
      field_simp
      ring
    rw [h3,h4] at h1
    rw [h2,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

/-- Clipping after any complete block fits into the same interval
of width 1/M as the complete blocks. -/
theorem harmonic_digit_strip {b M n : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ M) (hn : M*b ≤ n) :
    reciprocalMass (b*M) - reciprocalMass M ≤ reciprocalMass n - reciprocalMass (n/b) ∧
    reciprocalMass n - reciprocalMass (n/b) ≤
      reciprocalMass (b*M) - reciprocalMass M + 1/(M:ℚ) := by
  let t := n/b
  have ht : M ≤ t := (Nat.le_div_iff_mul_le hb).mpr hn
  have ht0 : 0 < t := hm.trans ht
  have h := harmonic_full_steps hb hm t ht
  have hlo : b*t ≤ n := Nat.mul_div_le n b
  have hhi : n < b*(t+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self t)
  have h1 := reciprocal_segment (Nat.mul_pos hb ht0) hlo
  have h2 : (0:ℚ) ≤ ((n:ℚ)-↑(b*t))/n :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)) (by positivity)
  have h3 : ((n:ℚ)-↑(b*t))/↑(b*t) ≤ 1/(t:ℚ) := by
    push_cast
    have h4 : (n:ℚ) ≤ b*((t:ℚ)+1) := by exact_mod_cast hhi.le
    field_simp
    linarith
  change _ ≤ reciprocalMass n - reciprocalMass t ∧ reciprocalMass n - reciprocalMass t ≤ _
  constructor <;> linarith

theorem harmonic_double_step {V M d a b : ℕ} (hm : 1 ≤ M) (hd : 1 ≤ d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : M*(d*(a*b)) ≤ V) :
    |reciprocalMass (V/(d*(a*b))) -
     (reciprocalMass (V/(d*a)) + reciprocalMass (V/(d*b)) - reciprocalMass (V/d))| ≤
      1/(M:ℚ) := by
  have h0 : M*b ≤ V/(d*a) := (Nat.le_div_iff_mul_le (Nat.mul_pos hd ha)).mpr
    (by rw [show M*b*(d*a) = M*(d*(a*b)) by ac_rfl]; exact hv)
  have h1 : M*b ≤ V/d := h0.trans (Nat.div_le_div_left
    (Nat.le_mul_of_pos_right d ha) hd)
  have h2 := harmonic_digit_strip hb hm h0
  have h3 := harmonic_digit_strip hb hm h1
  rw [Nat.div_div_eq_div_mul,mul_assoc] at h2
  rw [Nat.div_div_eq_div_mul] at h3
  rw [abs_le]
  constructor <;> linarith


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

