module

public import QuadProjection

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open ArithmeticFunction
open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

theorem quad_harmonic (j : ℕ) : slotH j ≤ (j:ℚ) ∧ (slotH j)^2 ≤ 2*(j:ℚ) := by
  induction j with
  | zero => norm_num [slotH]
  | succ j ih =>
    rw [slotH_step,Nat.cast_add,Nat.cast_one]
    have he : 1/((j:ℚ)+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℚ) j]
    refine ⟨add_le_add ih.1 he,?_⟩
    have hp : 0 ≤ 1/((j:ℚ)+1) := by positivity
    have hs : ((j:ℚ)+1)*(1/((j:ℚ)+1))=1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_right ih.1 hp,ih.2,hs,mul_le_mul_of_nonneg_right he hp,hp]

theorem quad_coef_price {h d q : ℕ} (hd : 0 < d) :
    |quadCoef h d| * ((↑(q*d:ℕ):ℚ)^2/4) ≤ (q:ℚ)^2*h/2 := by
  have hg : slotG h d ≤ slotH (h/d) :=
    sub_le_self _ (by positivity)
  have he := (pow_le_pow_left₀ (dual_G_pos hd) hg 2).trans (quad_harmonic _).2
  have hm : |(moebius d:ℚ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  have hv := (mul_le_of_le_one_left (sq_nonneg (slotG h d)) hm).trans he
  have ht : (↑(h/d):ℚ)*d ≤ h := by exact_mod_cast Nat.div_mul_le_self h d
  rw [quadCoef,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (slotG h d)),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) d),Nat.cast_mul]
  have hh : 0 < (d:ℚ) := by positivity
  have hw : |(moebius d:ℚ)| * slotG h d ^ 2 * d ≤ 2*h := by
    linarith only [mul_le_mul_of_nonneg_right hv hh.le,ht]
  rw [show |(moebius d:ℚ)| * slotG h d ^ 2 / d * ((q*d:ℚ)^2/4) =
    (q:ℚ)^2 * (|(moebius d:ℚ)| * slotG h d ^ 2 * d) / 4 by field_simp]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (q:ℚ))]

theorem quad_pulse_price {h q d : ℕ} (hq : 0 < q) (hd : 0 < d) (L N : ℕ) :
    |quadCoef h d * (phaseTriangle L N (fun x =>
      (↑(q*d:ℕ):ℚ)*↑(bPulse (q*d) x 0)) - (N:ℚ)^2)| ≤ (q:ℚ)^2*h/2 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (phase_triangle_pulse_bound (Nat.mul_pos hq hd) L N)
    (abs_nonneg _)).trans (quad_coef_price hd)


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
