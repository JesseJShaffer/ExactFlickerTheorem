module

public import RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge

@[expose] public section

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (spectralAbsorberA)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
  (spectral_absorber_neg_real_iff_pure_imag_root)

/-- Complete GRH Three-Regime Absorber Trichotomy on `A = z * z` (`z = s - 1/2 != 0`):
    1. Critical-Line Zeros (`z.re = 0, z.im != 0`) <-> `A.im = 0 /\ A.re < 0` (Negative PseudoPrime ray).
    2. Off-Line Complex Zeros (`z.re != 0, z.im != 0`) <-> `Ne A.im 0` (Complex shear off real axis).
    3. Landau-Siegel Exceptional Real Candidates (`z.re != 0, z.im = 0`) <-> `A.im = 0 /\ 0 < A.re`. -/
theorem grh_absorber_three_regime_classification (z : Complex) :
    let A : Complex := z * z
    ((z.re = 0 /\ Ne z.im 0) <-> (A.im = 0 /\ A.re < 0)) /\
    ((Ne z.re 0 /\ Ne z.im 0) <-> Ne A.im 0) /\
    ((Ne z.re 0 /\ z.im = 0) <-> (A.im = 0 /\ 0 < A.re)) := by
  intro A
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact (spectral_absorber_neg_real_iff_pure_imag_root z).symm
  . apply Iff.intro
    . intro h_off h_im0
      have h_im : 2 * (z.re * z.im) = 0 := by
        have h_raw : z.re * z.im + z.im * z.re = 0 := by simpa [A, Complex.mul_im] using h_im0
        linarith
      have h_prod : z.re * z.im = 0 := by linarith
      cases mul_eq_zero.mp h_prod with
      | inl h0 => exact h_off.1 h0
      | inr h0 => exact h_off.2 h0
    . intro h_im_ne
      apply And.intro
      . intro h_re0; apply h_im_ne; simp [A, Complex.mul_im, h_re0]
      . intro h_im0; apply h_im_ne; simp [A, Complex.mul_im, h_im0]
  . apply Iff.intro
    . intro h_sieg
      have h_pos : 0 < z.re * z.re := mul_self_pos.mpr h_sieg.1
      apply And.intro
      . rw [Complex.mul_im, h_sieg.2]; ring
      . rw [Complex.mul_re, h_sieg.2]; linarith
    . intro h_posA
      have h_im_raw : z.re * z.im + z.im * z.re = 0 := by
        simpa [A, Complex.mul_im] using h_posA.1
      have h_re_raw : 0 < z.re * z.re - z.im * z.im := by
        simpa [A, Complex.mul_re] using h_posA.2
      have h_prod : z.re * z.im = 0 := by linarith
      cases mul_eq_zero.mp h_prod with
      | inl h_re0 =>
        rw [h_re0] at h_re_raw
        have h_nn : 0 <= z.im * z.im := mul_self_nonneg z.im
        linarith
      | inr h_im0 =>
        have h_re_ne : Ne z.re 0 := by
          intro h_re0; rw [h_re0, h_im0] at h_re_raw; linarith
        exact And.intro h_re_ne h_im0

/-- Siegel-Window Quarter-Interval Bound:
    Every Landau-Siegel real candidate `s = 1/2 + u` with `0 < |u| < 1/2` (`z = (u : Complex)`)
    maps strictly into the bounded positive absorber interval `0 < A.re < 1/4`
    (equivalently `0 < (spectralAbsorberA z).re < 1/4` with imaginary part `0`). -/
theorem siegel_candidate_maps_to_open_quarter_interval (u : Real)
    (hu_ne : Ne u 0) (hu_abs : abs u < 1 / 2) :
    let z : Complex := (u : Complex)
    let A : Complex := z * z
    A.im = 0 /\ 0 < A.re /\ A.re < 1 / 4 /\
    (spectralAbsorberA z).im = 0 /\ 0 < (spectralAbsorberA z).re /\ (spectralAbsorberA z).re < 1 / 4 := by
  intro z A
  have hu_pos : 0 < u * u := mul_self_pos.mpr hu_ne
  have h_bounds := abs_lt.mp hu_abs
  have hu_lt : u * u < 1 / 4 := by nlinarith
  have hA_im : A.im = 0 := by simp [A, z, Complex.mul_im]
  have hA_re : A.re = u * u := by simp [A, z, Complex.mul_re]
  have h14_im : ((1 / 4 : Complex)).im = 0 := by norm_num
  have h14_re : ((1 / 4 : Complex)).re = 1 / 4 := by norm_num
  have hsp_im : (spectralAbsorberA z).im = 0 := by
    unfold spectralAbsorberA; rw [pow_two, Complex.sub_im, h14_im, hA_im]; ring
  have hsp_re : (spectralAbsorberA z).re = 1 / 4 - u * u := by
    unfold spectralAbsorberA; rw [pow_two, Complex.sub_re, h14_re, hA_re]
  refine And.intro hA_im (And.intro ?_ (And.intro ?_ (And.intro hsp_im (And.intro ?_ ?_))))
  . linarith
  . linarith
  . linarith
  . linarith

/-- Non-Oscillation & Strict Positivity of Folded Mellin Kernel Terms on the Siegel Ray (`A > 0`):
    On `A_re > 0` and `halfLogT > 0` (`t > 1`), every degree-`k` power-series summand
    `A_re^k * halfLogT^(2k) / (2k)!` of `cosh(z/2 * log t)` is strictly positive (zero sign oscillation). -/
theorem siegel_positive_absorber_mellin_term_pos (A_re halfLogT : Real)
    (hA : 0 < A_re) (hL : 0 < halfLogT) (k : Nat) :
    0 < (A_re ^ k * halfLogT ^ (2 * k)) / ((Nat.factorial (2 * k) : Nat) : Real) := by
  have h1 : 0 < A_re ^ k := pow_pos hA k
  have h2 : 0 < halfLogT ^ (2 * k) := pow_pos hL (2 * k)
  have h_fact : (0 : Real) < ((Nat.factorial (2 * k) : Nat) : Real) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
  exact div_pos (mul_pos h1 h2) h_fact

/-- Unified GRH Bilateral Zero-Exclusion Certificate Consumer:
    If the bilateral carrier `LambdaChi(z) * LambdaBar(z)` decomposes on `A = z * z` into a
    finite screened Lighthouse/Theta spine `Spine(A)` plus quadrupole/tail remainder `Err(A)`
    satisfying strict reverse-triangle dominance `norm (Err A) < norm (Spine A)`, then NEITHER
    `LambdaChi(z)` NOR `LambdaBar(z)` can vanish at `z`. -/
theorem grh_bilateral_zero_excluded_of_strict_spine_margin
    (LambdaChi LambdaBar Spine Err : Complex -> Complex) (z : Complex)
    (h_decomp : LambdaChi z * LambdaBar z = Spine (z * z) + Err (z * z))
    (h_strict : norm (Err (z * z)) < norm (Spine (z * z))) :
    Ne (LambdaChi z) 0 /\ Ne (LambdaBar z) 0 := by
  have h_prod_ne : Ne (LambdaChi z * LambdaBar z) 0 := by
    intro h_zero
    have h_eq_neg : Err (z * z) = -Spine (z * z) := by
      have h_sum : Spine (z * z) + Err (z * z) = 0 := h_decomp.symm.trans h_zero
      exact eq_neg_of_add_eq_zero_right h_sum
    have h_norm_eq : norm (Err (z * z)) = norm (Spine (z * z)) := by
      rw [h_eq_neg, norm_neg]
    rw [h_norm_eq] at h_strict
    exact lt_irrefl (norm (Spine (z * z))) h_strict
  exact mul_ne_zero_iff.mp h_prod_ne

end

#print axioms grh_absorber_three_regime_classification
#print axioms siegel_candidate_maps_to_open_quarter_interval
#print axioms siegel_positive_absorber_mellin_term_pos
#print axioms grh_bilateral_zero_excluded_of_strict_spine_margin

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge
