module

public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
public import Topologies.ComplexExtensionTopology
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge

@[expose] public section

open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
  (GaussCanonicalRSC evalGaussRSC mkNegPseudoPrimeRSC mkNegPseudoPrimeRSC_eval)
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
  (gaussIntToComplex)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (spectralAbsorberA)

/-- Exact Pushforward of `GaussCanonicalRSC` Negative PseudoPrimes into `Complex`:
    `gaussIntToComplex` maps `mkNegPseudoPrimeRSC T orientPos` (`S = +-i * T`) directly
    onto the negative real coordinate `-T^2` in `Complex`. -/
theorem gaussIntToComplex_mkNegPseudoPrimeRSC (T : Nat) (orientPos : Bool) :
    gaussIntToComplex (evalGaussRSC (mkNegPseudoPrimeRSC T orientPos)) =
      -((T * T : Nat) : Complex) := by
  rw [mkNegPseudoPrimeRSC_eval T orientPos]
  simp [gaussIntToComplex]

/-- Spectral-Arithmetic Negative-Square Isomorphism:
    For any centered complex mode `z = s - 1/2`, its square `A = z * z` lies strictly
    on the negative real ray (`A.im = 0 /\ A.re < 0`) if and only if `z` is purely
    imaginary (`z.re = 0 /\ Ne z.im 0`)--matching `neg_pseudosquare_forces_pure_imag_sAmp`
    for discrete Negative PseudoPrimes `S = +-i * T`. -/
theorem spectral_absorber_neg_real_iff_pure_imag_root (z : Complex) :
    ((z * z).im = 0 /\ (z * z).re < 0) <-> (z.re = 0 /\ Ne z.im 0) := by
  apply Iff.intro
  . intro hA
    have h_im : z.re * z.im + z.im * z.re = 0 := by
      simpa [Complex.mul_im] using hA.1
    have h_re : z.re * z.re - z.im * z.im < 0 := by
      simpa [Complex.mul_re] using hA.2
    have h_prod : z.re * z.im = 0 := by linarith
    cases mul_eq_zero.mp h_prod with
    | inl h_re0 =>
      have h_im_ne : Ne z.im 0 := by
        intro h_im0
        rw [h_re0, h_im0] at h_re
        linarith
      exact And.intro h_re0 h_im_ne
    | inr h_im0 =>
      rw [h_im0] at h_re
      have h_nn : 0 <= z.re * z.re := mul_self_nonneg z.re
      linarith
  . intro hz
    have h_re0 := hz.1
    have h_im_ne := hz.2
    have h_im_pos : 0 < z.im * z.im := mul_self_pos.mpr h_im_ne
    apply And.intro
    . rw [Complex.mul_im, h_re0]; ring
    . rw [Complex.mul_re, h_re0]; linarith

/-- Direct `#122` `spectralAbsorberA` Critical-Line Isomorphism:
    Because `spectralAbsorberA z = 1/4 - z^2`, `spectralAbsorberA z` lies strictly on
    the real critical ray `(1/4, +infty)` if and only if `z` is a nonzero pure-imaginary
    mode (`s = 1/2 + i t` with `t != 0`). -/
theorem spectralAbsorberA_critical_line_isomorphism (z : Complex) :
    ((spectralAbsorberA z).im = 0 /\ (1 / 4 : Real) < (spectralAbsorberA z).re) <->
      (z.re = 0 /\ Ne z.im 0) := by
  rw [<- spectral_absorber_neg_real_iff_pure_imag_root z]
  unfold spectralAbsorberA
  rw [pow_two]
  simp only [Complex.sub_im, Complex.sub_re]
  have h14_im : ((1 / 4 : Complex)).im = 0 := by norm_num
  have h14_re : ((1 / 4 : Complex)).re = 1 / 4 := by norm_num
  rw [h14_im, h14_re]
  apply Iff.intro
  . intro h
    exact And.intro (by linarith) (by linarith)
  . intro h
    exact And.intro (by linarith) (by linarith)

end

#print axioms gaussIntToComplex_mkNegPseudoPrimeRSC
#print axioms spectral_absorber_neg_real_iff_pure_imag_root
#print axioms spectralAbsorberA_critical_line_isomorphism

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
