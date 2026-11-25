module

public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Algebra.Polynomial.Splits

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

@[expose] public section

/-!
# Centered Absorber Functions, Hermite-Poulain Rolle Preservation & Log-Slope Shift Identities

Provides the clean algebraic and polynomial foundation for Stage 10 `GRH23`:
1. Centered `xiZ z = completedXiAbsorber (1/4 + z^2)`, `charZ q chi z`, and `realCharZ D chiZ eps z`
   with exact real-symmetry, entireness, non-vanishing, and critical-line equivalence (`AllZerosReal`);
2. Unconditional Hermite-Poulain Rolle preservation (`P |-> P - c * P'` for `c != 0`) and iterated
   second-order polynomial heat-flow operator `(1 - (s/N) D^2)^N` for all hyperbolic real polynomials;
3. Exact radial log-slope `t`-invariance and `2*t` second-derivative shift for general `C^1`/`C^2` kernels.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Centered Riemann Xi function `Xi(z) = completedXiAbsorber (1/4 + z^2) = xi(1/2 + i z)`
    whose critical-line zeros lie strictly on the real axis (`z.im = 0`). -/
noncomputable def xiZ (z : ℂ) : ℂ :=
  completedXiAbsorber (1 / 4 + z ^ 2)

/-- Centered self-dual Dirichlet pair function
    `Xi_chi(z) = generalCharAbsorber q chi (1/2 + i z) * generalCharAbsorber q chi^-1 (1/2 + i z)`. -/
noncomputable def charZ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  generalCharAbsorber q χ ((1 / 2 : ℂ) + Complex.I * z) *
    generalCharAbsorber q χ⁻¹ ((1 / 2 : ℂ) + Complex.I * z)

/-- Centered real primitive Dirichlet character absorber `completedCharAbsorber D chiZ eps (1/4 + z^2)`. -/
noncomputable def realCharZ (D : ℕ) (χZ : ℤ → ℤ) (ε : CharParity) (z : ℂ) : ℂ :=
  completedCharAbsorber D χZ ε (1 / 4 + z ^ 2)

/-- de Bruijn-Newman heat-flow kernel `Phi_t(u) = exp(t * u^2) * Phi(u)`. -/
noncomputable def heatFlowKernel (Phi : ℝ → ℝ) (t u : ℝ) : ℝ :=
  Real.exp (t * u ^ 2) * Phi u

/-- Logarithm of the heat-flow kernel `L_t(u) = log(exp(t * u^2) * Phi(u))`. -/
noncomputable def heatFlowLogKernel (Phi : ℝ → ℝ) (t u : ℝ) : ℝ :=
  Real.log (heatFlowKernel Phi t u)

/-- Global real-rootedness predicate `AllZerosReal F` (`z.im = 0` for every complex zero of `F`). -/
def AllZerosReal (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, F z = 0 → z.im = 0

/-- One-step Hermite-Poulain differential operator `P |-> P - c * P'`. -/
noncomputable def hermitePoulainStep (c : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P - Polynomial.C c * Polynomial.derivative P

-- ============================================================================
-- SECTION 2: CENTERED `xiZ` & `charZ` REAL-SYMMETRY AND RH / GRH EQUIVALENCE
-- ============================================================================

private theorem jensenLimitFn_realSymm (γ : ℕ → ℝ) (w : ℂ) :
    jensenLimitFn γ (starRingEnd ℂ w) = starRingEnd ℂ (jensenLimitFn γ w) := by
  unfold jensenLimitFn
  by_cases hs : Summable (fun k : ℕ => ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k)
  · have hmap := (hs.hasSum.map (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
    change _ = (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom (∑' k : ℕ, ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * w ^ k)
    rw [← hmap]
    refine tsum_congr fun k => ?_
    simp
  · have hs_conj : ¬ Summable (fun k : ℕ => ((γ k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * (starRingEnd ℂ w) ^ k) := by
      intro hsc
      have hmap := hsc.hasSum.map (starRingEnd ℂ : ℂ →+* ℂ).toAddMonoidHom Complex.continuous_conj
      refine hs (hmap.summable.congr fun k => ?_)
      simp
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs_conj, map_zero]

private theorem xiPolyaJensenGamma_summable_all (R : ℝ) (hR : 0 < R) :
    Summable (fun k : ℕ => |xiPolyaJensenGamma k| * R ^ k / (Nat.factorial k : ℝ)) := by
  have hs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series ((Real.sqrt R : ℝ) : ℂ)).2.summable
  have hre := (Complex.reCLM.hasSum hs.hasSum).summable
  refine hre.congr fun k => ?_
  have hpos := (xiPolyaJensenGamma_pos_and_raw_moments_logConvex k).2.1
  have hpow : (((Real.sqrt R : ℝ) : ℂ) ^ (2 * k)) = ((R ^ k : ℝ) : ℂ) := by
    rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, ← Complex.ofReal_pow]
  change (((xiPolyaJensenGamma k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * (((Real.sqrt R : ℝ) : ℂ) ^ (2 * k))).re = _
  rw [hpow, show ((xiPolyaJensenGamma k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * ((R ^ k : ℝ) : ℂ) =
      ((xiPolyaJensenGamma k * R ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, abs_of_pos hpos]

/-- Centered `xiZ` satisfies real-symmetry, equals `jensenLimitFn xiPolyaJensenGamma (-z^2)`,
    is entire and nonzero at `I/2`, and `AllZerosReal xiZ <-> RiemannHypothesisTarget`. -/
theorem xiZ_realSymm_and_critical_eq :
    (∀ z : ℂ, xiZ (starRingEnd ℂ z) = starRingEnd ℂ (xiZ z)) ∧
    (∀ z : ℂ, xiZ z = jensenLimitFn xiPolyaJensenGamma (-z ^ 2)) ∧
    Differentiable ℂ xiZ ∧
    xiZ (Complex.I / 2) ≠ 0 ∧
    (AllZerosReal xiZ ↔ RiemannHypothesisTarget) := by
  have hser : ∀ z : ℂ, xiZ z = jensenLimitFn xiPolyaJensenGamma (-z ^ 2) := fun z => by
    unfold xiZ jensenLimitFn
    have hA : (1 / 4 : ℂ) + z ^ 2 = (1 / 4 : ℂ) - (Complex.I * z) ^ 2 := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [hA, ← (completedXiAbsorber_eq_polyaIntegral_and_gamma_series (Complex.I * z)).2.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [pow_mul, show (Complex.I * z) ^ 2 = -z ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
  have hsymm : ∀ z : ℂ, xiZ (starRingEnd ℂ z) = starRingEnd ℂ (xiZ z) := fun z => by
    rw [hser, hser, show -(starRingEnd ℂ z) ^ 2 = starRingEnd ℂ (-z ^ 2) by simp [map_neg, map_pow]]
    exact jensenLimitFn_realSymm xiPolyaJensenGamma (-z ^ 2)
  have hdiff : Differentiable ℂ xiZ := by
    rw [show xiZ = fun z => jensenLimitFn xiPolyaJensenGamma (-z ^ 2) from funext hser]
    exact (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz xiPolyaJensenGamma_summable_all).1.comp
      (differentiable_id.pow 2).neg
  have hxi0_ne : completedXiAbsorber 0 ≠ 0 := by
    have h0 : xiUnitDiskH 0 = 1 / 2 := xiUnitDiskH_origin_and_circle_ray.1
    change completedXiAbsorber (-0 / (1 - 0) ^ 2) = 1 / 2 at h0
    rw [neg_zero, zero_div] at h0
    rw [h0]; norm_num
  have hne0 : xiZ (Complex.I / 2) ≠ 0 := by
    unfold xiZ
    rw [show (1 / 4 : ℂ) + (Complex.I / 2) ^ 2 = 0 by rw [div_pow, Complex.I_sq]; norm_num]
    exact hxi0_ne
  have heqv : AllZerosReal xiZ ↔ RiemannHypothesisTarget := by
    constructor
    · intro hall s hz h0 h1
      have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
      have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; exact lt_irrefl 1 h1
      let z : ℂ := -Complex.I * (s - 1 / 2)
      have hcomp0 : completedRiemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero hs0] at hz
        exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h0)
      have hz0 : xiZ z = 0 := by
        unfold xiZ
        have hsq : (1 / 4 : ℂ) + z ^ 2 = s * (1 - s) := by
          dsimp only [z]; rw [mul_pow, neg_sq, Complex.I_sq]; ring
        rw [hsq, completedXiAbsorber_eq_completedRiemannZeta hs0 hs1, hcomp0, mul_zero]
      have him0 : z.im = 0 := hall z hz0
      dsimp only [z] at him0
      simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at him0
      linarith
    · intro hRH z hz0
      let s : ℂ := (1 / 2 : ℂ) + Complex.I * z
      have hss : s * (1 - s) = 1 / 4 + z ^ 2 := by
        dsimp only [s]; linear_combination -(z ^ 2) * Complex.I_sq
      have hxi0 : completedXiAbsorber (s * (1 - s)) = 0 := by rw [hss]; exact hz0
      have hne_strip : ∀ w : ℂ, 1 ≤ w.re → completedXiAbsorber (w * (1 - w)) ≠ 0 := fun w hw => by
        by_cases hw1 : w = 1
        · subst hw1; rw [sub_self, mul_zero]; exact hxi0_ne
        · have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
          rw [completedXiAbsorber_eq_completedRiemannZeta hw0 hw1]
          have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw
          have hcw : completedRiemannZeta w ≠ 0 := fun hc =>
            hzw (by rw [riemannZeta_def_of_ne_zero hw0, hc, zero_div])
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw0) (sub_ne_zero.mpr hw1)) hcw
      have hs_lo : 0 < s.re := by
        by_contra hle
        have h1re : 1 ≤ (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
        have hsym : (1 - s) * (1 - (1 - s)) = s * (1 - s) := by ring
        exact hne_strip (1 - s) h1re (by rw [hsym]; exact hxi0)
      have hs_hi : s.re < 1 := by
        by_contra hge
        exact hne_strip s (not_lt.mp hge) hxi0
      have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs_lo; exact lt_irrefl 0 hs_lo
      have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs_hi; exact lt_irrefl 1 hs_hi
      rw [completedXiAbsorber_eq_completedRiemannZeta hs0 hs1] at hxi0
      have hcomp0 : completedRiemannZeta s = 0 :=
        (mul_eq_zero.mp hxi0).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1))
      have hzeta0 : riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero hs0, hcomp0, zero_div]
      have hs_half := hRH s hzeta0 hs_lo hs_hi
      dsimp only [s] at hs_half
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub] at hs_half
      linarith
  exact ⟨hsymm, hser, hdiff, hne0, heqv⟩

/-- Centered `charZ` satisfies real-symmetry, matches `jensenLimitFn (complexCharSelfDualGamma q chi) (-z^2)`,
    is entire and nonzero at `-I/2`, and `AllZerosReal (charZ q chi)` is equivalent to GRH for `chi` & `chi^-1`. -/
theorem charZ_realSymm_and_critical_eq {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    (∀ z : ℂ, charZ q χ (starRingEnd ℂ z) = starRingEnd ℂ (charZ q χ z)) ∧
    (∀ z : ℂ, charZ q χ z = jensenLimitFn (complexCharSelfDualGamma q χ) (-z ^ 2)) ∧
    Differentiable ℂ (charZ q χ) ∧
    charZ q χ (-(Complex.I / 2)) ≠ 0 ∧
    (AllZerosReal (charZ q χ) ↔
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
       (∀ s : ℂ, DirichletCharacter.LFunction χ⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) := by
  have hbr := generalCharAbsorber_mul_inv_eq_selfDual_polya_and_gamma hq2 hprim
  have hser : ∀ z : ℂ, charZ q χ z = jensenLimitFn (complexCharSelfDualGamma q χ) (-z ^ 2) := fun z => by
    unfold charZ
    rw [hbr.2.1 (Complex.I * z), show (Complex.I * z) ^ 2 = -z ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
  have hsymm : ∀ z : ℂ, charZ q χ (starRingEnd ℂ z) = starRingEnd ℂ (charZ q χ z) := fun z => by
    rw [hser, hser, show -(starRingEnd ℂ z) ^ 2 = starRingEnd ℂ (-z ^ 2) by simp [map_neg, map_pow]]
    exact jensenLimitFn_realSymm (complexCharSelfDualGamma q χ) (-z ^ 2)
  have hdiff : Differentiable ℂ (charZ q χ) := by
    rw [show charZ q χ = fun z => jensenLimitFn (complexCharSelfDualGamma q χ) (-z ^ 2) from funext hser]
    exact (jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hbr.2.2).1.comp
      (differentiable_id.pow 2).neg
  have hne0 : charZ q χ (-(Complex.I / 2)) ≠ 0 := by
    unfold charZ
    have h1 : (1 / 2 : ℂ) + Complex.I * (-(Complex.I / 2)) = 1 := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [h1]
    have ha1 := (generalCharAbsorber_differentiable_and_unitDisk_analytic hq2 hprim).2.2
    have ha2 := (generalCharAbsorber_differentiable_and_unitDisk_analytic hq2 hprim.inv).2.2
    unfold generalCharUnitDiskH at ha1 ha2; rw [sub_zero, div_one] at ha1 ha2
    exact mul_ne_zero ha1 ha2
  have heqv : AllZerosReal (charZ q χ) ↔
      ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
       (∀ s : ℂ, DirichletCharacter.LFunction χ⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) := by
    have hne_ge1 : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
        ∀ w : ℂ, 1 ≤ w.re → generalCharAbsorber q ψ w ≠ 0 := fun ψ hψ w hw => by
      have hψ1 : ψ ≠ 1 := fun h => by
        rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hψ; linarith
      have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
      rw [(generalCharAbsorber_eq_completedLFunction hq2 hψ w).1]
      have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ1) hw
      have hc : DirichletCharacter.completedLFunction ψ w ≠ 0 := fun hc0 =>
        hL (by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inl hw0), hc0, zero_div])
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hq0) hc
    have hgrh_single : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
        (∀ s : ℂ, DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
        ∀ w : ℂ, generalCharAbsorber q ψ w = 0 → w.re = 1 / 2 := by
      intro ψ hψ hgrh w hw
      have hw_hi : w.re < 1 := by by_contra hge; exact hne_ge1 ψ hψ w (not_lt.mp hge) hw
      have hw_lo : 0 < w.re := by
        by_contra hle
        have h1re : 1 ≤ (1 - w).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
        have hfe := (generalCharAbsorber_eq_completedLFunction hq2 hψ.inv w).2.1
        rw [inv_inv] at hfe
        exact hne_ge1 ψ⁻¹ hψ.inv (1 - w) h1re (by rw [hfe, hw, mul_zero])
      have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_lo; exact lt_irrefl 0 hw_lo
      rw [(generalCharAbsorber_eq_completedLFunction hq2 hψ w).1] at hw
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
      have hc0 : DirichletCharacter.completedLFunction ψ w = 0 :=
        (mul_eq_zero.mp hw).resolve_left fun h => by
          rw [Complex.cpow_eq_zero_iff] at h; exact hq0 h.1
      have hL0 : DirichletCharacter.LFunction ψ w = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inl hw0), hc0, zero_div]
      exact hgrh w hL0 hw_lo hw_hi
    constructor
    · intro hall
      have hfrom : ∀ (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
          (∀ z : ℂ, generalCharAbsorber q ψ ((1 / 2 : ℂ) + Complex.I * z) = 0 → charZ q χ z = 0) →
          ∀ s : ℂ, DirichletCharacter.LFunction ψ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
        intro ψ hψ hmul s hz h0 h1
        have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at h0; exact lt_irrefl 0 h0
        let z : ℂ := -Complex.I * (s - 1 / 2)
        have hs_eq : (1 / 2 : ℂ) + Complex.I * z = s := by
          dsimp only [z]; linear_combination -(s - 1 / 2 : ℂ) * Complex.I_sq
        have hgam : ψ.gammaFactor s ≠ 0 := by
          rcases ψ.even_or_odd with he | ho
          · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos h0
          · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inl hs0)] at hz
        have hc0 := (div_eq_zero_iff.mp hz).resolve_right hgam
        have ha0 : generalCharAbsorber q ψ ((1 / 2 : ℂ) + Complex.I * z) = 0 := by
          rw [hs_eq, (generalCharAbsorber_eq_completedLFunction hq2 hψ s).1, hc0, mul_zero]
        have him0 : z.im = 0 := hall z (hmul z ha0)
        dsimp only [z] at him0
        simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_add, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at him0
        linarith
      exact ⟨hfrom χ hprim (fun z hz => by unfold charZ; rw [hz, zero_mul]),
        hfrom χ⁻¹ hprim.inv (fun z hz => by unfold charZ; rw [hz, mul_zero])⟩
    · rintro ⟨h1, h2⟩ z hz0
      unfold charZ at hz0
      have hs_re : ((1 / 2 : ℂ) + Complex.I * z).re = 1 / 2 := by
        rcases mul_eq_zero.mp hz0 with hc | hi
        · exact hgrh_single χ hprim h1 _ hc
        · exact hgrh_single χ⁻¹ hprim.inv h2 _ hi
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub] at hs_re
      linarith
  exact ⟨hsymm, hser, hdiff, hne0, heqv⟩

-- ============================================================================
-- SECTION 3: HERMITE-POULAIN ROLLE PRESERVATION & HEAT-FLOW POLYNOMIAL STEP
-- ============================================================================

private theorem hermitePoulainStep_real_eq (c : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    (hermitePoulainStep c P).eval x = P.eval x - c * (Polynomial.derivative P).eval x := by
  unfold hermitePoulainStep; simp

/-- **Unconditional Hermite-Poulain Theorem (`P |-> P - c * P'`):**
    For EVERY nonzero `c : Real` and EVERY hyperbolic real polynomial `P : Polynomial Real`,
    `hermitePoulainStep c P = P - C c * P'` is again hyperbolic (`AllZerosReal`)! -/
theorem hermitePoulainStep_preserves_hyperbolic {c : ℝ} (hc : c ≠ 0) {P : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (hermitePoulainStep c P) := by
  have hP_ne0 : P ≠ 0 := fun h0 => by
    have hI := hP Complex.I (by rw [h0, map_zero])
    simp only [Complex.I_im] at hI; norm_num at hI
  set Q : Polynomial ℝ := hermitePoulainStep c P
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hd_pos
  · have hP_c : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hQ_eq : Q = P := by
      dsimp only [Q]; unfold hermitePoulainStep
      rw [hP_c, Polynomial.derivative_C, mul_zero, sub_zero]
    rw [hQ_eq]; exact hP
  · set d : ℕ := P.natDegree
    have hder_lt : (Polynomial.C c * Polynomial.derivative P).natDegree < d :=
      (Polynomial.natDegree_C_mul_le c _).trans_lt
        (lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (Nat.sub_lt hd_pos zero_lt_one))
    have hQ_deg : Q.natDegree = d := by
      dsimp only [Q]; unfold hermitePoulainStep
      exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt hder_lt
    have hQ_ne0 : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; linarith
    have hP_splits : P.Splits := by
      refine Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _) fun a ha => ?_
      have ha_eval : Polynomial.aeval a P = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots ha
      exact ⟨a.re, by apply Complex.ext <;> simp [hP a ha_eval]⟩
    have hP_card : P.roots.card = d := hP_splits.natDegree_eq_card_roots.symm
    let S : Finset ℝ := P.roots.toFinset
    set k : ℕ := S.card
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hS_emp : S = ∅ := Finset.card_eq_zero.mp (by linarith)
      have hP_emp : P.roots = 0 := Multiset.toFinset_eq_empty.mp hS_emp
      rw [hP_emp, Multiset.card_zero] at hP_card; linarith
    have hS_sum : ∑ r ∈ S, P.rootMultiplicity r = d := by
      rw [← hP_card, Finset.sum_congr rfl fun r _ => (Polynomial.count_roots P).symm]
      exact Multiset.toFinset_sum_count_eq P.roots
    have hk_le_d : k ≤ d := by
      have h1 : k = ∑ _r ∈ S, 1 := by simp [k]
      rw [h1, ← hS_sum]
      exact Finset.sum_le_sum fun r hr =>
        (Polynomial.rootMultiplicity_pos hP_ne0).mpr ((Polynomial.mem_roots hP_ne0).mp (Multiset.mem_toFinset.mp hr))
    have hQ_mult_S : ∀ r ∈ S, P.rootMultiplicity r - 1 ≤ Q.rootMultiplicity r := fun r _ => by
      have hm1 := Polynomial.pow_rootMultiplicity_dvd P r
      exact (Polynomial.le_rootMultiplicity_iff hQ_ne0).mpr
        (dvd_sub (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) hm1)
          (dvd_mul_of_dvd_right (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hm1) _))
    let rEmb : Fin k ↪o ℝ := S.orderEmbOfFin rfl
    have hr_eval : ∀ i : Fin k, P.eval (rEmb i) = 0 := fun i =>
      (Polynomial.mem_roots hP_ne0).mp (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem S rfl i))
    have hrolle : ∀ i : ℕ, (hi : i + 1 < k) →
        ∃ ξ : ℝ, ξ ∈ Set.Ioo (rEmb ⟨i, by linarith⟩) (rEmb ⟨i + 1, hi⟩) ∧ Q.eval ξ = 0 := fun i hi => by
      have hab : rEmb ⟨i, by linarith⟩ < rEmb ⟨i + 1, hi⟩ :=
        rEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      let f : ℝ → ℝ := fun x => Real.exp (-x / c) * P.eval x
      have hf_deriv : ∀ x : ℝ, HasDerivAt f ((-1 / c) * Real.exp (-x / c) * Q.eval x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / c)) ((-1 / c) * Real.exp (-x / c)) x := by
          refine ((hasDerivAt_id x).neg.div_const c).exp.congr_deriv ?_; simp; ring
        refine (h1.mul (P.hasDerivAt x)).congr_deriv ?_
        rw [hermitePoulainStep_real_eq]; field_simp [hc]; ring
      obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_hasDerivAt_eq_zero hab
        (continuous_iff_continuousAt.mpr (fun x => (hf_deriv x).continuousAt) |>.continuousOn)
        (by dsimp only [f]; rw [hr_eval, hr_eval, mul_zero, mul_zero]) (fun x _ => hf_deriv x)
      exact ⟨ξ, hξ_mem, (mul_eq_zero.mp hξ_d).resolve_left
        (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne')⟩
    let ξ : ℕ → ℝ := fun i => if hi : i + 1 < k then (hrolle i hi).choose else 0
    have hξ_spec : ∀ i : ℕ, (hi : i + 1 < k) →
        rEmb ⟨i, by linarith⟩ < ξ i ∧ ξ i < rEmb ⟨i + 1, hi⟩ ∧ Q.eval (ξ i) = 0 := fun i hi => by
      have h := (hrolle i hi).choose_spec
      simp only [ξ, hi, ↓reduceDIte]
      exact ⟨h.1.1, h.1.2, h.2⟩
    let Xset : Finset ℝ := (Finset.range (k - 1)).image ξ
    have hX_disj : Disjoint S Xset := Finset.disjoint_left.mpr fun s hs hX => by
      have hs_rng : s ∈ Set.range rEmb := by rw [Finset.range_orderEmbOfFin S rfl]; exact hs
      obtain ⟨j, rfl⟩ := hs_rng
      obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hX
      have hi : i + 1 < k := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng)
      have hsp := hξ_spec i hi; rw [hi_eq] at hsp
      by_cases hji : (j : ℕ) ≤ i
      · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr hji)) (not_le_of_gt hsp.1)
      · exact absurd (rEmb.monotone (Fin.mk_le_mk.mpr (by linarith : i + 1 ≤ (j : ℕ)))) (not_le_of_gt hsp.2.1)
    have hξ_inj : Set.InjOn ξ (Finset.range (k - 1)) := fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 : i₁ + 1 < k := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi₁)
      have h2 : i₂ + 1 < k := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi₂)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : rEmb ⟨i₁ + 1, h1⟩ ≤ rEmb ⟨i₂, by linarith⟩ := rEmb.monotone (Fin.mk_le_mk.mpr (by linarith))
        linarith [(hξ_spec i₁ h1).2.1, (hξ_spec i₂ h2).1]
      · have hle : rEmb ⟨i₂ + 1, h2⟩ ≤ rEmb ⟨i₁, by linarith⟩ := rEmb.monotone (Fin.mk_le_mk.mpr (by linarith))
        linarith [(hξ_spec i₂ h2).2.1, (hξ_spec i₁ h1).1]
    have hX_card : Xset.card = k - 1 := by
      dsimp only [Xset]; rw [Finset.card_image_of_injOn hξ_inj, Finset.card_range]
    have hS_lower : d - k ≤ ∑ r ∈ S, Q.rootMultiplicity r := by
      have h1 : ∑ r ∈ S, P.rootMultiplicity r ≤ (∑ r ∈ S, (P.rootMultiplicity r - 1)) + k := by
        have hsub : ∀ r ∈ S, P.rootMultiplicity r ≤ (P.rootMultiplicity r - 1) + 1 := fun r _ =>
          Nat.le_add_of_sub_le le_rfl
        have hsum_le := Finset.sum_le_sum hsub
        rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
      rw [hS_sum] at h1
      exact (Nat.sub_le_iff_le_add.mpr h1).trans (Finset.sum_le_sum hQ_mult_S)
    have hX_lower : k - 1 ≤ ∑ x ∈ Xset, Q.rootMultiplicity x := by
      have h := Finset.sum_le_sum (f := fun _ => (1 : ℕ)) (g := fun x => Q.rootMultiplicity x) fun x hx => by
        obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hx
        exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQ_ne0).mpr
          (hξ_spec i (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi_rng))).2.2)
      rwa [Finset.sum_const, smul_eq_mul, mul_one, hX_card] at h
    have hQ_real_card : d - 1 ≤ Q.roots.card := by
      let T : Finset ℝ := S ∪ Xset
      have hT_le : ∑ x ∈ T, Q.roots.count x ≤ Q.roots.card := by
        have h1 : ∑ x ∈ T, Q.roots.count x = ∑ x ∈ T.filter (· ∈ Q.roots.toFinset), Q.roots.count x :=
          (Finset.sum_filter_of_ne fun x _ hx => Multiset.mem_toFinset.mpr
            (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx))).symm
        rw [h1]
        exact (Finset.sum_le_sum_of_subset fun x hx => (Finset.mem_filter.mp hx).2).trans_eq
          (Multiset.toFinset_sum_count_eq Q.roots)
      have hT_eq : ∑ x ∈ T, Q.roots.count x =
          (∑ r ∈ S, Q.rootMultiplicity r) + (∑ x ∈ Xset, Q.rootMultiplicity x) := by
        dsimp only [T]; rw [Finset.sum_union hX_disj]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Polynomial.count_roots Q
      have hd_k : d - 1 = (d - k) + (k - 1) := by
        rw [← Nat.add_sub_assoc hk_pos, Nat.sub_add_cancel hk_le_d]
      linarith
    intro z₀ hz₀
    by_contra him_ne
    let QC : Polynomial ℂ := Q.map Complex.ofRealHom
    have hQC_ne0 : QC ≠ 0 := Polynomial.map_ne_zero hQ_ne0
    have hz₀_mem : z₀ ∈ QC.roots := (Polynomial.mem_roots hQC_ne0).mpr (by
      change QC.eval z₀ = 0
      dsimp only [QC]
      rw [← Polynomial.eval₂_eq_eval_map]
      change Polynomial.eval₂ (algebraMap ℝ ℂ) z₀ Q = 0
      rw [← Polynomial.aeval_def]
      exact hz₀)
    have hconj_eval : Polynomial.aeval (starRingEnd ℂ z₀) Q = 0 := by
      have h1 : Polynomial.aeval (starRingEnd ℂ z₀) Q = Complex.conjAe (Polynomial.aeval z₀ Q) :=
        Polynomial.aeval_algHom_apply Complex.conjAe z₀ Q
      rw [h1, hz₀, map_zero]
    have hconj_mem : starRingEnd ℂ z₀ ∈ QC.roots := (Polynomial.mem_roots hQC_ne0).mpr (by
      change QC.eval (starRingEnd ℂ z₀) = 0
      dsimp only [QC]
      rw [← Polynomial.eval₂_eq_eval_map]
      change Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z₀) Q = 0
      rw [← Polynomial.aeval_def]
      exact hconj_eval)
    have hnot_rng₁ : z₀ ∉ Complex.ofRealHom.range := by
      rintro ⟨x, hx⟩
      exact him_ne (by rw [← hx]; exact Complex.ofReal_im x)
    have hnot_rng₂ : starRingEnd ℂ z₀ ∉ Complex.ofRealHom.range := by
      rintro ⟨x, hx⟩
      have him := congrArg Complex.im hx
      have hx0 : (Complex.ofRealHom x).im = 0 := Complex.ofReal_im x
      rw [hx0, Complex.conj_im] at him
      exact him_ne (by linarith)
    have hne_conj : z₀ ≠ starRingEnd ℂ z₀ := fun h => by
      have him := congrArg Complex.im h
      rw [Complex.conj_im] at him
      exact him_ne (by linarith)
    have hsplit_card : QC.roots.card =
        (QC.roots.filter (· ∈ Complex.ofRealHom.range)).card +
        (QC.roots.filter (· ∉ Complex.ofRealHom.range)).card := by
      simpa [Multiset.card_add] using
        congrArg Multiset.card (Multiset.filter_add_not (· ∈ Complex.ofRealHom.range) QC.roots).symm
    have hreal_part : (QC.roots.filter (· ∈ Complex.ofRealHom.range)).card = Q.roots.card := by
      rw [Polynomial.filter_roots_map_range_eq_map_roots Complex.ofRealHom.injective Q, Multiset.card_map]
    have hnonreal_part : 2 ≤ (QC.roots.filter (· ∉ Complex.ofRealHom.range)).card := by
      let F := QC.roots.filter (· ∉ Complex.ofRealHom.range)
      have hsub : ({z₀, starRingEnd ℂ z₀} : Finset ℂ) ⊆ F.toFinset := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hz₀_mem, hnot_rng₁⟩)
        · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hconj_mem, hnot_rng₂⟩)
      exact (Finset.card_pair hne_conj) ▸ (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le F)
    have hle_deg : QC.roots.card ≤ d := by
      rw [← hQ_deg]; exact Polynomial.card_roots_map_le_natDegree Q
    have hcontr : d + 1 ≤ d := by
      have h1 : d - 1 + 2 = d + 1 := by
        have := Nat.sub_add_cancel hd_pos; linarith
      linarith
    exact absurd hcontr (by linarith)

/-- **Iterated Heat-Flow Polynomial Step `(1 - (s/N) D^2)^N`:**
    For every `s >= 0` and `N : Nat`, iterating the symmetric second-order differential step
    `P |-> P - C (s / (N + 1)) * P''` preserves `IsHyperbolicRealPoly`. -/
theorem heatFlowStep_preserves_hyperbolic {s : ℝ} (hs : 0 ≤ s) (N m : ℕ) {P : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly
      ((fun Q : Polynomial ℝ => Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q))^[m] P) := by
  let c : ℝ := Real.sqrt (s / ((N + 1 : ℕ) : ℝ))
  have hc_sq : c ^ 2 = s / ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hstep : ∀ Q : Polynomial ℝ,
      Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) * Polynomial.derivative (Polynomial.derivative Q) =
        hermitePoulainStep c (hermitePoulainStep (-c) Q) := fun Q => by
    unfold hermitePoulainStep
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, ← hc_sq, Polynomial.C_neg]
    simp only [Polynomial.C_pow, mul_sub, neg_mul, mul_neg]
    ring
  have hpres : ∀ Q : Polynomial ℝ, IsHyperbolicRealPoly Q →
      IsHyperbolicRealPoly (Q - Polynomial.C (s / ((N + 1 : ℕ) : ℝ)) *
        Polynomial.derivative (Polynomial.derivative Q)) := fun Q hQ => by
    rw [hstep Q]
    by_cases hc0 : c = 0
    · unfold hermitePoulainStep; rw [hc0]; simp [hQ]
    · exact hermitePoulainStep_preserves_hyperbolic hc0
        (hermitePoulainStep_preserves_hyperbolic (neg_ne_zero.mpr hc0) hQ)
  induction m generalizing P with
  | zero => simpa using hP
  | succ m ih => rw [Function.iterate_succ_apply']; exact hpres _ (ih hP)

-- ============================================================================
-- SECTION 4: RADIAL LOG-SLOPE `t`-INVARIANCE & `2*t` SECOND-DERIVATIVE SHIFT
-- ============================================================================

/-- **Radial Log-Slope `t`-Invariance (`G1-GUARD-02` & `G1-GUARD-03`):**
    1. For ANY positive `C^1` kernel `Phi`:
       `-deriv (heatFlowLogKernel Phi t) u / u = -2 * t + (-deriv (log o Phi) u / u)`;
    2. Monotonicity of `-L_t'(u) / u` on `(0, infty)` is completely INVARIANT in `t : Real`;
    3. For any `C^2` kernel `Phi` at `u`, `L_t''(u) = L_0''(u) + 2 * t`. -/
theorem heatFlow_radialLogSlope_t_invariant :
    (∀ (Phi Phi' : ℝ → ℝ) (t u : ℝ), u ≠ 0 → 0 < Phi u → HasDerivAt Phi (Phi' u) u →
      HasDerivAt (heatFlowKernel Phi t) (Real.exp (t * u ^ 2) * (2 * t * u * Phi u + Phi' u)) u ∧
      -(Real.exp (t * u ^ 2) * (2 * t * u * Phi u + Phi' u)) / (u * heatFlowKernel Phi t u) =
        -2 * t + (-Phi' u / (u * Phi u))) ∧
    (∀ (Phi : ℝ → ℝ) (t : ℝ), (∀ u ∈ Set.Ioi (0 : ℝ), 0 < Phi u) →
      (∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ Phi u) →
      (MonotoneOn (fun u : ℝ => -deriv (heatFlowLogKernel Phi t) u / u) (Set.Ioi 0) ↔
        MonotoneOn (fun u : ℝ => -deriv (fun x => Real.log (Phi x)) u / u) (Set.Ioi 0))) ∧
    (∀ (Phi : ℝ → ℝ) (t u L2 : ℝ), 0 < Phi u →
      (∀ᶠ x in 𝓝 u, 0 < Phi x ∧ DifferentiableAt ℝ Phi x) →
      HasDerivAt (deriv (fun x => Real.log (Phi x))) L2 u →
      HasDerivAt (deriv (heatFlowLogKernel Phi t)) (L2 + 2 * t) u) := by
  have hderiv_id : ∀ (Phi Phi' : ℝ → ℝ) (t u : ℝ), u ≠ 0 → 0 < Phi u → HasDerivAt Phi (Phi' u) u →
      HasDerivAt (heatFlowKernel Phi t) (Real.exp (t * u ^ 2) * (2 * t * u * Phi u + Phi' u)) u ∧
      -(Real.exp (t * u ^ 2) * (2 * t * u * Phi u + Phi' u)) / (u * heatFlowKernel Phi t u) =
        -2 * t + (-Phi' u / (u * Phi u)) := by
    intro Phi Phi' t u hu hPhi hder
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (t * x ^ 2)) (2 * t * u * Real.exp (t * u ^ 2)) u := by
      refine ((hasDerivAt_pow 2 u).const_mul t).exp.congr_deriv ?_; simp; ring
    refine ⟨by unfold heatFlowKernel; exact (h1.mul hder).congr_deriv (by ring), ?_⟩
    unfold heatFlowKernel
    field_simp [hu, hPhi.ne', (Real.exp_pos (t * u ^ 2)).ne']; ring
  refine ⟨hderiv_id, fun Phi t hpos hdiff => ?_, fun Phi t u L2 _ hev hd2 => ?_⟩
  · have h_eq : Set.EqOn (fun u : ℝ => -deriv (heatFlowLogKernel Phi t) u / u)
        (fun u : ℝ => -2 * t + (-deriv (fun x => Real.log (Phi x)) u / u)) (Set.Ioi 0) := fun u hu => by
      have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hPhi0 : 0 < Phi u := hpos u hu
      have hd_log0 : HasDerivAt (fun x => Real.log (Phi x)) (deriv Phi u / Phi u) u :=
        (hdiff u hu).hasDerivAt.log hPhi0.ne'
      have hd_k := (hderiv_id Phi (deriv Phi) t u hu0 hPhi0 (hdiff u hu).hasDerivAt).1
      have hk_pos : 0 < heatFlowKernel Phi t u := by unfold heatFlowKernel; exact mul_pos (Real.exp_pos _) hPhi0
      have hd_logt : HasDerivAt (heatFlowLogKernel Phi t)
          (Real.exp (t * u ^ 2) * (2 * t * u * Phi u + deriv Phi u) / heatFlowKernel Phi t u) u := by
        unfold heatFlowLogKernel; exact hd_k.log hk_pos.ne'
      dsimp only
      rw [hd_log0.deriv, hd_logt.deriv]
      unfold heatFlowKernel
      field_simp [hu0, hPhi0.ne', (Real.exp_pos (t * u ^ 2)).ne']; ring
    have h_mono_const : MonotoneOn (fun u : ℝ => -2 * t + (-deriv (fun x => Real.log (Phi x)) u / u)) (Set.Ioi 0) ↔
        MonotoneOn (fun u : ℝ => -deriv (fun x => Real.log (Phi x)) u / u) (Set.Ioi 0) := by
      constructor <;> intro hm a ha b hb hab
      · have h := hm ha hb hab; linarith
      · exact add_le_add_right (hm ha hb hab) (-2 * t)
    exact ⟨fun hm => h_mono_const.mp (hm.congr h_eq), fun hm => (h_mono_const.mpr hm).congr h_eq.symm⟩
  · have hcongr : (deriv (heatFlowLogKernel Phi t)) =ᶠ[𝓝 u]
        fun x => deriv (fun y => Real.log (Phi y)) x + 2 * t * x := by
      filter_upwards [hev] with x hx
      have hd_log : HasDerivAt (fun y => Real.log (Phi y)) (deriv Phi x / Phi x) x :=
        hx.2.hasDerivAt.log hx.1.ne'
      have h1 : HasDerivAt (fun y : ℝ => t * y ^ 2) (2 * t * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul t).congr_deriv (by simp; ring)
      have heq : (heatFlowLogKernel Phi t) =ᶠ[𝓝 x] fun y => Real.log (Phi y) + t * y ^ 2 := by
        filter_upwards [hx.2.continuousAt.eventually (isOpen_Ioi.mem_nhds hx.1)] with y hy
        unfold heatFlowLogKernel heatFlowKernel
        rw [Real.log_mul (Real.exp_pos _).ne' (Set.mem_Ioi.mp hy).ne', Real.log_exp, add_comm]
      rw [((hd_log.add h1).congr_of_eventuallyEq heq).deriv, hd_log.deriv]
    exact (hd2.add (by simpa using (hasDerivAt_id u).const_mul (2 * t))).congr_of_eventuallyEq hcongr

end

#print axioms xiZ_realSymm_and_critical_eq
#print axioms charZ_realSymm_and_critical_eq
#print axioms hermitePoulainStep_preserves_hyperbolic
#print axioms heatFlowStep_preserves_hyperbolic
#print axioms heatFlow_radialLogSlope_t_invariant

end ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
