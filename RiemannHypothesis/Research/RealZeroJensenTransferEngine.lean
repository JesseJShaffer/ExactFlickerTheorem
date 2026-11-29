module

public import RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
public import RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators

public import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RealZeroJensenTransferEngine

open Polynomial Filter Topology
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open CenteredAbsorberAndHermitePoulainOperators PolyaHurwitzJensenRHAndGRHBridge
open PolyaKernelAndXiMomentsBridge HigherDegJensenHyperbolicityBridge
open PolarDerivAndSzegoEngine MaloSchurPolyaMultipliersEngine
open MaloSchurInterlacingAndHigherTuranRow0Engine
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open CertifiedSiegelFixedPointEngine CertifiedHeegner163AndHardDiscriminants
open DirichletChi4TuranJensenTheorem DirichletMultiCharTuranTheorems
open RealThetaKernelAndAntiderivFTC PolyaLogDeriv4Decomposition

@[expose] public section

/-- At fixed degree the factorial Schur product takes the polynomial's
    derivatives at zero to its row-zero Jensen polynomial. -/
theorem schur_binomial_eq_jensen (P : ℝ[X]) (d : ℕ) :
    schurComp ((X + 1 : ℝ[X]) ^ d) P =
      jensenPoly (fun k => (k.factorial : ℝ) * P.coeff k) d 0 := by
  ext k
  rw [schurComp_coeff_eq, coeff_X_add_one_pow, jensenPoly_coeff]
  by_cases hk : k ≤ d
  · simp only [hk, ite_true, zero_add]
    ring
  · simp [hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Real-rooted polynomial approximants with converging Taylor coefficients
    imply every degree and every shift. Their degrees can grow arbitrarily. -/
theorem all_jensen_of_polynomial_limits {γ : ℕ → ℝ}
    (hγ : ∀ k, γ k ≠ 0) (P : ℕ → ℝ[X])
    (hreal : ∀ i, IsHyperbolicRealPoly (P i)) (hconst : ∀ i, (P i).coeff 0 ≠ 0)
    (hlim : ∀ k : ℕ, Tendsto (fun i => (k.factorial : ℝ) * (P i).coeff k)
      atTop (𝓝 (γ k))) : AllJensenHyperbolicContract γ := by
  suffices hrows : ∀ d : ℕ, IsHyperbolicRealPoly (jensenPoly γ d 0) by
    exact fun d n _ => shifted_of_diagonal d n (hγ _) (hrows _)
  intro d
  let Q := fun i => schurComp ((X + 1 : ℝ[X]) ^ d) (P i)
  have hcoeff (i k : ℕ) : (Q i).coeff k =
      (d.choose k : ℝ) * ((k.factorial : ℝ) * (P i).coeff k) := by
    dsimp only [Q]
    rw [schurComp_coeff_eq, coeff_X_add_one_pow]
    ring
  have hdegree (i : ℕ) : (Q i).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hcoeff, Nat.choose_eq_zero_of_lt hk]
    simp
  have hn := jensenPoly_ne_zero_and_natDegree (n := 0) (d := d) (γ := γ)
    (by simpa using hγ d)
  apply hurwitz_poly_of_coeff_tendsto hdegree hn.2.le hn.1
  · intro k hk
    simp only [hcoeff, jensenPoly_coeff, hk, ite_true, zero_add]
    exact tendsto_const_nhds.mul (hlim k)
  · apply Filter.Eventually.of_forall
    intro i
    refine schurComp_hyperbolic_of_allNeg ?_ (hreal i) ?_ ?_
    · intro z hz
      simp only [map_pow, map_add, aeval_X, map_one] at hz
      simpa using congrArg Complex.im (eq_zero_of_pow_eq_zero hz)
    · intro r hr
      simp only [eval_pow, eval_add, eval_X, eval_one] at hr
      linarith [eq_zero_of_pow_eq_zero hr]
    · intro hz
      have h := hcoeff i 0
      rw [show Q i = 0 from hz] at h
      exact hconst i (by simpa using h.symm)

private theorem derivative_at_zero (γ : ℕ → ℝ)
    (hsum : Summable (fun k : ℕ => |γ k| / (k.factorial : ℝ))) (k : ℕ) :
    iteratedDeriv k (jensenLimitFn γ) 0 = (γ k : ℂ) := by
  let c : ℕ → ℂ := fun j => (γ j : ℂ) / (j.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : (1 : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable (r := (1 : NNReal))
    simpa [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div] using hsum
  have heq : p.sum = jensenLimitFn γ := by
    funext z
    exact FormalMultilinearSeries.ofScalars_sum_eq c z
  have hp : HasFPowerSeriesAt (jensenLimitFn γ) p 0 := by
    rw [← heq]
    exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hr)).hasFPowerSeriesAt
  have hu := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have hc := congrArg (fun t : FormalMultilinearSeries ℂ ℂ ℂ => t.coeff k) hu
  simp only [p, FormalMultilinearSeries.coeff_ofScalars, c] at hc
  exact (div_left_inj₀ (by exact_mod_cast k.factorial_ne_zero)).mp hc.symm

/-- Convergence on just the open unit disk transfers all derivatives at the
    origin. This form applies directly to the finite zero products. -/
theorem all_jensen_of_local_polynomial_limit {γ : ℕ → ℝ}
    (hγ : ∀ k, γ k ≠ 0) (hsum : Summable (fun k : ℕ => |γ k| / (k.factorial : ℝ)))
    (P : ℕ → ℝ[X]) (hreal : ∀ i, IsHyperbolicRealPoly (P i))
    (hconst : ∀ i, (P i).coeff 0 ≠ 0)
    (hlim : TendstoLocallyUniformlyOn (fun i (z : ℂ) => aeval z (P i))
      (jensenLimitFn γ) atTop (Metric.ball 0 1)) : AllJensenHyperbolicContract γ := by
  apply all_jensen_of_polynomial_limits hγ P hreal hconst
  have hder (k : ℕ) : TendstoLocallyUniformlyOn
      (fun i (z : ℂ) => aeval z (derivative^[k] (P i)))
      (iteratedDeriv k (jensenLimitFn γ)) atTop (Metric.ball 0 1) := by
    induction k with
    | zero => simpa using hlim
    | succ k ih =>
      have hd := ih.deriv (Filter.Eventually.of_forall fun i =>
        (derivative^[k] (P i)).differentiable_aeval.differentiableOn) Metric.isOpen_ball
      have hfun (i : ℕ) : deriv (fun z : ℂ => aeval z (derivative^[k] (P i))) =
          (fun z : ℂ => aeval z (derivative (derivative^[k] (P i)))) :=
        funext fun z => Polynomial.deriv_aeval (x := z) _
      simpa only [iteratedDeriv_succ, Function.comp_def, Function.iterate_succ_apply', hfun] using hd
  intro k
  have hc := (hder k).tendsto_at (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  rw [derivative_at_zero γ hsum] at hc
  have heq (i : ℕ) : aeval (0 : ℂ) (derivative^[k] (P i)) =
      (((k.factorial : ℝ) * (P i).coeff k : ℝ) : ℂ) := by
    rw [← coeff_zero_eq_aeval_zero', coeff_iterate_derivative]
    simp [Nat.descFactorial_self, nsmul_eq_mul]
  simp only [heq] at hc
  exact_mod_cast (Complex.continuous_re.tendsto _).comp hc

/-- Each clipped product may have a different list of zeros, with multiplicity.
    It suffices to approximate the physical generating function on the unit disk. -/
theorem all_jensen_of_real_factor_products {γ : ℕ → ℝ}
    (hγ : ∀ k, γ k ≠ 0) (hsum : Summable (fun k : ℕ => |γ k| / (k.factorial : ℝ)))
    (count : ℕ → ℕ) (factor : ℕ → ℕ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun i (z : ℂ) => (γ 0 : ℂ) * ∏ j ∈ Finset.range (count i), (1 + (factor i j : ℂ) * z))
      (jensenLimitFn γ) atTop (Metric.ball 0 1)) : AllJensenHyperbolicContract γ := by
  let P (i : ℕ) : ℝ[X] := C (γ 0) * ∏ j ∈ Finset.range (count i), (1 + C (factor i j) * X)
  have heval (i : ℕ) (z : ℂ) : aeval z (P i) =
      (γ 0 : ℂ) * ∏ j ∈ Finset.range (count i), (1 + (factor i j : ℂ) * z) := by
    simp [P]
  apply all_jensen_of_local_polynomial_limit hγ hsum P
  · intro i z hz
    rw [heval] at hz
    have hprod := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr (hγ 0))
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hre := congrArg Complex.re hj
    have him := congrArg Complex.im hj
    simp [Complex.mul_re] at hre
    simp [Complex.mul_im] at him
    exact him.resolve_left fun h => by simp [h] at hre
  · intro i
    have h := heval i 0
    rw [← coeff_zero_eq_aeval_zero'] at h
    simpa using (show (P i).coeff 0 = γ 0 by exact_mod_cast (by simpa using h :
      (((P i).coeff 0 : ℝ) : ℂ) = (γ 0 : ℂ))) ▸ hγ 0
  · simpa only [heval] using hlim

/-- Square coordinates forget the choice of square root. It suffices to
    exclude absorption at the roots with strictly positive real part. -/
theorem square_zero_location {F : ℂ → ℂ}
    (hright : ∀ z : ℂ, 0 < z.re → F (z ^ 2) ≠ 0)
    {w : ℂ} (hw : F w = 0) : w.im = 0 ∧ w.re ≤ 0 := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
  have hz : z.re = 0 := by
    rcases lt_trichotomy z.re 0 with h | h | h
    · exact False.elim (hright (-z) (by simpa using h) (by simpa using hw))
    · exact h
    · exact False.elim (hright z h hw)
  simp [pow_two, Complex.mul_im, Complex.mul_re, hz, mul_self_nonneg]

/-- A common right-half-plane bound for the L-functions transfers to the square
    generating functions, with the center shift and the zeta pole accounted for. -/
theorem family_square_nonzero_right (b : ℝ) (hb : 0 ≤ b)
    (hzeta : ∀ s : ℂ, 1/2 + b < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hdir : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1/2 + b < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0)
    (f : Family) : ∀ z : ℂ, b < z.re → jensenLimitFn f.gamma (z^2) ≠ 0 := by
  classical
  have hchar {D : ℕ} [NeZero D] (hD : 2 ≤ D) {χ : DirichletCharacter ℂ D}
      {χZ : ℤ → ℤ} (hc : CertifiedNoSiegelZero D χ χZ) :
      ∀ z : ℂ, b < z.re →
        jensenLimitFn (charPolyaJensenGamma D χZ (if χ.Even then .even0 else .odd1))
          (z ^ 2) ≠ 0 := by
    obtain ⟨hp, hi, hroot, hL, _⟩ := hc
    have hne : χ ≠ 1 := by
      intro h
      rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hp
      lia
    intro z hz
    let s : ℂ := 1 / 2 + z
    have hs : 1 / 2 + b < s.re := by simp [s]; linarith
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    have hcomp : χ.completedLFunction s ≠ 0 := fun h =>
      hdir D χ s hs (Or.inl hne) (by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h, zero_div])
    rw [← (completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD hL _ rfl).2.1 z,
      show (1 / 4 : ℂ) - z ^ 2 = s * (1 - s) by dsimp [s]; ring]
    have hbase : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    rcases χ.even_or_odd with he | ho
    · simp only [he, ↓reduceIte]
      rw [completedCharAbsorber_even_eq_completedLFunction hD hp he hi hroot hL.1 s]
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hbase) hcomp
    · simp only [ho.not_even, ↓reduceIte]
      rw [completedCharAbsorber_odd_eq_completedLFunction hD hp ho hi hroot hL.1 s]
      exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hbase) hcomp
  cases f with
  | xi =>
    intro z hz
    let s : ℂ := 1/2 + z
    have hs : 1/2 + b < s.re := by simp [s]; linarith
    have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; linarith
    have he := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series z).2.tsum_eq
    change (∑' n : ℕ, (xiPolyaJensenGamma n : ℂ) / n.factorial * (z^2)^n) ≠ 0
    simp_rw [← pow_mul]
    rw [he, show (1/4:ℂ)-z^2 = s*(1-s) by dsimp [s]; ring]
    by_cases h1 : s = 1
    · have h := CenteredAbsorberAndHermitePoulainOperators.xiZ_realSymm_and_critical_eq.2.2.2.1
      unfold CenteredAbsorberAndHermitePoulainOperators.xiZ at h
      rw [show (1/4 : ℂ)+(Complex.I/2)^2 = 0 by rw [div_pow, Complex.I_sq]; norm_num] at h
      simpa [h1] using h
    · rw [ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber.completedXiAbsorber_eq_completedRiemannZeta hs0 h1]
      have hcomp : completedRiemannZeta s ≠ 0 := fun h =>
        hzeta s hs h1 (by rw [riemannZeta_def_of_ne_zero hs0, h, zero_div])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr h1)) hcomp
  | chi4 =>
    have h4 : CertifiedNoSiegelZero 4 _ chi4Z := certified_all_nine_heegner_discriminants.2.1
    simpa only [Family.gamma, char4_char8_primitive_and_lifts.1.2.2.1.not_even, ite_false] using
      hchar (by norm_num : 2 ≤ 4) h4
  | chi12 =>
    simpa [Family.gamma, char12EvenC_primitive_and_lift.2.2.1] using
      hchar (by norm_num : 2 ≤ 12) certified_noSiegelZero_d12


/-- The two literature zero-location theorems, in their Mathlib signatures,
    locate all zeros of the three project generating functions. -/
theorem family_zero_locations
    (hzeta : RiemannHypothesis)
    (hdir : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0)
    (f : Family) {w : ℂ} (hw : jensenLimitFn f.gamma w = 0) :
    w.im = 0 ∧ w.re ≤ 0 := by
  apply square_zero_location _ hw
  apply family_square_nonzero_right 0 le_rfl _ (by simpa using hdir) f
  intro s hs h1 hz
  have := hzeta s hz (by
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]) h1
  linarith

end

#print axioms schur_binomial_eq_jensen
#print axioms all_jensen_of_polynomial_limits
#print axioms all_jensen_of_local_polynomial_limit
#print axioms all_jensen_of_real_factor_products
#print axioms square_zero_location
#print axioms family_square_nonzero_right
#print axioms family_zero_locations

end ExactFlickerTheorem.RiemannHypothesis.Research.RealZeroJensenTransferEngine
