module

public import RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.GamorialLowFreqAndOddSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge

@[expose] public section

open Complex
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP omegaQuarterTurnRotor)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge ExactFlickerTheorem.RiemannHypothesis.Research.GamorialLowFreqAndOddSpeciesBridge

/-! # Lane C (`#12b`): Complex Quarter-Turn Euler, Bias & Guardrail Bridge
Formalizes the `ℂ`-analytic lift of `#12a` wired to `NativeOmegaV4_QuarterTurnEulerBridge` and
`GamorialLowFreqAndOddSpeciesBridge`:
1. Gaussian `gaussIntToComplex` lift (`‖gaussFlatten α‖ = ‖α‖`, `Q₁` carry & Voronoi transport,
   real-axis `χ_{-4}` / `Ω_{1 mod 4}`, `V4` complete multiplicativity, DFT, & bilateral GRH bridge).
2. Eisenstein `ℤ[ω]` (`eisenIntToComplex`) `S₆` flattening/norm lock & `ℚ(√-23)` HNF `χ_{-23}` lock.
3. Quarter-turn conjugate-pair Euler collapse, monotone `D_P^{ℤ[i]}` vs. `C4-GUARD-2`, & 2D `W²`.
4. Quadrant-pair rotor sums & `IO-GUARD-1..5` complex guardrails. -/

-- ============================================================================
-- SECTION 1: GAUSSIAN COMPLEX LIFT, VORONOI TRANSPORT & `V4` BRIDGE
-- ============================================================================

private lemma gaussIntToComplex_re_im (z : GaussInt) :
    (gaussIntToComplex z).re = (z.re : ℝ) ∧ (gaussIntToComplex z).im = (z.im : ℝ) := by
  have h : gaussIntToComplex z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    change (z.re : ℂ) + Complex.I * (z.im : ℂ) = _; push_cast; ring
  rw [h]; simp

private lemma gaussIntToComplex_gaussI : gaussIntToComplex gaussI = Complex.I := by
  unfold gaussIntToComplex gaussI; simp

/-- Complex norm-squared lift `Complex.normSq (gaussIntToComplex z) = (gaussNormSq z : ℝ)`. -/
theorem gaussIntToComplex_normSq (z : GaussInt) :
    Complex.normSq (gaussIntToComplex z) = (gaussNormSq z : ℝ) := by
  rw [Complex.normSq_apply, (gaussIntToComplex_re_im z).1, (gaussIntToComplex_re_im z).2]
  unfold gaussNormSq; push_cast; ring

/-- Complex pushforward of `gaussQuarterTurnRotor α` lands on `I^(gaussBigOmega α)` with unit norm. -/
theorem gaussIntToComplex_quarterTurnRotor (α : GaussInt) :
    gaussIntToComplex (gaussQuarterTurnRotor α) = Complex.I ^ gaussBigOmega α ∧
    Complex.normSq (gaussIntToComplex (gaussQuarterTurnRotor α)) = 1 ∧
    (gaussIntToComplex (gaussQuarterTurnRotor α)) ^ 2 = (-1 : ℂ) ^ gaussBigOmega α := by
  have hval : gaussIntToComplex (gaussQuarterTurnRotor α) = Complex.I ^ gaussBigOmega α := by
    unfold gaussQuarterTurnRotor; rw [map_pow, gaussIntToComplex_gaussI]
  have hns : Complex.normSq (Complex.I ^ gaussBigOmega α) = 1 := by
    rw [map_pow, Complex.normSq_I, one_pow]
  have hsq : (Complex.I ^ gaussBigOmega α) ^ 2 = (-1 : ℂ) ^ gaussBigOmega α := by
    rw [← pow_mul, mul_comm (gaussBigOmega α) 2, pow_mul, Complex.I_sq]
  rw [hval]; exact ⟨rfl, hns, hsq⟩

/-- Signed Gaussian flattening preserves exact `ℂ` norm-squared and Euclidean norm `‖·‖`. -/
theorem norm_gaussIntToComplex_flatten (α : GaussInt) :
    Complex.normSq (gaussIntToComplex (gaussFlatten α)) = Complex.normSq (gaussIntToComplex α) ∧
    ‖gaussIntToComplex (gaussFlatten α)‖ = ‖gaussIntToComplex α‖ := by
  have hns : Complex.normSq (gaussIntToComplex (gaussFlatten α)) = Complex.normSq (gaussIntToComplex α) := by
    unfold gaussFlatten; rw [map_mul, Complex.normSq_mul, (gaussIntToComplex_quarterTurnRotor α).2.1, one_mul]
  refine ⟨hns, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hns]

/-- Complex lift of `Q₁` flattening multiplication, carry iff, and Voronoi remainder transport. -/
theorem gaussIntToComplex_Q1_mul_and_voronoi_transport {A α β : GaussInt}
    (hA : A ≠ 0) (hα : gaussInPrimaryQ1 α) (hβ : gaussInPrimaryQ1 β) :
    gaussIntToComplex (gaussQuarterTurnRotor (gaussPrimaryPart (α * β))) =
      gaussIntToComplex (gaussQuarterTurnRotor α) * gaussIntToComplex (gaussQuarterTurnRotor β) ∧
    gaussIntToComplex (gaussFlatten (gaussPrimaryPart (α * β))) *
        gaussIntToComplex (gaussPrimaryUnit (α * β)) =
      gaussIntToComplex (gaussFlatten α) * gaussIntToComplex (gaussFlatten β) ∧
    ((gaussIntToComplex (gaussPrimaryUnit (α * β)) = Complex.I ↔ α.re * β.re ≤ α.im * β.im) ∧
      (gaussIntToComplex (gaussPrimaryUnit (α * β)) = 1 ↔ α.im * β.im < α.re * β.re)) ∧
    (let z := gaussFlatten α; let c := toGaussGridCoord A z
     let u_r := if c.r_slot = 0 then (1 : GaussInt) else gaussPrimaryUnit c.r_slot
     let rem := if c.r_slot = 0 then (0 : GaussInt) else gaussPrimaryPart c.r_slot
     gaussIntToComplex A * gaussIntToComplex c.t_wave +
         gaussIntToComplex u_r * gaussIntToComplex rem = gaussIntToComplex z ∧
     2 * ‖gaussIntToComplex rem‖ ^ 2 ≤ ‖gaussIntToComplex A‖ ^ 2) := by
  have hv := gaussFlatten_Q1_mul_and_voronoi_transport hA hα hβ
  have hc := gaussPrimaryUnit_mul_Q1_iff hα hβ
  refine ⟨by rw [(gaussBigOmega_Q1_mul_additive hα hβ).2, map_mul],
    by rw [← map_mul, hv.1, map_mul], ?_, ?_⟩
  · exact ⟨by rw [← gaussIntToComplex_gaussI, gaussIntToComplex_injective.eq_iff]; exact hc.1,
      by rw [← map_one gaussIntToComplex, gaussIntToComplex_injective.eq_iff]; exact hc.2⟩
  · dsimp only; obtain ⟨hrec, hbd, _, _⟩ := hv.2
    refine ⟨by rw [← map_mul, ← map_mul, ← map_add, hrec], ?_⟩
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      gaussIntToComplex_normSq, gaussIntToComplex_normSq]
    exact_mod_cast hbd

/-- Real-axis `χ_{-4}` / `Ω_{1 mod 4}` lock, `V4` complete multiplicativity, and bilateral GRH bridge. -/
theorem gaussIntToComplex_realAxis_v4_bridge {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    gaussIntToComplex (gaussQuarterTurnRotor ⟨(n : ℤ), 0⟩) =
      gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP n)) * Complex.I ^ bigOmega1Mod4 n ∧
    (gaussIntToComplex (gaussQuarterTurnRotor ⟨(n : ℤ), 0⟩)) ^ 2 = (chi4Int (n : ℤ) : ℂ) ∧
    Complex.normSq (gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP n))) = 1 ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP (a * b))) =
        gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP a)) *
        gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP b))) ∧
    (∀ (LambdaChi LambdaBar : ℂ → ℂ) (W Wbar z : ℂ), W * Wbar = 1 →
      (∀ s, LambdaChi (-s) = W * LambdaBar s) → (∀ s, LambdaBar (-s) = Wbar * LambdaChi s) →
      LambdaChi (-z) * LambdaBar (-z) = LambdaChi z * LambdaBar z ∧
      ((z.re = 0 ∧ z.im ≠ 0) ↔ ((z * z).im = 0 ∧ (z * z).re < 0))) := by
  have hlock := gaussRotor_realAxis_chi4_and_1mod4_lock n hn hodd
  refine ⟨by rw [hlock.2.1, map_mul, map_pow, gaussIntToComplex_gaussI],
    by rw [← map_pow, hlock.2.2.2]; simp [gaussIntToComplex],
    (gaussIntToComplex_omegaQuarterTurnRotor (bigOmega5UP n)).2.1,
    fun _ _ ha hb => complex_quarter_turn_completely_multiplicative ha hb,
    fun LC LB W Wbar z hu hfc hfb =>
      let hb := native_omega_v4_grh_bilateral_bridge LC LB W Wbar z hu hfc hfb
      ⟨hb.1, hb.2.1⟩⟩

-- ============================================================================
-- SECTION 2: EISENSTEIN `ℤ[ω]` & `ℚ(√-23)` HNF COMPLEX LIFTS
-- ============================================================================

private lemma eisen_complex_re_im (z : EisenInt) :
    ((z.re : ℂ) + (z.om : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)).re =
      (z.re : ℝ) - (z.om : ℝ) / 2 ∧
    ((z.re : ℂ) + (z.om : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)).im =
      (z.om : ℝ) * (Real.sqrt 3 / 2) := by
  have h : (z.re : ℂ) + (z.om : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      (((z.re : ℝ) - (z.om : ℝ) / 2 : ℝ) : ℂ) + (((z.om : ℝ) * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]; simp

/-- Canonical injective ring homomorphism `ℤ[ω] →+* ℂ` sending `ω ↦ -1/2 + (√3/2) i`. -/
noncomputable def eisenIntToComplex : EisenInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.om : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)
  map_one' := by simp
  map_mul' a b := by
    set w : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
    have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hw2 : w ^ 2 = -w - 1 := by
      have hw' : w = (-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I := by dsimp only [w]; push_cast; ring
      rw [hw']
      calc ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) ^ 2
          = 1 / 4 - (Real.sqrt 3 : ℂ) / 2 * Complex.I + ((Real.sqrt 3 : ℂ) ^ 2 / 4) * (Complex.I ^ 2) := by ring
        _ = 1 / 4 - (Real.sqrt 3 : ℂ) / 2 * Complex.I + (3 / 4) * (-1) := by rw [hsq3, Complex.I_sq]
        _ = -((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) - 1 := by ring
    simp only [eisen_mul_re, eisen_mul_om, Int.cast_sub, Int.cast_add, Int.cast_mul]
    calc ((a.re : ℂ) * (b.re : ℂ) - (a.om : ℂ) * (b.om : ℂ)) +
          ((a.re : ℂ) * (b.om : ℂ) + (a.om : ℂ) * (b.re : ℂ) - (a.om : ℂ) * (b.om : ℂ)) * w
        = (a.re : ℂ) * (b.re : ℂ) + ((a.re : ℂ) * (b.om : ℂ) + (a.om : ℂ) * (b.re : ℂ)) * w +
            (a.om : ℂ) * (b.om : ℂ) * (-w - 1) := by ring
      _ = (a.re : ℂ) * (b.re : ℂ) + ((a.re : ℂ) * (b.om : ℂ) + (a.om : ℂ) * (b.re : ℂ)) * w +
            (a.om : ℂ) * (b.om : ℂ) * w ^ 2 := by rw [hw2]
      _ = ((a.re : ℂ) + (a.om : ℂ) * w) * ((b.re : ℂ) + (b.om : ℂ) * w) := by ring
  map_zero' := by simp
  map_add' a b := by simp only [eisen_add_re, eisen_add_om, Int.cast_add]; ring

theorem eisenIntToComplex_injective : Function.Injective eisenIntToComplex := by
  intro a b h
  have him := congrArg Complex.im h; have hre := congrArg Complex.re h
  change ((a.re : ℂ) + (a.om : ℂ) * _).im = ((b.re : ℂ) + (b.om : ℂ) * _).im at him
  change ((a.re : ℂ) + (a.om : ℂ) * _).re = ((b.re : ℂ) + (b.om : ℂ) * _).re at hre
  rw [(eisen_complex_re_im a).2, (eisen_complex_re_im b).2] at him
  have hom : a.om = b.om := Int.cast_injective
    (mul_right_cancel₀ (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num)) him)
  rw [(eisen_complex_re_im a).1, (eisen_complex_re_im b).1, hom] at hre
  exact EisenInt.ext (Int.cast_injective (by linarith [hre] : (a.re : ℝ) = b.re)) hom

/-- Complex norm-squared lift `Complex.normSq (eisenIntToComplex z) = (eisenNormSq z : ℝ)`. -/
theorem eisenIntToComplex_normSq (z : EisenInt) :
    Complex.normSq (eisenIntToComplex z) = (eisenNormSq z : ℝ) := by
  change Complex.normSq ((z.re : ℂ) + (z.om : ℂ) * _) = (eisenNormSq z : ℝ)
  rw [Complex.normSq_apply, (eisen_complex_re_im z).1, (eisen_complex_re_im z).2]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold eisenNormSq; push_cast
  calc ((z.re : ℝ) - (z.om : ℝ) / 2) * ((z.re : ℝ) - (z.om : ℝ) / 2) +
        ((z.om : ℝ) * (Real.sqrt 3 / 2)) * ((z.om : ℝ) * (Real.sqrt 3 / 2))
      = (z.re : ℝ) * (z.re : ℝ) - (z.re : ℝ) * (z.om : ℝ) +
          (z.om : ℝ) ^ 2 * (1 / 4 + Real.sqrt 3 ^ 2 / 4) := by ring
    _ = (z.re : ℝ) * (z.re : ℝ) - (z.re : ℝ) * (z.om : ℝ) + (z.om : ℝ) ^ 2 * (1 / 4 + 3 / 4) := by rw [hsq3]
    _ = (z.re : ℝ) * (z.re : ℝ) - (z.re : ℝ) * (z.om : ℝ) + (z.om : ℝ) * (z.om : ℝ) := by ring

/-- Complex lift of Eisenstein `S₆` flattening, unit-circle sixth-turn rotor, and real-axis `χ_{-3}` lock. -/
theorem eisenIntToComplex_flatten_and_chi3_lock :
    ((eisenIntToComplex eisenZeta6) ^ 3 = (-1 : ℂ) ∧ (eisenIntToComplex eisenZeta6) ^ 6 = 1) ∧
    (∀ α : EisenInt,
      Complex.normSq (eisenIntToComplex (eisenFlatten α)) = Complex.normSq (eisenIntToComplex α) ∧
      ‖eisenIntToComplex (eisenFlatten α)‖ = ‖eisenIntToComplex α‖) ∧
    (∀ α β : EisenInt, eisenInPrimaryS6 α → eisenInPrimaryS6 β →
      eisenIntToComplex (eisenSixthTurnRotor (eisenPrimaryPart (α * β))) =
        eisenIntToComplex (eisenSixthTurnRotor α) * eisenIntToComplex (eisenSixthTurnRotor β)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (3 ∣ n) →
      (eisenIntToComplex (eisenSixthTurnRotor ⟨(n : ℤ), 0⟩)) ^ 3 = (chi3Int (n : ℤ) : ℂ)) := by
  have hz3 : eisenZeta6 ^ 3 = (-1 : EisenInt) := by ext <;> simp [eisenZeta6, pow_three]
  have hz6 : eisenZeta6 ^ 6 = (1 : EisenInt) := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hz3]; ext <;> simp
  have hunit_ns : ∀ m : ℕ, Complex.normSq (eisenIntToComplex (eisenZeta6 ^ m)) = 1 := fun m => by
    induction m with
    | zero => simp
    | succ _ ih =>
      rw [pow_succ, map_mul, Complex.normSq_mul, ih, one_mul, eisenIntToComplex_normSq]
      simp [eisenNormSq, eisenZeta6]
  refine ⟨⟨by rw [← map_pow, hz3, map_neg, map_one], by rw [← map_pow, hz6, map_one]⟩,
    fun α => ?_, fun α β hα hβ => by rw [(eisenBigOmega_S6_mul_additive hα hβ).2, map_mul],
    fun n hn hnd => by rw [← map_pow, (eisenRotor_realAxis_chi3_lock n hn hnd).2]; simp [eisenIntToComplex]⟩
  have hns : Complex.normSq (eisenIntToComplex (eisenFlatten α)) = Complex.normSq (eisenIntToComplex α) := by
    unfold eisenFlatten eisenSixthTurnRotor; rw [map_mul, Complex.normSq_mul, hunit_ns, one_mul]
  refine ⟨hns, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hns]

/-- Complex lift of `ℚ(√-23)` class-number-3 parity rotor, `χ_{-23}` lock, and non-principal `I = ⟨2,0,1⟩`. -/
theorem d23_complex_parity_and_class3_hnf_bridge :
    (∀ n : ℕ, 1 ≤ n → ¬ (23 ∣ n) →
      ((d23IdealParityRotor (d23Omega n) : ℤ) : ℂ) = (chi23Int (n : ℤ) : ℂ) ∧
      Complex.normSq ((d23IdealParityRotor (d23Omega n) : ℤ) : ℂ) = 1) ∧
    (∀ fs : List (IdealHNF 23),
      ((d23IdealListParityRotor fs : ℤ) : ℂ) = (-1 : ℂ) ^ fs.length ∧
      Complex.normSq ((d23IdealListParityRotor fs : ℤ) : ℂ) = 1) ∧
    (IsValidIdealHNF 23 ⟨2, 0, 1⟩ ∧
      idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 0, 1⟩) ⟨2, 0, 1⟩ = ⟨8, 6, 1⟩ ∧
      (∀ a b : ℤ, a * a + a * b + 6 * (b * b) ≠ 2) ∧
      ((d23IdealListParityRotor [⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨5, 0, 5⟩] : ℤ) : ℂ) = (chi23Int 10 : ℂ)) := by
  refine ⟨fun n hn hnd => ⟨by exact_mod_cast d23IdealParityRotor_chi23_lock n hn hnd, by
      unfold d23IdealParityRotor; push_cast; rw [map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow]⟩,
    fun fs => ⟨by unfold d23IdealListParityRotor; push_cast; rfl, by
      unfold d23IdealListParityRotor; push_cast; rw [map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow]⟩,
    ⟨d23_valid_prime_ideals_and_exact_mul.1.1, io_guard_3_unit_order_locks.2.2.2,
      fun a b => (d23_element_nonUFD_counterexample.1 a b).1,
      by exact_mod_cast d23_principal_hnf_parity_witnesses.2.2.2.2⟩⟩

-- ============================================================================
-- SECTION 3: QUARTER-TURN EULER PAIRING, DEDEKIND VS `χ_{-4}` BIAS & 2D `W²`
-- ============================================================================

/-- Conjugate-pair quarter-turn Euler factor and Liouville collapse (`probe_io2` §2B). -/
theorem quarter_turn_pair_and_liouville_factors (zp : ℂ) (hz : ‖zp‖ < 1) :
    (1 - Complex.I * zp) ≠ 0 ∧ (1 + Complex.I * zp) ≠ 0 ∧ (1 + zp * zp) ≠ 0 ∧ (1 - zp * zp) ≠ 0 ∧
    (1 - Complex.I * zp)⁻¹ * (1 + Complex.I * zp)⁻¹ = (1 + zp * zp)⁻¹ ∧
    (1 - Complex.I * zp)⁻¹ + (1 + Complex.I * zp)⁻¹ = 2 / (1 + zp * zp) ∧
    (1 + zp)⁻¹ = (1 - zp) / (1 - zp * zp) := by
  have hq := quarter_turn_euler_factor_identity zp hz
  have hqn := quarter_turn_euler_factor_identity (-zp) (by rwa [norm_neg])
  have h1p : (1 + Complex.I * zp) ≠ 0 := by simpa [mul_neg, sub_neg_eq_add] using hqn.1
  have hsq_lt : ‖zp * zp‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg zp]
  have h1m : (1 - zp * zp) ≠ 0 := fun h0 => by
    have heq : zp * zp = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hsq_lt; exact lt_irrefl 1 hsq_lt
  have h1zp : (1 + zp) ≠ 0 := fun h0 => by
    have heq : zp = -1 := by linear_combination h0
    rw [heq, norm_neg, norm_one] at hz; exact lt_irrefl 1 hz
  have hprod : (1 - Complex.I * zp) * (1 + Complex.I * zp) = 1 + zp * zp := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq; linear_combination -(zp * zp) * hI2
  refine ⟨hq.1, h1p, hq.2.1, h1m, ?_, ?_, ?_⟩
  · rw [← mul_inv, hprod]
  · rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hq.1 h1p,
      div_eq_div_iff (mul_ne_zero hq.1 h1p) hq.2.1, hprod]; ring
  · rw [inv_eq_one_div, div_eq_div_iff h1zp h1m]; ring

/-- Finite-product conjugate-paired energy and Liouville ratio identities (`probe_io2.py`). -/
theorem quarter_turn_finite_euler_pair_and_liouville {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (hf : ∀ x ∈ S, ‖f x‖ < 1) :
    (∏ x ∈ S, (1 - Complex.I * f x)⁻¹) * (∏ x ∈ S, (1 + Complex.I * f x)⁻¹) =
      ∏ x ∈ S, (1 + f x * f x)⁻¹ ∧
    (∏ x ∈ S, (1 + f x)⁻¹) = ∏ x ∈ S, (1 - f x) / (1 - f x * f x) := by
  refine ⟨?_, Finset.prod_congr rfl fun x hx => (quarter_turn_pair_and_liouville_factors (f x) (hf x hx)).2.2.2.2.2.2⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x hx => (quarter_turn_pair_and_liouville_factors (f x) (hf x hx)).2.2.2.2.1

/-- Unsigned 2D Gaussian Dedekind prefix bias `D_P^{ℤ[i]} = ζ_{ℚ(i)}(2) ∏ (1 - N(π)^{-2})^2 - 1/ζ_{ℚ(i)}(2)`. -/
noncomputable def gaussTailBiasD (z_qi_2 : ℝ) (norms : List ℕ) : ℝ :=
  z_qi_2 * (norms.map (fun n : ℕ => (1 - 1 / ((n : ℝ) ^ 2)) ^ 2)).prod - 1 / z_qi_2

/-- Monotone descent of `D_P^{ℤ[i]}`, inert pairing `p ≡ 3 (4)`, vs. `C4-GUARD-2` `χ_{-4}` sign flips. -/
theorem gaussTailBiasD_monotone_descent_and_inert_pairing :
    (∀ (z_qi_2 : ℝ) (norms : List ℕ) (n : ℕ), 0 < z_qi_2 → 2 ≤ n → (∀ m ∈ norms, 2 ≤ m) →
      gaussTailBiasD z_qi_2 norms - gaussTailBiasD z_qi_2 (n :: norms) =
        (gaussTailBiasD z_qi_2 norms + 1 / z_qi_2) * (2 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 4) ∧
      0 < gaussTailBiasD z_qi_2 norms - gaussTailBiasD z_qi_2 (n :: norms) ∧
      0 < gaussTailBiasD z_qi_2 norms + 1 / z_qi_2) ∧
    (∀ (z_qi_2 : ℝ) (norms : List ℕ), 0 < z_qi_2 →
      1 / z_qi_2 ^ 2 < (norms.map (fun n : ℕ => (1 - 1 / ((n : ℝ) ^ 2)) ^ 2)).prod →
      0 < gaussTailBiasD z_qi_2 norms) ∧
    (∀ x : ℝ, (1 - x) ^ 2 * (1 + x) ^ 2 = (1 - x ^ 2) ^ 2 ∧ (0 < x → x < 1 → (1 - x ^ 2) ^ 2 < 1)) ∧
    (∀ G_cat : ℝ, (915 / 1000 : ℝ) < G_cat → G_cat < (92 / 100 : ℝ) →
      0 < twistedChi4BiasD G_cat [3] ∧ twistedChi4BiasD G_cat [3, 5] < 0 ∧
      0 < twistedChi4BiasD G_cat [3, 5, 7, 11]) := by
  refine ⟨fun z_qi_2 norms n hz hn hnorms => ?_, fun z_qi_2 norms hz hprod => ?_,
    fun x => ⟨by ring, fun hx0 hx1 => ?_⟩, fun G hlo hhi => c4_guard_2_chi4_bias_sign_oscillation hlo hhi⟩
  · have hpos : ∀ ls : List ℕ, (∀ m ∈ ls, 2 ≤ m) →
        0 < (ls.map (fun m : ℕ => (1 - 1 / ((m : ℝ) ^ 2)) ^ 2)).prod := fun ls => by
      induction ls with
      | nil => intro _; norm_num
      | cons r rs ih =>
        intro hls; have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hls r List.mem_cons_self
        simp only [List.map_cons, List.prod_cons]
        exact mul_pos (sq_pos_of_pos (sub_pos.mpr ((div_lt_one (by nlinarith)).mpr (by nlinarith))))
          (ih fun y hy => hls y (List.mem_cons_of_mem r hy))
    have heq : gaussTailBiasD z_qi_2 norms - gaussTailBiasD z_qi_2 (n :: norms) =
        (gaussTailBiasD z_qi_2 norms + 1 / z_qi_2) * (2 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 4) := by
      unfold gaussTailBiasD; rw [List.map_cons, List.prod_cons]; ring
    have hadd : 0 < gaussTailBiasD z_qi_2 norms + 1 / z_qi_2 := by
      unfold gaussTailBiasD; rw [sub_add_cancel]; exact mul_pos hz (hpos norms hnorms)
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac : 0 < 2 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 4 := by
      rw [show 2 / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 4 = (2 * (n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 4 by
        field_simp [show (n : ℝ) ^ 4 ≠ 0 by positivity]]
      exact div_pos (by nlinarith) (by positivity)
    exact ⟨heq, heq ▸ mul_pos hadd hfac, hadd⟩
  · unfold gaussTailBiasD
    have hm := mul_lt_mul_of_pos_left hprod hz
    have hinv : z_qi_2 * (1 / z_qi_2 ^ 2) = 1 / z_qi_2 := by field_simp [hz.ne']
    linarith
  · have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have hx2_lt1 : x ^ 2 < 1 := by nlinarith
    have hsub_pos : 0 < 1 - x ^ 2 := sub_pos.mpr hx2_lt1
    have hsub_lt1 : 1 - x ^ 2 < 1 := by linarith
    nlinarith

/-- Recursive 2D `W²` divisor-profile trace supporting duplicate primary norms (e.g. `N(1±2i)=5`). -/
noncomputable def gaussW2Trace (v : ℤ) : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, R => f R
  | n :: ns, f, R =>
      gaussW2Trace v ns f R + (v - 1 : ℝ) * gaussW2Trace v ns f (R / (n : ℝ)) -
        (v : ℝ) * gaussW2Trace v ns f (R / ((n : ℝ) ^ 2))

/-- 2D odd-species trace `(S^{(1)} - S^{(-1)}) / 2`. -/
noncomputable def gaussOddSpeciesTrace (ns : List ℕ) (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  (gaussW2Trace 1 ns f R - gaussW2Trace (-1) ns f R) / 2

/-- 2D `W²` 2-term collapses (`v ∈ {0, 1}`), zero weight-sum, odd-species identity, and 4-source Euler check. -/
theorem gaussW2Trace_collapses_and_oddSpecies :
    (∀ ns f R, 2 * gaussOddSpeciesTrace ns f R = gaussW2Trace 1 ns f R - gaussW2Trace (-1) ns f R) ∧
    (∀ n ns f R, gaussW2Trace 0 (n :: ns) f R = gaussW2Trace 0 ns f R - gaussW2Trace 0 ns f (R / (n : ℝ))) ∧
    (∀ n ns f R, gaussW2Trace 1 (n :: ns) f R = gaussW2Trace 1 ns f R - gaussW2Trace 1 ns f (R / ((n : ℝ) ^ 2))) ∧
    (∀ (v : ℤ) (ns : List ℕ) (R : ℝ), ns ≠ [] → gaussW2Trace v ns (fun _ => 1) R = 0) ∧
    (∀ W R, 2 * oddSpeciesTrace W R = AnalyticGamorialContinuanceBridge.stageTraceS_param 1 W R -
      AnalyticGamorialContinuanceBridge.stageTraceS_param (-1) W R) ∧
    (∀ x0 x1 x2 x3 : ℝ,
      (1 + x0) * (1 + x1) * (1 + x2) * (1 + x3) -
        (1 - x0) * (1 - x1) * (1 - x2) * (1 - x3) =
      2 * (x0 + x1 + x2 + x3 + x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3)) := by
  have hzero : ∀ (v : ℤ) (ms : List ℕ) (x : ℕ) (r : ℝ),
      gaussW2Trace v (x :: ms) (fun _ => 1) r = 0 := fun v ms => by
    induction ms with
    | nil => intro x r; simp [gaussW2Trace]
    | cons y ys ih => intro x r; unfold gaussW2Trace; rw [ih y r, ih y (r / (x : ℝ)), ih y (r / ((x : ℝ) ^ 2))]; ring
  refine ⟨fun ns f R => by unfold gaussOddSpeciesTrace; ring,
    fun n ns f R => by
      change gaussW2Trace 0 ns f R + ((0 : ℤ) - 1 : ℝ) * gaussW2Trace 0 ns f (R / (n : ℝ)) -
        ((0 : ℤ) : ℝ) * gaussW2Trace 0 ns f (R / ((n : ℝ) ^ 2)) = _
      norm_num; ring,
    fun n ns f R => by
      change gaussW2Trace 1 ns f R + ((1 : ℤ) - 1 : ℝ) * gaussW2Trace 1 ns f (R / (n : ℝ)) -
        ((1 : ℤ) : ℝ) * gaussW2Trace 1 ns f (R / ((n : ℝ) ^ 2)) = _
      norm_num,
    fun v ns R hne => by cases ns with | nil => exact absurd rfl hne | cons x ms => exact hzero v ms x R,
    oddSpeciesTrace_eq_half_diff, fun x0 x1 x2 x3 => by ring⟩

-- ============================================================================
-- SECTION 4: QUADRANT ROTOR SUMS & `IO-GUARD-1..5` COMPLEX GUARDRAILS
-- ============================================================================

/-- Quadrant count `|{α ∈ S | Ω_G(α) % 4 = k}|` over `ℝ`. -/
noncomputable def quadrantCount (S : Finset GaussInt) (k : ℕ) : ℝ :=
  ((S.filter (fun α => gaussBigOmega α % 4 = k)).card : ℝ)

private lemma gaussQuarterTurnRotor_complex_split (m : ℕ) :
    (Complex.I ^ m =
        (((if m % 4 = 0 then (1 : ℝ) else 0) - (if m % 4 = 2 then (1 : ℝ) else 0) : ℝ) : ℂ) +
        (((if m % 4 = 1 then (1 : ℝ) else 0) - (if m % 4 = 3 then (1 : ℝ) else 0) : ℝ) : ℂ) * Complex.I) ∧
    ((-1 : ℝ) ^ m =
        ((if m % 4 = 0 then (1 : ℝ) else 0) + (if m % 4 = 2 then (1 : ℝ) else 0)) -
        ((if m % 4 = 1 then (1 : ℝ) else 0) + (if m % 4 = 3 then (1 : ℝ) else 0))) := by
  have hdiv : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
  have hI4 : Complex.I ^ m = Complex.I ^ (m % 4) := by
    conv_lhs => rw [← hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hm14 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m % 4) := by
    conv_lhs => rw [← hdiv, pow_add, pow_mul]; norm_num
  have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  match hr : m % 4 with
  | 0 => rw [hI4, hm14, hr]; exact ⟨by simp, by norm_num⟩
  | 1 => rw [hI4, hm14, hr]; exact ⟨by simp, by norm_num⟩
  | 2 => rw [hI4, hm14, hr]; exact ⟨by simp [Complex.I_sq], by norm_num⟩
  | 3 => rw [hI4, hm14, hr]; exact ⟨by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one]; simp, by norm_num⟩
  | _ + 4 => rw [hr] at hlt; linarith

/-- Exact 4-quadrant decomposition of the rotor and Liouville partial sums (`probe_io2.py`). -/
theorem quadrant_rotor_and_liouville_decomposition (S : Finset GaussInt) :
    (∑ α ∈ S, gaussIntToComplex (gaussQuarterTurnRotor α)) =
      ((quadrantCount S 0 - quadrantCount S 2 : ℝ) : ℂ) +
        ((quadrantCount S 1 - quadrantCount S 3 : ℝ) : ℂ) * Complex.I ∧
    (∑ α ∈ S, (-1 : ℝ) ^ gaussBigOmega α) =
      (quadrantCount S 0 + quadrantCount S 2) - (quadrantCount S 1 + quadrantCount S 3) := by
  have hqc : ∀ k : ℕ, ∑ α ∈ S, (if gaussBigOmega α % 4 = k then (1 : ℝ) else 0) = quadrantCount S k := fun k => by
    unfold quadrantCount
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hqcC : ∀ k : ℕ, ∑ α ∈ S, ((if gaussBigOmega α % 4 = k then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (quadrantCount S k : ℂ) := fun k => by rw [← Complex.ofReal_sum, hqc k]
  refine ⟨?_, ?_⟩
  · have hterm : ∀ α ∈ S, gaussIntToComplex (gaussQuarterTurnRotor α) =
        (((if gaussBigOmega α % 4 = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) -
          ((if gaussBigOmega α % 4 = 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) +
        (((if gaussBigOmega α % 4 = 1 then (1 : ℝ) else 0 : ℝ) : ℂ) -
          ((if gaussBigOmega α % 4 = 3 then (1 : ℝ) else 0 : ℝ) : ℂ)) * Complex.I := fun α _ => by
      rw [(gaussIntToComplex_quarterTurnRotor α).1, (gaussQuarterTurnRotor_complex_split _).1]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, hqcC 0, hqcC 2, hqcC 1, hqcC 3]
    push_cast; ring
  · have hterm : ∀ α ∈ S, (-1 : ℝ) ^ gaussBigOmega α =
        ((if gaussBigOmega α % 4 = 0 then (1 : ℝ) else 0) +
          (if gaussBigOmega α % 4 = 2 then (1 : ℝ) else 0)) -
        ((if gaussBigOmega α % 4 = 1 then (1 : ℝ) else 0) +
          (if gaussBigOmega α % 4 = 3 then (1 : ℝ) else 0)) := fun α _ =>
      (gaussQuarterTurnRotor_complex_split _).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hqc 0, hqc 2, hqc 1, hqc 3]

/-- Complex lifts of `IO-GUARD-1..5` negative controls (`probe_io5.py`, `io_probe_receipt.json`). -/
theorem io_guards_1_to_5_complex :
    (gaussIntToComplex (gaussFlatten ⟨2, 1⟩ * gaussFlatten ⟨1, 2⟩) = -5 * Complex.I ∧
      gaussIntToComplex (gaussFlatten (gaussPrimaryPart (⟨2, 1⟩ * ⟨1, 2⟩))) = -5 ∧
      gaussIntToComplex (gaussFlatten ⟨2, 1⟩ * gaussFlatten ⟨1, 2⟩) ≠
        gaussIntToComplex (gaussFlatten (gaussPrimaryPart (⟨2, 1⟩ * ⟨1, 2⟩)))) ∧
    (Complex.normSq (gaussIntToComplex ⟨5, 0⟩) = Complex.normSq (gaussIntToComplex ⟨3, 4⟩) ∧
      gaussExactSpeciesOf [(⟨1, 1⟩, 5)] = .SQ_A_C_A ∧
      gaussIntToComplex (gaussQuarterTurnRotor ⟨15, 75⟩) = Complex.I ∧
      ¬ isGaussPrimaryPrime ⟨15, 75⟩) ∧
    (¬ ∃ z : EisenInt, z * z = -1) ∧ (¬ ∃ z : GaussInt, z * z = z - 1) ∧
    (gaussIntToComplex (gaussFlatten ⟨3, 4⟩) = -3 - 4 * Complex.I ∧
      Complex.I * gaussIntToComplex ⟨3, 4⟩ = -4 + 3 * Complex.I ∧
      (∀ π : GaussInt, isGaussPrimaryPrime π → ¬ (π.im = 0 ∧ π.re % 4 = 3) →
        ImaginaryPrimePulseGeneratorBridge.bPulseGauss π ⟨9, 0⟩ = 0 ∧
        ImaginaryPrimePulseGeneratorBridge.bPulseGauss π ⟨3, 0⟩ = 0)) := by
  obtain ⟨_, _, h1_naive, h1_corr⟩ := io_guard_1_q1_carry_drift
  obtain ⟨h2_ns, _, _, _, _, h2_sp, _, _, _, _, h2_rot, h2_npr⟩ := io_guard_2_co_occupancy_and_omega5_witness
  obtain ⟨h3_e, h3_g, _, _⟩ := io_guard_3_unit_order_locks
  obtain ⟨⟨_, _, _, _, h4_fl, h4_rot⟩, h4_inert, _, _⟩ := io_guard_4_and_5_discrete_pulse_mutation_and_inert_drop
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, h2_sp, ?_, h2_npr⟩, h3_e, h3_g, ⟨?_, ?_, h4_inert⟩⟩
  · rw [h1_naive]; simp [gaussIntToComplex]; ring
  · rw [h1_corr]; simp [gaussIntToComplex]
  · rw [h1_naive, h1_corr]; intro h
    have him := congrArg GaussInt.im (gaussIntToComplex_injective h); simp at him
  · rw [gaussIntToComplex_normSq, gaussIntToComplex_normSq, h2_ns]
  · rw [h2_rot, gaussIntToComplex_gaussI]
  · rw [h4_fl]; simp [gaussIntToComplex]; ring
  · calc Complex.I * gaussIntToComplex ⟨3, 4⟩
        = gaussIntToComplex (gaussI * ⟨3, 4⟩) := by rw [map_mul, gaussIntToComplex_gaussI]
      _ = -4 + 3 * Complex.I := by rw [h4_rot]; simp [gaussIntToComplex]; ring

-- ============================================================================
-- SECTION 5: RUN-3 CAPSTONE SUMMARY (`ImaginaryQuarterTurnEulerAndBiasBridge`)
-- ============================================================================

/-- Bundled `#12b` theorem for `Run3ImaginaryOmegaFlatteningAndBurauHub`:
    complex `ℤ[i]` / `ℤ[ω]` / `D = 23` lifts, `V4-G01` Euler/DFT/GRH bridge,
    unsigned vs. `χ_{-4}` bias & 2D `W²` collapses, quadrant decomposition, and `IO-GUARD-1..5`. -/
theorem imaginary_quarter_turn_euler_and_bias_summary :
    (∀ α : GaussInt, ‖gaussIntToComplex (gaussFlatten α)‖ = ‖gaussIntToComplex α‖) ∧
    (∀ α : EisenInt, ‖eisenIntToComplex (eisenFlatten α)‖ = ‖eisenIntToComplex α‖) ∧
    (∀ (n : ℕ), 1 ≤ n → ¬ (23 ∣ n) →
      ((d23IdealParityRotor (d23Omega n) : ℤ) : ℂ) = (chi23Int (n : ℤ) : ℂ)) ∧
    (∀ (zp : ℂ), ‖zp‖ < 1 →
      (1 - Complex.I * zp)⁻¹ * (1 + Complex.I * zp)⁻¹ = (1 + zp * zp)⁻¹) ∧
    (∀ {A d : ℕ}, 2 ≤ d → d ∣ A →
      let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
      w ^ A = 1 ∧ w ≠ 1 ∧ Finset.sum (Finset.range A) (fun m => w ^ m) = 0) ∧
    (∀ (z_qi_2 : ℝ) (norms : List ℕ) (n : ℕ), 0 < z_qi_2 → 2 ≤ n → (∀ m ∈ norms, 2 ≤ m) →
      0 < gaussTailBiasD z_qi_2 norms - gaussTailBiasD z_qi_2 (n :: norms)) ∧
    (∀ G_cat : ℝ, (915 / 1000 : ℝ) < G_cat → G_cat < (92 / 100 : ℝ) →
      0 < twistedChi4BiasD G_cat [3] ∧ twistedChi4BiasD G_cat [3, 5] < 0 ∧
      0 < twistedChi4BiasD G_cat [3, 5, 7, 11]) ∧
    (∀ ns f R, 2 * gaussOddSpeciesTrace ns f R = gaussW2Trace 1 ns f R - gaussW2Trace (-1) ns f R) ∧
    (∀ S : Finset GaussInt,
      (∑ α ∈ S, gaussIntToComplex (gaussQuarterTurnRotor α)) =
        ((quadrantCount S 0 - quadrantCount S 2 : ℝ) : ℂ) +
          ((quadrantCount S 1 - quadrantCount S 3 : ℝ) : ℂ) * Complex.I) ∧
    (gaussIntToComplex (gaussQuarterTurnRotor ⟨15, 75⟩) = Complex.I ∧ ¬ isGaussPrimaryPrime ⟨15, 75⟩) :=
  ⟨fun α => (norm_gaussIntToComplex_flatten α).2,
   fun α => (eisenIntToComplex_flatten_and_chi3_lock.2.1 α).2,
   fun n hn hnd => (d23_complex_parity_and_class3_hnf_bridge.1 n hn hnd).1,
   fun zp hz => (quarter_turn_pair_and_liouville_factors zp hz).2.2.2.2.1,
   fun hd2 hdvd => bisected_anchor_dft_orthogonality hd2 hdvd,
   fun z norms n hz hn hnorms => (gaussTailBiasD_monotone_descent_and_inert_pairing.1 z norms n hz hn hnorms).2.1,
   fun G hlo hhi => gaussTailBiasD_monotone_descent_and_inert_pairing.2.2.2 G hlo hhi,
   fun ns f R => gaussW2Trace_collapses_and_oddSpecies.1 ns f R,
   fun S => (quadrant_rotor_and_liouville_decomposition S).1,
   ⟨io_guards_1_to_5_complex.2.1.2.2.1, io_guards_1_to_5_complex.2.1.2.2.2⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge
