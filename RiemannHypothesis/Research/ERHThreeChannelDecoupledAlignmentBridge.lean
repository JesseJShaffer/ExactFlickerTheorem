module

public import RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
public import RiemannHypothesis.Research.WeilDynamicAnchorGuard42AndSchurBridge
public import RiemannHypothesis.Research.JensenWedgeExactMuCutoffAndGuard43Bridge
public import RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussI gaussNormSq gauss_mul_re gauss_mul_im)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
  (omcLowerPrimes2D omcUpperPrimes2D omcWitnessPA2D omcMissSet2D omcCCSet2D
   omc_six_cardinality_conservation_2d gaussPow cayleyU chebyshevT inv3D inv3D_involutive
   inv3D_cylinder_to_hornTorus inv3D_cylinder_nested_flog_disjoint inv3D_divisorHyperbola_to_lemniscate)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge
  (eisenAdd2D eisenNormSq2D IsEisenPrime2D eisenOmcLowerPrimes2D eisenOmcUpperPrimes2D
   eisenOmcWitnessPA2D eisenOmcMissSet2D eisenOmcCCSet2D eisen_omc_six_cardinality_conservation_2d
   r12_guard_zw1_real_axis_collapse r12_guard_zw1_2d_midpoint_recovery cayley_x2_squier_h3_cone_unification)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP bigOmega5UP_mul omegaQuarterTurnRotor omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
  (gaussOffsetFromLPF gaussOffsetFromGPF gaussPowerStepOffset gauss_three_genealogical_tdm_distances_identities)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge
  (u085 inOpenCrescent085 glogRecip glogRecip_recurrence erh_crescent_master_exclusion eulerTailBias)
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge (dirichletEulerTail)
open ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
  (newtonianDisk085 newtonianCircle085 u085_newtonian_exponent_pencil beltramiTensor
   beltramiTensor_det_eq_one beltramiTensor_local_shell_cond_le_nine stage10_c3_canonical_eulerTail_alignment)
open ExactFlickerTheorem.RiemannHypothesis.Research.WeilDynamicAnchorGuard42AndSchurBridge
  (weilGramQuadForm weilSignedDiscrepancy vecNormSq signedWeilGram_positivity_and_rayleigh_split)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (jensenPoly WeilExplicitPositivityContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.KimLeeBesselPhaseConcentrationEngine (kimLeeRadius kimLeeDiscRadius)
open ExactFlickerTheorem.RiemannHypothesis.Research.JensenWedgeExactMuCutoffAndGuard43Bridge
  (jensenPoly_derivative_eq_mul_shift exactMu_kimLeeRadius_compression_and_d64_witness)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (isSingleSourceFlicker)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge (TrueWeilExplicitFormulaContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  (primePowerWeilSum shiftedGaussianConv primeLogGaussianWeilKernel)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilFiniteRectContourBridge (xiZeta)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge
  (dirichletArchAndPoleSide zetaArchAndPoleSide
   riemannZeta_weilExplicitFormula_unconditional_discharge
   primitive_dirichlet_weilExplicitFormula_unconditional_discharge)

/-!
# ERH v2.0.1 Three-Channel Decoupled Stage-10 Alignment Bridge (`14A-M2`)

Unconditionally formalizes three decoupled alignment channels linking ExactFlickerTheorem's
2D complex OMC, `NativeOmegaV4`, and `#085` dual-crescent engines to Stage-10 analytic interfaces:
1. **Channel 1 (`erh_channel1_lemniscate_2dOMC_timing_alignment`):** `ℤ[i]`/`ℤ[ω]` 6-cardinality
   2D OMC conservation, `Route 3D-C` rational inversion (`inv3D`, horn-torus cylinders, nested
   `flog` disjointness, divisor-hyperbola lemniscate), `R12-GUARD-ZW1` & Cayley–Squier `H₃` cone
   unification, 4-chain genealogical TDM timing identities, and honest **2D-leaf** Beltrami
   regularity (`3592105.pdf` §12: `det = 1` on `‖μ‖ < 1`, local shell condition number `≤ 9` on
   `‖μ‖ ≤ 1/2`), stacked into disjoint 3D fibers via `inv3D_cylinder_nested_flog_disjoint`.
2. **Channel 2 (`qamOmegaSignal`, `omegaQuarterTurnRotor_toComplex_eq_pow_I`,
   `qamOmegaSignal_three_modes_and_parity_antiphase`):** complete multiplicativity of
   `r ^ (bigOmega5UP n) * exp(i * Θ(n))`, exact `GaussInt ↪ ℂ` rotor embedding (`I ^ m`), and the
   three modes `r = 1, I, -1` separating prime pairs `(-1, -1)` from even-`Ω` pairs `(+1, +1)`
   against `R12-GUARD-TP1`.
3. **Channel 3 (`rmhb_collocation_aliasing_split`, `erh_channel3_rmhb_weil_jensen_crescent_alignment`):**
   exact `RMHB` collocation-aliasing split, signed Weil Rayleigh splitting (`RH-GUARD-42`),
   unconditional Wall #1 Guinand–Weil discharges (`ζ` and primitive `L(s, χ)`), `C2` downward
   Jensen derivative-shift interlacing & exact-`μ_n` compression, `Glog` recurrence, `#085`
   crescent master exclusion, and `14A-M1` Newtonian exponent pencil & Stage-10 `C3` alignment.

**Honest Scope Notice:** All results proved here are unconditional algebraic, geometric, or
analytic bridge identities. Open Stage-10 closure walls (`C1`: global dynamic-anchor Weil
positivity; `C2`: all-degree low-shift Jensen hyperbolicity across `0 ≤ n < N_*(d)`; `C3`:
uniform Euler-tail unit-ball stabilization `‖L_{>B}(s, χ) - 1‖ < 1` on `1/2 < Re(s) < 1`)
remain explicitly separated and unassumed; this module neither overclaims RH/GRH/ERH closure
nor treats those open walls as closed or blocked.
-/

-- ============================================================================
-- SECTION 1: CHANNEL 1 — 2D OMC (`ℤ[i]`, `ℤ[ω]`), LEMNISCATE, TIMING & 2D BELTRAMI LEAVES
-- ============================================================================

/-- Public Prop bundle for Channel 1 (`ℤ[i]`/`ℤ[ω]` 2D OMC, `inv3D`, 4-chain timing, 2D Beltrami). -/
abbrev ERHChannel1AlignmentProp : Prop :=
  ((∀ (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)),
      (omcLowerPrimes2D W_win).card = (omcWitnessPA2D E W_win).card + (omcMissSet2D E W_win).card ∧
      (omcWitnessPA2D E W_win).card + W_win.card =
        (omcLowerPrimes2D W_win).card + (omcUpperPrimes2D E W_win).card + (omcCCSet2D E W_win).card) ∧
   (∀ (Rsq : ℚ), Rsq ≠ 0 → ∀ (v : ℚ × ℚ × ℚ), v ≠ (0, 0, 0) → inv3D Rsq (inv3D Rsq v) = v) ∧
   (∀ (Rsq r₀ : ℚ), r₀ ≠ 0 → ∀ (x y z : ℚ), x ^ 2 + y ^ 2 = r₀ ^ 2 →
      let (X, Y, Z) := inv3D Rsq (x, y, z); (X ^ 2 + Y ^ 2 + Z ^ 2) ^ 2 = (Rsq ^ 2 / r₀ ^ 2) * (X ^ 2 + Y ^ 2)) ∧
   (∀ (Rsq r₁ r₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℚ), Rsq ≠ 0 → 0 < r₁ → 0 < r₂ → r₁ ≠ r₂ →
      x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2 → x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2 →
      inv3D Rsq (x₁, y₁, z₁) ≠ inv3D Rsq (x₂, y₂, z₂)) ∧
   (∀ (Rsq N x y : ℚ), N ≠ 0 → x * y = N →
      let (X, Y, _) := inv3D Rsq (x, y, 0); (X ^ 2 + Y ^ 2) ^ 2 = (Rsq ^ 2 / N) * X * Y)) ∧
  ((∀ (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)),
      (eisenOmcLowerPrimes2D W_win).card = (eisenOmcWitnessPA2D E W_win).card + (eisenOmcMissSet2D E W_win).card ∧
      (eisenOmcWitnessPA2D E W_win).card + W_win.card =
        (eisenOmcLowerPrimes2D W_win).card + (eisenOmcUpperPrimes2D E W_win).card + (eisenOmcCCSet2D E W_win).card) ∧
   (∀ (E₀ a b : ℤ), E₀ % 3 ≠ 1 → 2 ≤ a → 2 ≤ b → a + b = E₀ → ¬ (IsEisenPrime2D (a, 0) ∧ IsEisenPrime2D (b, 0))) ∧
   (eisenAdd2D (6, 1) (6, -1) = (12, 0) ∧ eisenNormSq2D (6, 1) = 31 ∧ eisenNormSq2D (6, -1) = 43 ∧
    (6, 1) ∈ eisenOmcWitnessPA2D (12, 0) {(6, 1)} ∧ 0 < (eisenOmcWitnessPA2D (12, 0) {(6, 1)}).card ∧
    eisenAdd2D (9, 2) (9, -2) = (18, 0) ∧ eisenNormSq2D (9, 2) = 67 ∧ eisenNormSq2D (9, -2) = 103 ∧
    (9, 2) ∈ eisenOmcWitnessPA2D (18, 0) {(9, 2)} ∧ 0 < (eisenOmcWitnessPA2D (18, 0) {(9, 2)}).card ∧
    eisenAdd2D (10, 3) (10, -3) = (20, 0) ∧ eisenNormSq2D (10, 3) = 79 ∧ eisenNormSq2D (10, -3) = 139 ∧
    (10, 3) ∈ eisenOmcWitnessPA2D (20, 0) {(10, 3)} ∧ 0 < (eisenOmcWitnessPA2D (20, 0) {(10, 3)}).card) ∧
   (∀ (a b : ℤ), (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0 →
      (chebyshevT 2 (((a : ℚ) ^ 2 - (b : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)) > 0 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
      ((cayleyU (gaussPow (a, b) 2).1 (gaussPow (a, b) 2).2).1 > 0 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
      (4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
      ((((⟨b, a⟩ : GaussInt) ^ 2).re) ^ 2 > (((⟨b, a⟩ : GaussInt) ^ 2).im) ^ 2 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2))) ∧
  (∀ (α lpf m_one gpf lpf_cof π : GaussInt) (e : ℕ),
    (α = m_one * gpf →
      gaussOffsetFromGPF m_one gpf = α - gpf ∧
      gaussNormSq α - gaussNormSq gpf = (gaussNormSq m_one - 1) * gaussNormSq gpf) ∧
    (α = lpf * lpf_cof →
      gaussOffsetFromLPF α lpf = lpf * (lpf_cof - 1) ∧
      gaussNormSq (gaussOffsetFromLPF α lpf) = gaussNormSq lpf * gaussNormSq (lpf_cof - 1) ∧
      (gaussNormSq lpf ≤ gaussNormSq lpf_cof →
        gaussNormSq lpf * (gaussNormSq lpf - 1) ≤ gaussNormSq α - gaussNormSq lpf)) ∧
    (1 ≤ e →
      gaussPowerStepOffset (π ^ e) (π ^ (e - 1)) = π ^ (e - 1) * (π - 1) ∧
      gaussNormSq (π ^ e) - gaussNormSq (π ^ (e - 1)) = gaussNormSq π ^ (e - 1) * (gaussNormSq π - 1))) ∧
  ((∀ {μ : ℂ}, ‖μ‖ < 1 → (beltramiTensor μ).det = 1) ∧
   (∀ {μ : ℂ}, ‖μ‖ ≤ 1 / 2 → ((1 + ‖μ‖) / (1 - ‖μ‖)) ^ 2 ≤ 9))

/-- **Channel 1 Alignment (`erh_channel1_lemniscate_2dOMC_timing_alignment`):**
    Bundles `ℤ[i]`/`ℤ[ω]` 2D OMC conservation, `Route 3D-C` inversion & horn-torus `flog` leaf
    disjointness, `R12-GUARD-ZW1` & Cayley–Squier cone unification, 4-chain genealogical TDM
    timing identities, and 2D-leaf Beltrami regularity (`3592105.pdf` §12). -/
theorem erh_channel1_lemniscate_2dOMC_timing_alignment : ERHChannel1AlignmentProp :=
  ⟨⟨omc_six_cardinality_conservation_2d, inv3D_involutive, inv3D_cylinder_to_hornTorus,
    inv3D_cylinder_nested_flog_disjoint, inv3D_divisorHyperbola_to_lemniscate⟩,
   ⟨eisen_omc_six_cardinality_conservation_2d, r12_guard_zw1_real_axis_collapse,
    r12_guard_zw1_2d_midpoint_recovery, cayley_x2_squier_h3_cone_unification⟩,
   gauss_three_genealogical_tdm_distances_identities,
   ⟨fun {_} hμ => beltramiTensor_det_eq_one hμ,
    fun {_} hμ => beltramiTensor_local_shell_cond_le_nine hμ⟩⟩

-- ============================================================================
-- SECTION 2: CHANNEL 2 — TARGETED `Ω` SIGNAL (`NativeOmegaV4` + `Model-B` + QAM)
-- ============================================================================

/-- Multiplicative `Ω`-driven QAM signal `r ^ (bigOmega5UP n) * exp(i * Θ(n))`. -/
noncomputable def qamOmegaSignal (r : ℂ) (Θ : ℕ → ℝ) (n : ℕ) : ℂ :=
  r ^ (bigOmega5UP n) * Complex.exp (Complex.I * (Θ n : ℂ))

/-- Complete multiplicativity of `qamOmegaSignal r Θ` on `m, n ≥ 1` for additive phase `Θ`. -/
theorem qamOmegaSignal_mul (r : ℂ) {Θ : ℕ → ℝ}
    (hΘ : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Θ (m * n) = Θ m + Θ n)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    qamOmegaSignal r Θ (m * n) = qamOmegaSignal r Θ m * qamOmegaSignal r Θ n := by
  unfold qamOmegaSignal
  rw [bigOmega5UP_mul hm hn, pow_add, hΘ m n hm hn]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- Exact complex embedding of `NativeOmegaV4`'s discrete `GaussInt` quarter-turn rotor. -/
theorem omegaQuarterTurnRotor_toComplex_eq_pow_I (m : ℕ) :
    (((omegaQuarterTurnRotor m).re : ℂ) + Complex.I * ((omegaQuarterTurnRotor m).im : ℂ)) =
      Complex.I ^ m := by
  induction m with
  | zero =>
    unfold omegaQuarterTurnRotor
    simp
  | succ k ih =>
    unfold omegaQuarterTurnRotor at ih ⊢
    rw [pow_succ, pow_succ, gauss_mul_re, gauss_mul_im]
    have hre : gaussI.re = 0 := rfl
    have him : gaussI.im = 1 := rfl
    rw [hre, him]
    simp only [mul_zero, mul_one, zero_sub, add_zero, Int.cast_neg]
    rw [← ih]
    calc -((gaussI ^ k).im : ℂ) + Complex.I * ((gaussI ^ k).re : ℂ)
        = ((gaussI ^ k).re : ℂ) * Complex.I + (-1 : ℂ) * ((gaussI ^ k).im : ℂ) := by ring
      _ = ((gaussI ^ k).re : ℂ) * Complex.I + Complex.I ^ 2 * ((gaussI ^ k).im : ℂ) := by
            rw [Complex.I_sq]
      _ = (((gaussI ^ k).re : ℂ) + Complex.I * ((gaussI ^ k).im : ℂ)) * Complex.I := by ring

/-- Public Prop bundle for the three `qamOmegaSignal` modes (`r = 1, I, -1`) & parity antiphase. -/
abbrev ERHChannel2ThreeModesProp : Prop :=
  (∀ (Θ : ℕ → ℝ) (n : ℕ), qamOmegaSignal 1 Θ n = Complex.exp (Complex.I * (Θ n : ℂ))) ∧
  (∀ n : ℕ,
    qamOmegaSignal Complex.I (fun _ => 0) n = Complex.I ^ (bigOmega5UP n) ∧
    (((omegaQuarterTurnRotor (bigOmega5UP n)).re : ℂ) +
      Complex.I * ((omegaQuarterTurnRotor (bigOmega5UP n)).im : ℂ)) =
      qamOmegaSignal Complex.I (fun _ => 0) n ∧
    omegaQuarterTurnRotor (bigOmega5UP n) * omegaQuarterTurnRotor (bigOmega5UP n) =
      GaussInt.mk ((-1 : ℤ) ^ (bigOmega5UP n)) 0) ∧
  (∀ n : ℕ, qamOmegaSignal (-1) (fun _ => 0) n = (-1 : ℂ) ^ (bigOmega5UP n)) ∧
  (∀ a b : ℕ, bigOmega5UP a = 1 → bigOmega5UP b = 1 →
    (qamOmegaSignal (-1) (fun _ => 0) a, qamOmegaSignal (-1) (fun _ => 0) b) = ((-1 : ℂ), (-1 : ℂ)) ∧
    qamOmegaSignal Complex.I (fun _ => 0) a * qamOmegaSignal Complex.I (fun _ => 0) b = (-1 : ℂ)) ∧
  (∀ a b : ℕ, Even (bigOmega5UP a) → Even (bigOmega5UP b) →
    (qamOmegaSignal (-1) (fun _ => 0) a, qamOmegaSignal (-1) (fun _ => 0) b) = ((1 : ℂ), (1 : ℂ)) ∧
    (qamOmegaSignal (-1) (fun _ => 0) a, qamOmegaSignal (-1) (fun _ => 0) b) ≠ ((-1 : ℂ), (-1 : ℂ)))

/-- **Three Modes & `Ω`-Parity Separation (`R12-GUARD-TP1`):**
    Unifies `r = 1` (pure additive phase), `r = I` (`NativeOmegaV4` quarter-turn rotor & Liouville
    square), and `r = -1` (`Model-B` Liouville parity separating prime pairs from even-`Ω` pairs). -/
theorem qamOmegaSignal_three_modes_and_parity_antiphase : ERHChannel2ThreeModesProp := by
  have hzero : ∀ (r : ℂ) (n : ℕ), qamOmegaSignal r (fun _ => 0) n = r ^ (bigOmega5UP n) := by
    intro r n; unfold qamOmegaSignal; simp
  refine ⟨fun Θ n => by unfold qamOmegaSignal; rw [one_pow, one_mul],
    fun n =>
      ⟨hzero Complex.I n,
       (omegaQuarterTurnRotor_toComplex_eq_pow_I (bigOmega5UP n)).trans (hzero Complex.I n).symm,
       (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (bigOmega5UP n)).1⟩,
    fun n => hzero (-1) n,
    fun a b ha hb => by
      rw [hzero (-1) a, hzero (-1) b, hzero Complex.I a, hzero Complex.I b, ha, hb,
        pow_one, pow_one]
      exact ⟨rfl, Complex.I_mul_I⟩,
    fun a b ha hb => by
      have hpair : (qamOmegaSignal (-1) (fun _ => 0) a, qamOmegaSignal (-1) (fun _ => 0) b) =
          ((1 : ℂ), (1 : ℂ)) := by
        rw [hzero (-1) a, hzero (-1) b, ha.neg_one_pow, hb.neg_one_pow]
      refine ⟨hpair, ?_⟩
      rw [hpair]
      intro hEq
      have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re (congrArg Prod.fst hEq)
      linarith⟩

-- ============================================================================
-- SECTION 3: CHANNEL 3 — `RMHB` ALIASING, SIGNED WEIL, `C2` JENSEN & `C3` CRESCENT
-- ============================================================================

/-- **Exact `RMHB` Collocation-Aliasing Matrix Split:**
    For any left inverse `Estar * E = 1`, projection onto low modes splits identically into exact
    low-mode recovery plus `(Estar * E1) *ᵥ f_high`, collapsing to `f_low` when `Estar * E1 = 0`. -/
theorem rmhb_collocation_aliasing_split {R : Type*} [CommRing R] {K M H : ℕ}
    (Estar : Matrix (Fin K) (Fin M) R) (E : Matrix (Fin M) (Fin K) R)
    (E1 : Matrix (Fin M) (Fin H) R) (f_low : Fin K → R) (f_high : Fin H → R)
    (h_proj : Estar * E = 1) :
    Estar.mulVec (E.mulVec f_low + E1.mulVec f_high) = f_low + (Estar * E1).mulVec f_high ∧
    (Estar * E1 = 0 → Estar.mulVec (E.mulVec f_low + E1.mulVec f_high) = f_low) := by
  have hadd : ∀ u v : Fin M → R, Estar.mulVec (u + v) = Estar.mulVec u + Estar.mulVec v := by
    intro u v; funext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsplit : Estar.mulVec (E.mulVec f_low + E1.mulVec f_high) = f_low + (Estar * E1).mulVec f_high := by
    rw [hadd, Matrix.mulVec_mulVec, h_proj, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  refine ⟨hsplit, fun h0 => ?_⟩
  have hzero : (0 : Matrix (Fin K) (Fin H) R).mulVec f_high = 0 := by
    funext i; simp [Matrix.mulVec, dotProduct]
  rw [hsplit, h0, hzero, add_zero]

/-- Public Prop bundle for Channel 3 (`RMHB`, Signed Weil, Guinand–Weil Wall #1, `C2`, `C3`). -/
abbrev ERHChannel3AlignmentProp : Prop :=
  (∀ {K M H : ℕ} (Estar : Matrix (Fin K) (Fin M) ℂ) (E : Matrix (Fin M) (Fin K) ℂ)
    (E1 : Matrix (Fin M) (Fin H) ℂ) (f_low : Fin K → ℂ) (f_high : Fin H → ℂ),
    Estar * E = 1 →
    Estar.mulVec (E.mulVec f_low + E1.mulVec f_high) = f_low + (Estar * E1).mulVec f_high ∧
    (Estar * E1 = 0 → Estar.mulVec (E.mulVec f_low + E1.mulVec f_high) = f_low)) ∧
  (∀ {M : ℕ} (Gpos Gneg : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (lamMin lamNeg : ℝ),
    lamMin * vecNormSq c ≤ weilGramQuadForm Gpos c →
    weilGramQuadForm Gneg c ≤ lamNeg * vecNormSq c →
    (lamMin - lamNeg) * vecNormSq c ≤ weilSignedDiscrepancy Gpos Gneg c ∧
    (weilSignedDiscrepancy Gpos Gneg c < 0 → lamMin < lamNeg)) ∧
  ((∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
      ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ,
        (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ xiZeta (ρ k) = 0)) ∧
        (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
          zetaArchAndPoleSide N_cut α t₀ σ f +
            (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1))
              (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
            ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
        ((∀ k : ℕ, (ρ k).re = 1 / 2) →
          TrueWeilExplicitFormulaContract
            (fun f => zetaArchAndPoleSide N_cut α t₀ σ f +
              (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1))
                (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)
            (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
          WeilExplicitPositivityContract
            (fun f => zetaArchAndPoleSide N_cut α t₀ σ f +
              (primePowerWeilSum (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1))
                (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re))) ∧
   (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
      ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ,
        (∀ k : ℕ, 0 < (ρ k).re ∧ (ρ k).re < 1 ∧ (m k = 0 ∨ DirichletCharacter.completedLFunction χ (ρ k) = 0)) ∧
        (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
          dirichletArchAndPoleSide χ N_cut α t₀ σ f +
            (primePowerWeilSum (fun n => χ (n : ZMod N))
              (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re =
            ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
        ((∀ k : ℕ, (ρ k).re = 1 / 2) →
          TrueWeilExplicitFormulaContract
            (fun f => dirichletArchAndPoleSide χ N_cut α t₀ σ f +
              (primePowerWeilSum (fun n => χ (n : ZMod N))
                (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)
            (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re) ∧
          WeilExplicitPositivityContract
            (fun f => dirichletArchAndPoleSide χ N_cut α t₀ σ f +
              (primePowerWeilSum (fun n => χ (n : ZMod N))
                (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re)))) ∧
  ((∀ (γ : ℕ → ℝ) (d n : ℕ),
      Polynomial.derivative (jensenPoly γ (d + 1) n) = Polynomial.C ((d + 1 : ℝ)) * jensenPoly γ d (n + 1)) ∧
   (∀ {n d : ℕ} {U : ℝ}, 2 ≤ n → 0 < U → 4 * (d : ℝ) * U ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) →
      (d : ℝ) ≤ kimLeeRadius n U ∧ (d : ℝ) ≤ kimLeeDiscRadius (8 * d * Nat.ceil (U ^ 2) + 1) U)) ∧
  ((∀ {w : ℂ}, Complex.Gamma (1 + w) ≠ 0 → (1 + glogRecip (w + 1)) * (1 + w) = 1 + glogRecip w) ∧
   (∀ {s : ℂ}, s ≠ 0 → inOpenCrescent085 (u085 s) → 1 / 2 < s.re ∧ s.re < 1)) ∧
  (((∀ {s : ℂ}, s ≠ 0 → s.re = 1 / 2 →
      (∀ {k : ℕ}, 1 ≤ k → newtonianCircle085 k (u085 ((k : ℂ) * s))) ∧
      ‖u085 s‖ = 1 ∧ ‖u085 ((2 : ℂ) * s) - (1 / 2 : ℂ)‖ = 1 / 2) ∧
    (∀ {s : ℂ}, 1 / 2 < s.re → s.re < 1 →
      inOpenCrescent085 (u085 s) ∧
      ∀ {k : ℕ}, 2 ≤ k →
        newtonianDisk085 k (u085 ((k : ℂ) * s)) ∧
        ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2 ∧ ¬ inOpenCrescent085 (u085 ((k : ℂ) * s)))) ∧
   ((∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ},
      0 < s.re → 0 < (dirichletEulerTail χ B s).re → DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ},
      s ≠ 0 → inOpenCrescent085 (u085 s) → ‖dirichletEulerTail χ B s - 1‖ < 1 →
        1 / 2 < s.re ∧ s.re < 1 ∧ 0 < (dirichletEulerTail χ B s).re ∧ DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N},
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {s : ℂ}, s.im ≠ 0 →
        1 - 1 / (4300 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re → DirichletCharacter.LFunction χ s ≠ 0) ∧
    (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N},
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {b : ℝ},
        1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ b → b ≤ 1 →
        ((∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) ↔
          0 < (DirichletCharacter.LFunction χ (b : ℂ)).re)) ∧
    (∀ {L : ℝ}, 915 / 1000 < L → L < 9165 / 10000 →
      0 < eulerTailBias L (1 - (-1 : ℝ) / 3 ^ 2) ∧
      eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2)) < 0 ∧
      0 < eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2) * (1 - (-1 : ℝ) / 7 ^ 2) * (1 - (-1 : ℝ) / 11 ^ 2)) ∧
      eulerTailBias L ((1 - (-1 : ℝ) / 3 ^ 2) * (1 - (1 : ℝ) / 5 ^ 2) * (1 - (-1 : ℝ) / 7 ^ 2) * (1 - (-1 : ℝ) / 11 ^ 2) * (1 - (1 : ℝ) / 13 ^ 2)) < 0)))

/-- **Channel 3 Alignment (`erh_channel3_rmhb_weil_jensen_crescent_alignment`):**
    Packages `RMHB` collocation-aliasing split, signed Weil Rayleigh splitting, Wall #1
    unconditional Guinand–Weil discharges, `C2` downward Jensen interlacing & exact-`μ_n`
    compression, `Glog` recurrence, `#085` crescent master exclusion, and `14A-M1` alignment. -/
theorem erh_channel3_rmhb_weil_jensen_crescent_alignment : ERHChannel3AlignmentProp :=
  ⟨fun {_ _ _} Estar E E1 f_low f_high h_proj => rmhb_collocation_aliasing_split Estar E E1 f_low f_high h_proj,
   fun {_} Gpos Gneg c lamMin lamNeg hpos hneg => signedWeilGram_positivity_and_rayleigh_split Gpos Gneg c lamMin lamNeg hpos hneg,
   ⟨fun N_cut {_} hα t₀ {_} hσ => riemannZeta_weilExplicitFormula_unconditional_discharge N_cut hα t₀ hσ,
    fun {_} _ hN2 {_} h_prim N_cut {_} hα t₀ {_} hσ =>
      primitive_dirichlet_weilExplicitFormula_unconditional_discharge hN2 h_prim N_cut hα t₀ hσ⟩,
   ⟨jensenPoly_derivative_eq_mul_shift,
    fun {_ _ _} hn2 hU hcut => exactMu_kimLeeRadius_compression_and_d64_witness hn2 hU hcut⟩,
   ⟨fun {_} hG => glogRecip_recurrence hG, fun {_} hs hc => erh_crescent_master_exclusion hs hc⟩,
   ⟨u085_newtonian_exponent_pencil, stage10_c3_canonical_eulerTail_alignment⟩⟩

-- ============================================================================
-- SECTION 4: FLAGSHIP STAGE-10 ALIGNMENT CAPSTONE (`ERH v2.0.1`)
-- ============================================================================

/-- **Flagship ERH v2.0.1 Stage-10 Hardened Three-Channel Alignment Capstone:**
    Unifies Channel 1 (2D OMC, `inv3D`, 4-chain timing, 2D Beltrami leaves), Channel 2 (`Ω`-driven
    multiplicative QAM family & `NativeOmegaV4` / `Model-B` parity separation), and Channel 3
    (`RMHB` aliasing, signed Weil, unconditional Guinand–Weil Wall #1, `C2` downward Jensen,
    `Glog`, and `14A-M1` dual-crescent `C3` alignment), keeping open walls `C1/C2/C3` unassumed. -/
theorem erh_v2_0_1_stage10_hardened_alignment_capstone :
    ERHChannel1AlignmentProp ∧
    ((∀ (r : ℂ) {Θ : ℕ → ℝ}, (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Θ (m * n) = Θ m + Θ n) →
        ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
          qamOmegaSignal r Θ (m * n) = qamOmegaSignal r Θ m * qamOmegaSignal r Θ n) ∧
     ERHChannel2ThreeModesProp) ∧
    ERHChannel3AlignmentProp :=
  ⟨erh_channel1_lemniscate_2dOMC_timing_alignment,
   ⟨fun r {_} hΘ {_ _} hm hn => qamOmegaSignal_mul r hΘ hm hn,
    qamOmegaSignal_three_modes_and_parity_antiphase⟩,
   erh_channel3_rmhb_weil_jensen_crescent_alignment⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
