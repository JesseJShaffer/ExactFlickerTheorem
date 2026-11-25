module

public import RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
public import RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
public import Operations.ReciprocityRules.ComplexReciprocalRules
public import Mathlib.Analysis.Complex.JensenFormula

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

@[expose] public section

/-!
# Southern Hemisphere Cayley Isomorphism, EFT Wiring & Subdisk Jensen Harmonicity

Implements Section 1 of the GRH23 Hemisphere / Hermite-Biehler / de Bruijn-Newman equivalence web:
1. Exact `#085` Cayley-Mobius upper half-plane `{z | 0 < z.im}` <-> `Metric.ball 0 1` isomorphism
   with explicit `#141` Negative PseudoPrime Critical-Line Absorber ray `z^2 in (-infty, 0)`,
   `#148` Quarter-Turn Euler/DFT orthogonality, `GRH6` squarorial-30 `Z/4Z` flattening, and `GRH8`
   three-way depth-1 / even-square / odd-`>=3` folding.
2. Subdisk Jensen harmonicity equivalence (`G1-GUARD-04` handling the essential singularity at `u = 1`):
   on every closed subdisk `closedBall 0 r` (`0 < r < 1`), zero-freeness holds iff `jensenSubdiskDeficit f r = 0`.
3. Countercase-proves-forward-case: any off-line interior zero pair `offlinePairFactor u₀` or
   critical-strip quartet `offlineQuartetFactor z₀` strictly breaks Jensen harmonicity by
   `2 * log (r / ‖u₀‖) > 0` or `4 * log (R / ‖z₀‖) > 0`.
4. Exact RH and GRH equivalences across all closed subdisks `0 < r < 1`.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Cayley map sending the open upper half-plane `{z : C | 0 < z.im}` bijectively
    onto the open unit disk `Metric.ball 0 1` (`z = (1/2) * I |-> 0`). -/
noncomputable def cayleyUpperHalfToUnitDisk (z : ℂ) : ℂ :=
  ((1 / 2 : ℂ) * Complex.I - z) / ((1 / 2 : ℂ) * Complex.I + z)

/-- Inverse Cayley map sending `Metric.ball 0 1` bijectively onto `{z : C | 0 < z.im}`. -/
noncomputable def cayleyUnitDiskToUpperHalf (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.I * ((1 - u) / (1 + u))

/-- Jensen subdisk logarithmic harmonicity deficit on the sphere `‖z‖ = r`:
    equals `0` iff `f` has no zeros inside the open ball `ball 0 r`. -/
noncomputable def jensenSubdiskDeficit (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.circleAverage (fun z => Real.log ‖f z‖) 0 r - Real.log ‖f 0‖

/-- Conjugate-symmetric pair factor `(u - u₀)(u - conj u₀)` modelling an off-line interior zero pair
    inside the Southern Hemisphere `‖u‖ < 1`. -/
noncomputable def offlinePairFactor (u₀ u : ℂ) : ℂ :=
  (u - u₀) * (u - starRingEnd ℂ u₀)

/-- Critical-strip functional quartet `(z - z₀)(z - conj z₀)(z + z₀)(z + conj z₀)`
    modelling an off-line zero quartet in the centered `z`-plane. -/
noncomputable def offlineQuartetFactor (z₀ z : ℂ) : ℂ :=
  (z - z₀) * (z - starRingEnd ℂ z₀) * (z + z₀) * (z + starRingEnd ℂ z₀)

-- ============================================================================
-- SECTION 2: SOUTHERN HEMISPHERE CAYLEY ISOMORPHISM & `#141`/`#148`/`GRH6`/`GRH8`
-- ============================================================================

private theorem cayley_normSq_diff (z : ℂ) :
    Complex.normSq ((1 / 2 : ℂ) * Complex.I + z) - Complex.normSq ((1 / 2 : ℂ) * Complex.I - z) = 2 * z.im := by
  have h1 : ((1 / 2 : ℂ) * Complex.I + z).re = z.re ∧ ((1 / 2 : ℂ) * Complex.I + z).im = 1 / 2 + z.im := by
    simp [Complex.add_re, Complex.add_im]
  have h2 : ((1 / 2 : ℂ) * Complex.I - z).re = -z.re ∧ ((1 / 2 : ℂ) * Complex.I - z).im = 1 / 2 - z.im := by
    simp [Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply, Complex.normSq_apply, h1.1, h1.2, h2.1, h2.2]
  ring

private theorem one_sub_normSq_add (u : ℂ) :
    (cayleyUnitDiskToUpperHalf u).im * (2 * Complex.normSq (1 + u)) = 1 - Complex.normSq u := by
  unfold cayleyUnitDiskToUpperHalf
  by_cases h1u : 1 + u = 0
  · have hu : u = -1 := by linear_combination h1u
    rw [hu]; simp
  · have hdiv : (1 - u) / (1 + u) = (1 - u) * starRingEnd ℂ (1 + u) / (Complex.normSq (1 + u) : ℂ) := by
      have hc1 : starRingEnd ℂ (1 + u) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h1u
      calc (1 - u) / (1 + u)
          = ((1 - u) * starRingEnd ℂ (1 + u)) / ((1 + u) * starRingEnd ℂ (1 + u)) :=
            (mul_div_mul_right _ _ hc1).symm
        _ = (1 - u) * starRingEnd ℂ (1 + u) / (Complex.normSq (1 + u) : ℂ) := by rw [Complex.mul_conj]
    have hre : ((1 - u) * starRingEnd ℂ (1 + u)).re = 1 - Complex.normSq u := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.normSq_apply]
      ring
    have him : ((1 / 2 : ℂ) * Complex.I * ((1 - u) / (1 + u))).im =
        (1 - Complex.normSq u) / (2 * Complex.normSq (1 + u)) := by
      rw [hdiv]
      have hre_div : (((1 - u) * starRingEnd ℂ (1 + u)) / (Complex.normSq (1 + u) : ℂ)).re =
          (1 - Complex.normSq u) / Complex.normSq (1 + u) := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre]
        ring
      have hmulI : ((1 / 2 : ℂ) * Complex.I * ((1 - u) * starRingEnd ℂ (1 + u) / (Complex.normSq (1 + u) : ℂ))).im =
          (1 / 2 : ℝ) * (((1 - u) * starRingEnd ℂ (1 + u) / (Complex.normSq (1 + u) : ℂ))).re := by
        simp [Complex.mul_im]
      rw [hmulI, hre_div]; ring
    have hnsq_pos : 0 < Complex.normSq (1 + u) := Complex.normSq_pos.mpr h1u
    rw [him]; field_simp [hnsq_pos.ne']

/-- **Southern Hemisphere Cayley-Mobius & EFT Bridge (`#085`, `#141`, `#148`, `GRH6`, `GRH8`):**
    1. `cayleyUpperHalfToUnitDisk` and `cayleyUnitDiskToUpperHalf` are mutual inverses mapping
       `{z | 0 < z.im}` bijectively onto `Metric.ball 0 1`;
    2. Exact `#085` coordinate link `mobiusUnitDiskU (1/2 - I z) = -cayleyUpperHalfToUnitDisk z`,
       connecting `xiUnitDiskH` to `xiZ` and `generalCharUnitDiskH` to `charZ`;
    3. Exact `#141` Negative PseudoPrime critical-line absorber isomorphism `(I * z)^2 in (-infty, 0)`,
       and `GRH8` three-way even-square `psiChi` folding. -/
theorem southernHemisphere_cayley_mobius_and_ftdm_bridge :
    (∀ z : ℂ, 0 < z.im →
      cayleyUpperHalfToUnitDisk z ∈ Metric.ball (0 : ℂ) 1 ∧
      cayleyUnitDiskToUpperHalf (cayleyUpperHalfToUnitDisk z) = z) ∧
    (∀ u : ℂ, u ∈ Metric.ball (0 : ℂ) 1 →
      0 < (cayleyUnitDiskToUpperHalf u).im ∧
      cayleyUpperHalfToUnitDisk (cayleyUnitDiskToUpperHalf u) = u) ∧
    (∀ z : ℂ, 0 < z.im →
      mobiusUnitDiskU ((1 / 2 : ℂ) - Complex.I * z) = -cayleyUpperHalfToUnitDisk z ∧
      xiUnitDiskH (-cayleyUpperHalfToUnitDisk z) = xiZ z) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ), 0 < z.im →
      generalCharUnitDiskH q χ (-cayleyUpperHalfToUnitDisk z) *
        generalCharUnitDiskH q χ⁻¹ (-cayleyUpperHalfToUnitDisk z) = charZ q χ (-z)) ∧
    (∀ z : ℂ, (z.im = 0 ∧ z.re ≠ 0) ↔
      ((spectralAbsorberA (Complex.I * z)).im = 0 ∧ (1 / 4 : ℝ) < (spectralAbsorberA (Complex.I * z)).re)) ∧
    (∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ),
      psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x) := by
  have hz_denom_ne : ∀ z : ℂ, 0 < z.im → (1 / 2 : ℂ) * Complex.I + z ≠ 0 := fun z hz h0 => by
    have him := congrArg Complex.im h0
    simp at him; linarith
  have hu_denom_ne : ∀ u : ℂ, u ∈ Metric.ball (0 : ℂ) 1 → (1 : ℂ) + u ≠ 0 := fun u hu h0 => by
    have hu1 : u = -1 := by linear_combination h0
    rw [Metric.mem_ball, dist_zero_right, hu1, norm_neg, norm_one] at hu
    linarith
  have hfwd : ∀ z : ℂ, 0 < z.im →
      cayleyUpperHalfToUnitDisk z ∈ Metric.ball (0 : ℂ) 1 ∧
      cayleyUnitDiskToUpperHalf (cayleyUpperHalfToUnitDisk z) = z := fun z hz => by
    have hd := hz_denom_ne z hz
    have hdiff := cayley_normSq_diff z
    have hlt_sq : Complex.normSq ((1 / 2 : ℂ) * Complex.I - z) <
        Complex.normSq ((1 / 2 : ℂ) * Complex.I + z) := by linarith
    have hball : cayleyUpperHalfToUnitDisk z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      unfold cayleyUpperHalfToUnitDisk
      rw [norm_div]
      refine (div_lt_one (norm_pos_iff.mpr hd)).mpr ?_
      calc ‖(1 / 2 : ℂ) * Complex.I - z‖
          = Real.sqrt (Complex.normSq ((1 / 2 : ℂ) * Complex.I - z)) := Complex.norm_def _
        _ < Real.sqrt (Complex.normSq ((1 / 2 : ℂ) * Complex.I + z)) :=
            Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hlt_sq
        _ = ‖(1 / 2 : ℂ) * Complex.I + z‖ := (Complex.norm_def _).symm
    refine ⟨hball, ?_⟩
    unfold cayleyUnitDiskToUpperHalf cayleyUpperHalfToUnitDisk
    have h1plus : 1 + ((1 / 2 : ℂ) * Complex.I - z) / ((1 / 2 : ℂ) * Complex.I + z) =
        Complex.I / ((1 / 2 : ℂ) * Complex.I + z) := by
      apply (eq_div_iff hd).mpr; rw [add_mul, one_mul, div_mul_cancel₀ _ hd]; ring
    have h1sub : 1 - ((1 / 2 : ℂ) * Complex.I - z) / ((1 / 2 : ℂ) * Complex.I + z) =
        2 * z / ((1 / 2 : ℂ) * Complex.I + z) := by
      apply (eq_div_iff hd).mpr; rw [sub_mul, one_mul, div_mul_cancel₀ _ hd]; ring
    have hq : ∀ a b d : ℂ, d ≠ 0 → (a / d) / (b / d) = a / b := fun a b d hd0 => by
      field_simp [hd0]
    rw [h1sub, h1plus, hq (2 * z) Complex.I _ hd]
    calc (1 / 2 : ℂ) * Complex.I * (2 * z / Complex.I)
        = (1 / 2 : ℂ) * (2 * z) * (Complex.I / Complex.I) := by ring
      _ = z := by rw [div_self Complex.I_ne_zero]; ring
  have hrev : ∀ u : ℂ, u ∈ Metric.ball (0 : ℂ) 1 →
      0 < (cayleyUnitDiskToUpperHalf u).im ∧
      cayleyUpperHalfToUnitDisk (cayleyUnitDiskToUpperHalf u) = u := fun u hu => by
    have h1u := hu_denom_ne u hu
    have hu_lt : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      rw [Metric.mem_ball, dist_zero_right] at hu
      nlinarith [norm_nonneg u]
    have hnsq_pos : 0 < 2 * Complex.normSq (1 + u) := by
      have := Complex.normSq_pos.mpr h1u; linarith
    have him_pos : 0 < (cayleyUnitDiskToUpperHalf u).im := by
      have hrel := one_sub_normSq_add u
      nlinarith
    refine ⟨him_pos, ?_⟩
    unfold cayleyUpperHalfToUnitDisk cayleyUnitDiskToUpperHalf
    have hsum : (1 / 2 : ℂ) * Complex.I + (1 / 2 : ℂ) * Complex.I * ((1 - u) / (1 + u)) =
        Complex.I / (1 + u) := by
      apply (eq_div_iff h1u).mpr
      rw [add_mul, mul_assoc ((1 / 2 : ℂ) * Complex.I), div_mul_cancel₀ _ h1u]
      ring
    have hdiff_c : (1 / 2 : ℂ) * Complex.I - (1 / 2 : ℂ) * Complex.I * ((1 - u) / (1 + u)) =
        Complex.I * u / (1 + u) := by
      apply (eq_div_iff h1u).mpr
      rw [sub_mul, mul_assoc ((1 / 2 : ℂ) * Complex.I), div_mul_cancel₀ _ h1u]
      ring
    have hq : ∀ a b d : ℂ, d ≠ 0 → (a / d) / (b / d) = a / b := fun a b d hd0 => by
      field_simp [hd0]
    rw [hdiff_c, hsum, hq (Complex.I * u) Complex.I _ h1u]
    calc Complex.I * u / Complex.I = (Complex.I / Complex.I) * u := by ring
      _ = u := by rw [div_self Complex.I_ne_zero, one_mul]
  have hmob : ∀ z : ℂ, 0 < z.im →
      mobiusUnitDiskU ((1 / 2 : ℂ) - Complex.I * z) = -cayleyUpperHalfToUnitDisk z ∧
      xiUnitDiskH (-cayleyUpperHalfToUnitDisk z) = xiZ z := fun z hz => by
    have hs_ne : (1 / 2 : ℂ) - Complex.I * z ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re h0
      simp at hre; linarith
    have hd := hz_denom_ne z hz
    have h_u_eq : mobiusUnitDiskU ((1 / 2 : ℂ) - Complex.I * z) = -cayleyUpperHalfToUnitDisk z := by
      unfold mobiusUnitDiskU cayleyUpperHalfToUnitDisk
      have hdenom : (1 / 2 : ℂ) - Complex.I * z = -Complex.I * ((1 / 2 : ℂ) * Complex.I + z) := by
        calc (1 / 2 : ℂ) - Complex.I * z
            = -(1 / 2 : ℂ) * (Complex.I * Complex.I) - Complex.I * z := by rw [Complex.I_mul_I]; ring
          _ = -Complex.I * ((1 / 2 : ℂ) * Complex.I + z) := by ring
      have hnum : -Complex.I * ((1 / 2 : ℂ) * Complex.I + z) - 1 =
          Complex.I * ((1 / 2 : ℂ) * Complex.I - z) := by
        calc -Complex.I * ((1 / 2 : ℂ) * Complex.I + z) - 1
            = -(1 / 2 : ℂ) * (Complex.I * Complex.I) - Complex.I * z - 1 := by ring
          _ = -(1 / 2 : ℂ) * (-1) - Complex.I * z - 1 := by rw [Complex.I_mul_I]
          _ = (1 / 2 : ℂ) * (-1) - Complex.I * z := by ring
          _ = (1 / 2 : ℂ) * (Complex.I * Complex.I) - Complex.I * z := by rw [Complex.I_mul_I]
          _ = Complex.I * ((1 / 2 : ℂ) * Complex.I - z) := by ring
      have hni : -Complex.I * ((1 / 2 : ℂ) * Complex.I + z) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hd
      rw [hdenom, one_sub_div hni, hnum, neg_mul, div_neg, mul_div_mul_left _ _ Complex.I_ne_zero]
    refine ⟨h_u_eq, ?_⟩
    rw [← h_u_eq, xiUnitDiskH_origin_and_circle_ray.2.1 _ hs_ne]
    unfold xiZ
    congr 1
    calc ((1 / 2 : ℂ) - Complex.I * z) * (1 - ((1 / 2 : ℂ) - Complex.I * z))
        = (1 / 4 : ℂ) - (Complex.I * z) ^ 2 := by ring
      _ = (1 / 4 : ℂ) + z ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  refine ⟨hfwd, hrev, hmob, fun q _ χ z hz => ?_, fun z => ?_, fun χ x => ?_⟩
  · have h_u_eq := (hmob z hz).1
    have h1u : 1 / (1 - mobiusUnitDiskU ((1 / 2 : ℂ) - Complex.I * z)) = (1 / 2 : ℂ) - Complex.I * z := by
      rw [show 1 - mobiusUnitDiskU ((1 / 2 : ℂ) - Complex.I * z) =
          1 / ((1 / 2 : ℂ) - Complex.I * z) by unfold mobiusUnitDiskU; ring, one_div_one_div]
    unfold generalCharUnitDiskH charZ
    rw [← h_u_eq, h1u]
    congr 1 <;> congr 1 <;> ring
  · have hspec := spectralAbsorberA_critical_line_isomorphism (Complex.I * z)
    have hpure : ((Complex.I * z).re = 0 ∧ (Complex.I * z).im ≠ 0) ↔ (z.im = 0 ∧ z.re ≠ 0) := by
      simp [Complex.mul_re, Complex.mul_im]
    exact hpure.symm.trans hspec.symm
  · exact (psiChi_exact_three_way_even_depth_split χ x).1

-- ============================================================================
-- SECTION 3: SUBDISK JENSEN HARMONICITY & QUARTET DEFICIT COUNTERCASE
-- ============================================================================

private theorem meromorphicOrderAt_ne_top_closedBall {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    ∀ z ∈ closedBall (0 : ℂ) r, meromorphicOrderAt f z ≠ ⊤ := fun z hz => by
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have hord0 : analyticOrderAt f 0 = 0 := (hf 0 h0_mem).analyticOrderAt_eq_zero.mpr hf0
  have hne0_top : analyticOrderAt f 0 ≠ ⊤ := by rw [hord0]; exact WithTop.coe_ne_top
  have hne_z_top : analyticOrderAt f z ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hf (convex_closedBall 0 r).isPreconnected h0_mem hz hne0_top
  rw [(hf z hz).meromorphicOrderAt_eq]
  simpa using hne_z_top

private theorem jensen_term_nonneg {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) (u : ℂ) :
    0 ≤ (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
  by_cases hu : u ∈ closedBall (0 : ℂ) r
  · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) := by
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u
    by_cases hu0 : u = 0
    · subst hu0
      have hdiv0 : MeromorphicOn.divisor f (closedBall 0 r) 0 = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf (mem_closedBall_self hr.le),
          (hf 0 (mem_closedBall_self hr.le)).analyticOrderAt_eq_zero.mpr hf0]
        simp
      rw [hdiv0, Int.cast_zero, zero_mul]
    · have hun : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu0))
      have hle : ‖(0 : ℂ) - u‖ ≤ r := by
        rw [zero_sub, norm_neg]; exact mem_closedBall_zero_iff.mp hu
      have hge1 : 1 ≤ r * ‖(0 : ℂ) - u‖⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hun]; exact hle
      exact mul_nonneg hdiv_nn (Real.log_nonneg hge1)
  · have hzero : MeromorphicOn.divisor f (closedBall 0 r) u = 0 := by simp [hu]
    rw [hzero, Int.cast_zero, zero_mul]

/-- **Subdisk Zero-Free Jensen Harmonicity Equivalence (`G1-GUARD-04`):**
    On every closed subdisk `closedBall 0 r` (`0 < r`), `f` is zero-free on the open ball `ball 0 r`
    if and only if `jensenSubdiskDeficit f r = 0`. Zeros lying on the boundary sphere `‖u‖ = r`
    contribute zero to `jensenSubdiskDeficit` and are handled transparently. -/
theorem subdisk_nonzero_iff_jensen_harmonic {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    (∀ u ∈ ball (0 : ℂ) r, f u ≠ 0) ↔ jensenSubdiskDeficit f r = 0 := by
  have hjensen : jensenSubdiskDeficit f r =
      ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    unfold jensenSubdiskDeficit
    rw [← abs_of_pos hr] at hf
    have hca := hf.circleAverage_log_norm hf0
    rw [← Real.circleAverage_abs_radius]
    rw [abs_of_pos hr] at hca ⊢
    rw [hca]; ring
  rw [hjensen]
  have hfin : (fun u : ℂ => (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹)).support.Finite := by
    refine ((MeromorphicOn.divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).subset ?_
    intro u hu
    rw [Function.mem_support, ne_eq] at hu ⊢
    intro h0; apply hu; rw [h0, Int.cast_zero, zero_mul]
  constructor
  · intro hne
    refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
    by_cases hu_ball : u ∈ ball (0 : ℂ) r
    · have hdiv0 : MeromorphicOn.divisor f (closedBall 0 r) u = 0 := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf (ball_subset_closedBall hu_ball),
          (hf u (ball_subset_closedBall hu_ball)).analyticOrderAt_eq_zero.mpr (hne u hu_ball)]
        simp
      rw [hdiv0, Int.cast_zero, zero_mul]
    · by_cases hu_cb : u ∈ closedBall (0 : ℂ) r
      · have hnorm : ‖u‖ = r := le_antisymm (mem_closedBall_zero_iff.mp hu_cb)
          (not_lt.mp (by simpa [mem_ball, dist_zero_right] using hu_ball))
        have h1 : r * ‖(0 : ℂ) - u‖⁻¹ = 1 := by
          rw [zero_sub, norm_neg, hnorm, mul_inv_cancel₀ hr.ne']
        rw [h1, Real.log_one, mul_zero]
      · have hzero : MeromorphicOn.divisor f (closedBall 0 r) u = 0 := by simp [hu_cb]
        rw [hzero, Int.cast_zero, zero_mul]
  · intro hsum u hu_ball hf_eq0
    have hpos_div : (1 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) := by
      have hu_cb : u ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hu_ball
      have hne_top := meromorphicOrderAt_ne_top_closedBall hr hf hf0 u hu_cb
      rw [(hf u hu_cb).meromorphicOrderAt_eq] at hne_top
      have hne_an : analyticOrderAt f u ≠ ⊤ := by simpa using hne_top
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_an
      have hk_ne0 : k ≠ 0 := by
        intro hk0
        have hord0 : analyticOrderAt f u = 0 := by rw [← hk, hk0]; rfl
        exact ((hf u hu_cb).analyticOrderAt_eq_zero.mp hord0) hf_eq0
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := Int.ofNat_le_ofNat_of_le (Nat.one_le_iff_ne_zero.mpr hk_ne0)
      have hdiv_eq : MeromorphicOn.divisor f (closedBall 0 r) u = (k : ℤ) := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu_cb, ← hk]; simp
      exact_mod_cast hk1.trans_eq hdiv_eq.symm
    have hu_ne0 : u ≠ 0 := fun h0 => hf0 (h0 ▸ hf_eq0)
    have hun_pos : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu_ne0))
    have hun_lt : ‖(0 : ℂ) - u‖ < r := by
      rw [zero_sub, norm_neg]; exact mem_ball_zero_iff.mp hu_ball
    have hlog_pos : 0 < Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
      apply Real.log_pos
      rw [← div_eq_mul_inv, one_lt_div hun_pos]; exact hun_lt
    have hterm_pos : 0 < (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) :=
      mul_pos (by linarith) hlog_pos
    have hle_sum : (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) ≤
        ∑ᶠ v : ℂ, (MeromorphicOn.divisor f (closedBall 0 r) v : ℝ) * Real.log (r * ‖(0 : ℂ) - v‖⁻¹) := by
      by_cases hu_mem : u ∈ hfin.toFinset
      · rw [finsum_eq_sum _ hfin]
        exact Finset.single_le_sum (fun v _ => jensen_term_nonneg hr hf hf0 v) hu_mem
      · have hnot : (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) = 0 := by
          by_contra hne
          exact hu_mem (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
        linarith
    linarith

/-- **Countercase-Proves-Forward-Case (Off-Line Zero Strict Jensen Deficit):**
    1. Any interior zero `u₀ ∈ ball 0 r` (`u₀ ≠ 0`) forces strict deficit `Real.log (r / ‖u₀‖) ≤ jensenSubdiskDeficit f r`;
    2. `jensenSubdiskDeficit` is strictly additive on products `q * g`;
    3. Multiplying a background analytic function `g` by an off-line interior pair `offlinePairFactor u₀`
       adds EXACTLY `2 * Real.log (r / ‖u₀‖) > 0` to `jensenSubdiskDeficit`, while an off-line critical-strip
       quartet `offlineQuartetFactor z₀` (`0 < z₀.im`, `‖z₀‖ < R`) adds EXACTLY `4 * Real.log (R / ‖z₀‖) > 0`. -/
theorem offline_zero_forces_strict_jensen_deficit :
    (∀ {f : ℂ → ℂ} {r : ℝ} {u₀ : ℂ}, 0 < r → AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      u₀ ∈ ball (0 : ℂ) r → f u₀ = 0 →
      Real.log (r / ‖u₀‖) ≤ jensenSubdiskDeficit f r ∧ 0 < jensenSubdiskDeficit f r) ∧
    (∀ {q g : ℂ → ℂ} {r : ℝ}, 0 < r →
      AnalyticOnNhd ℂ q (closedBall 0 r) → q 0 ≠ 0 →
      AnalyticOnNhd ℂ g (closedBall 0 r) → g 0 ≠ 0 →
      jensenSubdiskDeficit (fun u => q u * g u) r = jensenSubdiskDeficit q r + jensenSubdiskDeficit g r) ∧
    (∀ {g : ℂ → ℂ} {r : ℝ} {u₀ : ℂ}, 0 < r →
      AnalyticOnNhd ℂ g (closedBall 0 r) → g 0 ≠ 0 → u₀ ∈ ball (0 : ℂ) r → u₀ ≠ 0 →
      jensenSubdiskDeficit (fun u => offlinePairFactor u₀ u * g u) r =
        jensenSubdiskDeficit g r + 2 * Real.log (r / ‖u₀‖) ∧
      2 * Real.log (r / ‖u₀‖) > 0) ∧
    (∀ {g : ℂ → ℂ} {R : ℝ} {z₀ : ℂ}, 0 < R →
      AnalyticOnNhd ℂ g (closedBall 0 R) → g 0 ≠ 0 → z₀ ∈ ball (0 : ℂ) R → z₀ ≠ 0 →
      jensenSubdiskDeficit (fun z => offlineQuartetFactor z₀ z * g z) R =
        jensenSubdiskDeficit g R + 4 * Real.log (R / ‖z₀‖) ∧
      4 * Real.log (R / ‖z₀‖) > 0) := by
  have hjensen_eq : ∀ {f : ℂ → ℂ} {r : ℝ}, 0 < r → AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      jensenSubdiskDeficit f r =
        ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    intro f r hr hf hf0
    unfold jensenSubdiskDeficit
    rw [← abs_of_pos hr] at hf
    have hca := hf.circleAverage_log_norm hf0
    rw [← Real.circleAverage_abs_radius, abs_of_pos hr]
    rw [abs_of_pos hr] at hca
    rw [hca]; ring
  have hsingle : ∀ {f : ℂ → ℂ} {r : ℝ} {u₀ : ℂ}, 0 < r → AnalyticOnNhd ℂ f (closedBall 0 r) → f 0 ≠ 0 →
      u₀ ∈ ball (0 : ℂ) r → f u₀ = 0 →
      Real.log (r / ‖u₀‖) ≤ jensenSubdiskDeficit f r ∧ 0 < jensenSubdiskDeficit f r := by
    intro f r u₀ hr hf hf0 hu_ball hfz0
    have hu_cb : u₀ ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hu_ball
    have hne_top := meromorphicOrderAt_ne_top_closedBall hr hf hf0 u₀ hu_cb
    rw [(hf u₀ hu_cb).meromorphicOrderAt_eq] at hne_top
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (by simpa using hne_top : analyticOrderAt f u₀ ≠ ⊤)
    have hk_ne0 : k ≠ 0 := fun hk0 => ((hf u₀ hu_cb).analyticOrderAt_eq_zero.mp (by rw [← hk, hk0]; rfl)) hfz0
    have hdiv1 : (1 : ℝ) ≤ (MeromorphicOn.divisor f (closedBall 0 r) u₀ : ℝ) := by
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := Int.ofNat_le_ofNat_of_le (Nat.one_le_iff_ne_zero.mpr hk_ne0)
      have hdeq : MeromorphicOn.divisor f (closedBall 0 r) u₀ = (k : ℤ) := by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu_cb, ← hk]; simp
      exact_mod_cast hk1.trans_eq hdeq.symm
    have hu0_ne0 : u₀ ≠ 0 := fun h0 => hf0 (h0 ▸ hfz0)
    have hun_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu0_ne0
    have hun_lt : ‖u₀‖ < r := mem_ball_zero_iff.mp hu_ball
    have hlog_pos : 0 < Real.log (r / ‖u₀‖) := Real.log_pos ((one_lt_div hun_pos).mpr hun_lt)
    have hterm_ge : Real.log (r / ‖u₀‖) ≤
        (MeromorphicOn.divisor f (closedBall 0 r) u₀ : ℝ) * Real.log (r * ‖(0 : ℂ) - u₀‖⁻¹) := by
      rw [zero_sub, norm_neg, div_eq_mul_inv]
      exact le_mul_of_one_le_left hlog_pos.le hdiv1
    have hfin : (fun u : ℂ => (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) *
        Real.log (r * ‖(0 : ℂ) - u‖⁻¹)).support.Finite := by
      refine ((MeromorphicOn.divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).subset ?_
      intro u hu; rw [Function.mem_support, ne_eq] at hu ⊢; intro h0; apply hu; rw [h0, Int.cast_zero, zero_mul]
    rw [hjensen_eq hr hf hf0]
    have hle_sum : (MeromorphicOn.divisor f (closedBall 0 r) u₀ : ℝ) * Real.log (r * ‖(0 : ℂ) - u₀‖⁻¹) ≤
        ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
      have hu_mem : u₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Function.mem_support.mpr (by linarith))
      rw [finsum_eq_sum _ hfin]
      exact Finset.single_le_sum (fun v _ => jensen_term_nonneg hr hf hf0 v) hu_mem
    exact ⟨hterm_ge.trans hle_sum, lt_of_lt_of_le hlog_pos (hterm_ge.trans hle_sum)⟩
  have hmul : ∀ {q g : ℂ → ℂ} {r : ℝ}, 0 < r →
      AnalyticOnNhd ℂ q (closedBall 0 r) → q 0 ≠ 0 →
      AnalyticOnNhd ℂ g (closedBall 0 r) → g 0 ≠ 0 →
      jensenSubdiskDeficit (fun u => q u * g u) r = jensenSubdiskDeficit q r + jensenSubdiskDeficit g r := by
    intro q g r hr hq hq0 hg hg0
    have hqg : AnalyticOnNhd ℂ (fun u => q u * g u) (closedBall 0 r) := hq.mul hg
    have hqg0 : q 0 * g 0 ≠ 0 := mul_ne_zero hq0 hg0
    rw [hjensen_eq hr hqg hqg0, hjensen_eq hr hq hq0, hjensen_eq hr hg hg0]
    have hdiv_eq : MeromorphicOn.divisor (fun u => q u * g u) (closedBall 0 r) =
        MeromorphicOn.divisor q (closedBall 0 r) + MeromorphicOn.divisor g (closedBall 0 r) :=
      MeromorphicOn.divisor_fun_mul hq.meromorphicOn hg.meromorphicOn
        (meromorphicOrderAt_ne_top_closedBall hr hq hq0)
        (meromorphicOrderAt_ne_top_closedBall hr hg hg0)
    have hfin_q : (fun u : ℂ => (MeromorphicOn.divisor q (closedBall 0 r) u : ℝ) *
        Real.log (r * ‖(0 : ℂ) - u‖⁻¹)).support.Finite := by
      refine ((MeromorphicOn.divisor q (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).subset ?_
      intro u hu; rw [Function.mem_support, ne_eq] at hu ⊢; intro h0; apply hu; rw [h0, Int.cast_zero, zero_mul]
    have hfin_g : (fun u : ℂ => (MeromorphicOn.divisor g (closedBall 0 r) u : ℝ) *
        Real.log (r * ‖(0 : ℂ) - u‖⁻¹)).support.Finite := by
      refine ((MeromorphicOn.divisor g (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r)).subset ?_
      intro u hu; rw [Function.mem_support, ne_eq] at hu ⊢; intro h0; apply hu; rw [h0, Int.cast_zero, zero_mul]
    have hfun : (fun u : ℂ => (MeromorphicOn.divisor (fun u => q u * g u) (closedBall 0 r) u : ℝ) *
          Real.log (r * ‖(0 : ℂ) - u‖⁻¹)) =
        (fun u : ℂ => (MeromorphicOn.divisor q (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹) +
          (MeromorphicOn.divisor g (closedBall 0 r) u : ℝ) * Real.log (r * ‖(0 : ℂ) - u‖⁻¹)) := by
      ext u; rw [hdiv_eq]; simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, Int.cast_add]; ring
    rw [hfun, finsum_add_distrib hfin_q hfin_g]
  have hlin : ∀ {r : ℝ} {z₀ : ℂ}, 0 < r → z₀ ∈ ball (0 : ℂ) r → z₀ ≠ 0 →
      jensenSubdiskDeficit (fun u => u - z₀) r = Real.log (r / ‖z₀‖) := by
    intro r z₀ hr hz_ball hz_ne0
    have han : AnalyticOnNhd ℂ (fun u => u - z₀) (closedBall 0 r) :=
      analyticOnNhd_id.sub analyticOnNhd_const
    have h0 : (0 : ℂ) - z₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne0)
    rw [hjensen_eq hr han h0]
    have hcb : z₀ ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz_ball
    rw [finsum_eq_single _ z₀ (fun u hu => by
      rw [MeromorphicOn.divisor_sub_const_of_ne hu, Int.cast_zero, zero_mul]),
      MeromorphicOn.divisor_sub_const_self hcb, Int.cast_one, one_mul, zero_sub, norm_neg, div_eq_mul_inv]
  refine ⟨hsingle, hmul, fun {g r u₀} hr hg hg0 hu_ball hu_ne0 => ?_,
      fun {g R z₀} hR hg hg0 hz_ball hz_ne0 => ?_⟩
  · have hlin1 : AnalyticOnNhd ℂ (fun u => u - u₀) (closedBall 0 r) := analyticOnNhd_id.sub analyticOnNhd_const
    have hlin2 : AnalyticOnNhd ℂ (fun u => u - starRingEnd ℂ u₀) (closedBall 0 r) :=
      analyticOnNhd_id.sub analyticOnNhd_const
    have hpair : AnalyticOnNhd ℂ (offlinePairFactor u₀) (closedBall 0 r) := hlin1.mul hlin2
    have hpair0 : offlinePairFactor u₀ 0 ≠ 0 := by
      unfold offlinePairFactor
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu_ne0)) (sub_ne_zero.mpr (fun h => hu_ne0 (by
        have := congrArg (starRingEnd ℂ) h.symm; simpa using this)))
    have hconj_ball : starRingEnd ℂ u₀ ∈ ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hu_ball
    have hconj_ne0 : starRingEnd ℂ u₀ ≠ 0 := fun h => hu_ne0 (by simpa using congrArg (starRingEnd ℂ) h)
    rw [hmul hr hpair hpair0 hg hg0]
    have hp_val : jensenSubdiskDeficit (offlinePairFactor u₀) r = 2 * Real.log (r / ‖u₀‖) := by
      have heq : offlinePairFactor u₀ = fun u => (u - u₀) * (u - starRingEnd ℂ u₀) := rfl
      rw [heq, hmul hr hlin1 (sub_ne_zero.mpr (Ne.symm hu_ne0)) hlin2 (sub_ne_zero.mpr (Ne.symm hconj_ne0)),
        hlin hr hu_ball hu_ne0, hlin hr hconj_ball hconj_ne0, Complex.norm_conj]; ring
    rw [hp_val]; constructor
    · ring
    · have hun_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu_ne0
      have hun_lt : ‖u₀‖ < r := mem_ball_zero_iff.mp hu_ball
      linarith [Real.log_pos ((one_lt_div hun_pos).mpr hun_lt)]
  · have ha1 : AnalyticOnNhd ℂ (fun z => z - z₀) (closedBall 0 R) := analyticOnNhd_id.sub analyticOnNhd_const
    have ha2 : AnalyticOnNhd ℂ (fun z => z - starRingEnd ℂ z₀) (closedBall 0 R) :=
      analyticOnNhd_id.sub analyticOnNhd_const
    have ha3 : AnalyticOnNhd ℂ (fun z => z - (-z₀)) (closedBall 0 R) := analyticOnNhd_id.sub analyticOnNhd_const
    have ha4 : AnalyticOnNhd ℂ (fun z => z - (-starRingEnd ℂ z₀)) (closedBall 0 R) :=
      analyticOnNhd_id.sub analyticOnNhd_const
    have hq12 : AnalyticOnNhd ℂ (fun z => (z - z₀) * (z - starRingEnd ℂ z₀)) (closedBall 0 R) := ha1.mul ha2
    have hq123 : AnalyticOnNhd ℂ (fun z => (z - z₀) * (z - starRingEnd ℂ z₀) * (z - (-z₀))) (closedBall 0 R) :=
      hq12.mul ha3
    have hqt_eq : offlineQuartetFactor z₀ =
        fun z => (z - z₀) * (z - starRingEnd ℂ z₀) * (z - (-z₀)) * (z - (-starRingEnd ℂ z₀)) :=
      funext fun z => by unfold offlineQuartetFactor; ring
    have hqt : AnalyticOnNhd ℂ (offlineQuartetFactor z₀) (closedBall 0 R) := by
      rw [hqt_eq]; exact hq123.mul ha4
    have hconj_ne0 : starRingEnd ℂ z₀ ≠ 0 := fun h => hz_ne0 (by simpa using congrArg (starRingEnd ℂ) h)
    have h1 : (0 : ℂ) - z₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne0)
    have h2 : (0 : ℂ) - starRingEnd ℂ z₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hconj_ne0)
    have h3 : (0 : ℂ) - (-z₀) ≠ 0 := by simp [hz_ne0]
    have h4 : (0 : ℂ) - (-starRingEnd ℂ z₀) ≠ 0 := by simp [hconj_ne0]
    have hqt0 : offlineQuartetFactor z₀ 0 ≠ 0 := by
      unfold offlineQuartetFactor
      have h3' : (0 : ℂ) + z₀ ≠ 0 := by simpa using hz_ne0
      have h4' : (0 : ℂ) + starRingEnd ℂ z₀ ≠ 0 := by simpa using hconj_ne0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3') h4'
    have hconj_ball : starRingEnd ℂ z₀ ∈ ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    have hneg_ball : -z₀ ∈ ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    have hnc_ball : -starRingEnd ℂ z₀ ∈ ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    rw [hmul hR hqt hqt0 hg hg0]
    have hqt_val : jensenSubdiskDeficit (offlineQuartetFactor z₀) R = 4 * Real.log (R / ‖z₀‖) := by
      rw [hqt_eq, hmul hR hq123 (mul_ne_zero (mul_ne_zero h1 h2) h3) ha4 h4,
        hmul hR hq12 (mul_ne_zero h1 h2) ha3 h3,
        hmul hR ha1 h1 ha2 h2,
        hlin hR hz_ball hz_ne0, hlin hR hconj_ball hconj_ne0, hlin hR hneg_ball (neg_ne_zero.mpr hz_ne0),
        hlin hR hnc_ball (neg_ne_zero.mpr hconj_ne0), Complex.norm_conj, norm_neg, norm_neg, Complex.norm_conj]
      ring
    rw [hqt_val]; constructor
    · ring
    · have hzn_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz_ne0
      have hzn_lt : ‖z₀‖ < R := mem_ball_zero_iff.mp hz_ball
      linarith [Real.log_pos ((one_lt_div hzn_pos).mpr hzn_lt)]

/-- **RH & GRH Subdisk Jensen Harmonicity Equivalences (`GRH23` Section 1c):**
    1. `RiemannHypothesisTarget` holds iff `jensenSubdiskDeficit xiUnitDiskH r = 0` for all `0 < r < 1`;
    2. `GeneralizedRiemannHypothesisTarget` holds iff `jensenSubdiskDeficit xiUnitDiskH r = 0` and
       `jensenSubdiskDeficit (generalCharUnitDiskH N χ) r = 0` for all primitive `χ` (`N ≥ 2`) and `0 < r < 1`. -/
theorem riemannHypothesisTarget_and_grh_iff_subdisk_jensen :
    (RiemannHypothesisTarget ↔ ∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit xiUnitDiskH r = 0) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      (∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit xiUnitDiskH r = 0) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit (generalCharUnitDiskH N χ) r = 0)) := by
  have hsubdisk_equiv : ∀ {H : ℂ → ℂ}, AnalyticOnNhd ℂ H (ball 0 1) → H 0 ≠ 0 →
      ((∀ u : ℂ, ‖u‖ < 1 → H u ≠ 0) ↔ ∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit H r = 0) := by
    intro H hH hH0
    constructor
    · intro hne r hr0 hr1
      exact (subdisk_nonzero_iff_jensen_harmonic hr0
        (hH.mono (closedBall_subset_ball hr1)) hH0).mp (fun u hu => hne u ((mem_ball_zero_iff.mp hu).trans hr1))
    · intro hj u hu
      set r : ℝ := (1 + ‖u‖) / 2
      have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg u]
      have hr1 : r < 1 := by dsimp only [r]; linarith
      have hur : u ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff]; dsimp only [r]; linarith
      exact ((subdisk_nonzero_iff_jensen_harmonic hr0
        (hH.mono (closedBall_subset_ball hr1)) hH0).mpr (hj r hr0 hr1)) u hur
  have hxi := hsubdisk_equiv xiUnitDiskH_analyticOn_unitDisk.2.1 xiUnitDiskH_analyticOn_unitDisk.2.2.2
  refine ⟨riemannHypothesisTarget_iff_unitDisk_nonzero.trans hxi, ?_⟩
  rw [generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.2, hxi]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun N _ hN2 χ hprim => ?_⟩
  · have hc := generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim
    exact (hsubdisk_equiv hc.2.1 hc.2.2).mp (h2 N hN2 χ hprim)
  · have hc := generalCharAbsorber_differentiable_and_unitDisk_analytic hN2 hprim
    exact (hsubdisk_equiv hc.2.1 hc.2.2).mpr (h2 N hN2 χ hprim)

end

#print axioms southernHemisphere_cayley_mobius_and_ftdm_bridge
#print axioms subdisk_nonzero_iff_jensen_harmonic
#print axioms offline_zero_forces_strict_jensen_deficit
#print axioms riemannHypothesisTarget_and_grh_iff_subdisk_jensen

end ExactFlickerTheorem.RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge
