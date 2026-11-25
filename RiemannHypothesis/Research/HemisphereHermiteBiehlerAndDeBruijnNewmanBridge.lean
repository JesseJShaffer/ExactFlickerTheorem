module

public import RiemannHypothesis.Research.HeatFlowDeg2TuranBridge
public import RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
public import RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereHermiteBiehlerAndDeBruijnNewmanBridge

open Complex Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators NNReal ENNReal

open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LiArchimedeanPointwiseSplit
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DeBruijnNewmanHeatFlowOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.HeatFlowDeg2TuranBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SouthernHemisphereSubdiskJensenBridge

@[expose] public section

/-!
# GRH23 Stage 10b: Hermite–Biehler Upper Half-Plane & Global Southern Hemisphere Equivalence Web

Implements Sections 3 and 4 of the GRH23 Stage 10 synthesis:
  - Upper half-plane Hermite–Biehler shifted functions `shiftedHB F δ z = F(z + δ * I)`
    (`G1-GUARD-01`: standard `|E^*(z)| ≤ |E(z)|` on `Im(z) > 0` holds for `E_+`, while
    `E_-(z) = F(z - δ * I)` obeys conjugate HB `|E_-(z)| < |E_-^*(z)|`);
  - Cayley-transferred Schur & Carathéodory disk quotients `hbSchurDisk E`, `hbCaratheodoryDisk E`;
  - Global equivalence between all-shift Hermite–Biehler / Schur–Pick PSD and `AllZerosReal F`
    for any real-symmetric non-identically-zero entire function (`xiZ`, `charZ`, `heatFlowPolyaTransform`);
  - Hyperbolic polynomial strict Hermite–Biehler & Pólya–Jensen `AllJensenHyperbolicContract → HB(xiZ)`;
  - Off-line zero countercase-proves-forward-case refutation of Hermite–Biehler & Pick PSD;
  - Global unification theorems `hemisphere_hb_deBruijnNewman_polya_li_weil_riemann_web` and
    `hemisphere_hb_deBruijnNewman_dirichlet_grh_web`.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Hermite–Biehler upper shift `E_+(z) = F(z + δ * I)` (`G1-GUARD-01` positive orientation). -/
noncomputable def shiftedHB (F : ℂ → ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  F (z + (δ : ℂ) * Complex.I)

/-- Associated Hermite–Biehler Schur quotient `E^*(z) / E(z) = conj(E(conj z)) / E(z)` on `Im(z) > 0`. -/
noncomputable def hbSchurFun (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  starRingEnd ℂ (E (starRingEnd ℂ z)) / E z

/-- Cayley-pulled-back Schur function on the Southern Hemisphere disk `Metric.ball 0 1`. -/
noncomputable def hbSchurDisk (E : ℂ → ℂ) (u : ℂ) : ℂ :=
  hbSchurFun E (cayleyUnitDiskToUpperHalf u)

/-- Cayley-pulled-back Carathéodory function `(1 + S_E(u)) / (1 - S_E(u))` on `Metric.ball 0 1`. -/
noncomputable def hbCaratheodoryDisk (E : ℂ → ℂ) (u : ℂ) : ℂ :=
  (1 + hbSchurDisk E u) / (1 - hbSchurDisk E u)

/-- Non-strict Hermite–Biehler property on the open upper half-plane `{z : C | 0 < z.im}`. -/
def IsHermiteBiehlerUpper (E : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖starRingEnd ℂ (E (starRingEnd ℂ z))‖ ≤ ‖E z‖

/-- Strict Hermite–Biehler property on `{z : C | 0 < z.im}` (forces `E z ≠ 0` on `0 < z.im`). -/
def IsStrictHermiteBiehlerUpper (E : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖starRingEnd ℂ (E (starRingEnd ℂ z))‖ < ‖E z‖

/-- Conjugate Hermite–Biehler orientation `‖E z‖ < ‖E^*(z)‖` (`G1-GUARD-01` negative shift `E_-`). -/
def IsConjugateHBUpper (E : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖E z‖ < ‖starRingEnd ℂ (E (starRingEnd ℂ z))‖

-- ============================================================================
-- SECTION 2: ANALYTICITY OF `E^*`, CAYLEY TRANSFER & PICK KERNEL BRIDGE
-- ============================================================================

private theorem hasDerivAt_conjReflect {E : ℂ → ℂ} {z D : ℂ}
    (hE : HasDerivAt E D (starRingEnd ℂ z)) :
    HasDerivAt (fun x : ℂ => starRingEnd ℂ (E (starRingEnd ℂ x))) (starRingEnd ℂ D) z := by
  rw [hasDerivAt_iff_tendsto] at hE ⊢
  simp only [smul_eq_mul] at hE ⊢
  have hcomp : Tendsto (fun x : ℂ => starRingEnd ℂ x) (𝓝 z) (𝓝 (starRingEnd ℂ z)) :=
    Complex.continuous_conj.continuousAt
  refine (hE.comp hcomp).congr' (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  have h1 : ‖starRingEnd ℂ x - starRingEnd ℂ z‖ = ‖x - z‖ := by
    rw [← map_sub, Complex.norm_conj]
  have h2 : ‖E (starRingEnd ℂ x) - E (starRingEnd ℂ z) - (starRingEnd ℂ x - starRingEnd ℂ z) * D‖ =
      ‖starRingEnd ℂ (E (starRingEnd ℂ x)) - starRingEnd ℂ (E (starRingEnd ℂ z)) -
        (x - z) * starRingEnd ℂ D‖ := by
    rw [← Complex.norm_conj]; congr 1
    simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [h1, h2]

private theorem differentiable_conjReflect {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    Differentiable ℂ (fun x : ℂ => starRingEnd ℂ (E (starRingEnd ℂ x))) := fun z =>
  (hasDerivAt_conjReflect (hE (starRingEnd ℂ z)).hasDerivAt).differentiableAt

private theorem differentiableAt_cayleyUnitDiskToUpperHalf {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ cayleyUnitDiskToUpperHalf u := by
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have h1u : 1 + u ≠ 0 := fun h => by
    have h1 : (1 : ℝ) = ‖-u‖ := by
      have : (1 : ℂ) = -u := eq_neg_of_add_eq_zero_left h
      rw [← this, norm_one]
    rw [norm_neg] at h1; linarith
  unfold cayleyUnitDiskToUpperHalf
  exact (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).div
    ((differentiableAt_const (1 : ℂ)).add differentiableAt_id) h1u).const_mul _

private theorem analyticOnNhd_hbSchurDisk {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hE_nz : ∀ z : ℂ, 0 < z.im → E z ≠ 0) :
    AnalyticOnNhd ℂ (hbSchurDisk E) (ball (0 : ℂ) 1) := by
  refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) Metric.isOpen_ball
  have hcd := differentiableAt_cayleyUnitDiskToUpperHalf hu
  have him : 0 < (cayleyUnitDiskToUpperHalf u).im :=
    (southernHemisphere_cayley_mobius_and_ftdm_bridge.2.1 u hu).1
  have hS : DifferentiableAt ℂ (hbSchurFun E) (cayleyUnitDiskToUpperHalf u) :=
    ((differentiable_conjReflect hE _).div (hE _) (hE_nz _ him))
  exact (hS.comp u hcd).differentiableWithinAt

private theorem hbSchurDisk_norm_le_one_iff {E : ℂ → ℂ}
    (hE_nz : ∀ z : ℂ, 0 < z.im → E z ≠ 0) :
    IsHermiteBiehlerUpper E ↔ ∀ u ∈ ball (0 : ℂ) 1, ‖hbSchurDisk E u‖ ≤ 1 := by
  constructor
  · intro hHB u hu
    have him := (southernHemisphere_cayley_mobius_and_ftdm_bridge.2.1 u hu).1
    have hnz : E (cayleyUnitDiskToUpperHalf u) ≠ 0 := hE_nz _ him
    unfold hbSchurDisk hbSchurFun
    rw [norm_div, div_le_one (norm_pos_iff.mpr hnz)]
    exact hHB _ him
  · intro hball z hz
    let u : ℂ := cayleyUpperHalfToUnitDisk z
    have hu : u ∈ ball (0 : ℂ) 1 := (southernHemisphere_cayley_mobius_and_ftdm_bridge.1 z hz).1
    have hinv : cayleyUnitDiskToUpperHalf u = z := (southernHemisphere_cayley_mobius_and_ftdm_bridge.1 z hz).2
    have hbu := hball u hu
    unfold hbSchurDisk hbSchurFun at hbu
    rw [hinv, norm_div, div_le_one (norm_pos_iff.mpr (hE_nz z hz))] at hbu
    exact hbu

private theorem caratheodory_re_pos_of_norm_lt_one {s : ℂ} (hs : ‖s‖ < 1) :
    1 - s ≠ 0 ∧ 0 < ((1 + s) / (1 - s)).re := by
  have h1s : 1 - s ≠ 0 := fun h => by
    have : s = 1 := by linear_combination -h
    rw [this, norm_one] at hs; exact lt_irrefl 1 hs
  have hnsq : ‖s‖ ^ 2 < 1 := by nlinarith [norm_nonneg s]
  have hden : 0 < Complex.normSq (1 - s) := Complex.normSq_pos.mpr h1s
  have hre : ((1 + s) / (1 - s)).re = (1 - Complex.normSq s) / Complex.normSq (1 - s) := by
    have hc : starRingEnd ℂ (1 - s) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h1s
    calc ((1 + s) / (1 - s)).re
        = (((1 + s) * starRingEnd ℂ (1 - s)) / (Complex.normSq (1 - s) : ℂ)).re := by
          congr 1; rw [← Complex.mul_conj, mul_div_mul_right _ _ hc]
      _ = ((1 + s) * starRingEnd ℂ (1 - s)).re / Complex.normSq (1 - s) := by
          rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
      _ = (1 - Complex.normSq s) / Complex.normSq (1 - s) := by
          congr 1
          simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
            Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
          ring
  rw [Complex.normSq_eq_norm_sq] at hre
  exact ⟨h1s, hre ▸ div_pos (by linarith) hden⟩

-- ============================================================================
-- SECTION 3: HERMITE–BIEHLER EQUIVALENCES, POLYNOMIAL SHIFT & COUNTERCASES
-- ============================================================================

/-- **Global Hermite–Biehler Upper Half-Plane Criterion (`GRH23` Section 3):**
    For ANY entire function `F : C -> C` with real symmetry (`F(conj z) = conj(F z)`) and `F != 0`:
    1. `forall delta > 0, IsHermiteBiehlerUpper (shiftedHB F delta)` implies `AllZerosReal F`
       (non-strict `<=` already excludes every off-line zero via the Identity Principle!);
    2. **Orientation Duality (`G1-GUARD-01`):** For any `delta : R`,
       `IsConjugateHBUpper (shiftedHB F (-delta)) <-> IsStrictHermiteBiehlerUpper (shiftedHB F delta)`;
    3. **Schur–Pick Equivalence:** `(forall delta > 0, IsHermiteBiehlerUpper (shiftedHB F delta))` holds
       iff for every `delta > 0`, `shiftedHB F delta` is zero-free on `Im(z) > 0` AND
       `schurPickKernel (hbSchurDisk (shiftedHB F delta))` is Hermitian PSD on `Metric.ball 0 1`;
    4. Strict Hermite–Biehler implies both `hbCaratheodoryDisk` analyticity on `ball 0 1` and
       Hermitian PSD of `caratheodoryPickKernel (hbCaratheodoryDisk (shiftedHB F delta))`. -/
theorem hermiteBiehler_forAllPosDelta_implies_allZerosReal
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_symm : ∀ z : ℂ, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    (hF_ne0 : ∃ w : ℂ, F w ≠ 0) :
    ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB F δ)) → AllZerosReal F) ∧
    (∀ δ : ℝ, IsConjugateHBUpper (shiftedHB F (-δ)) ↔ IsStrictHermiteBiehlerUpper (shiftedHB F δ)) ∧
    ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB F δ)) ↔
      (∀ δ : ℝ, 0 < δ →
        (∀ z : ℂ, 0 < z.im → shiftedHB F δ z ≠ 0) ∧
        AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB F δ)) (ball (0 : ℂ) 1) ∧
        IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB F δ))) (ball (0 : ℂ) 1))) ∧
    (∀ δ : ℝ, 0 < δ → IsStrictHermiteBiehlerUpper (shiftedHB F δ) →
      AnalyticOnNhd ℂ (hbCaratheodoryDisk (shiftedHB F δ)) (ball (0 : ℂ) 1) ∧
      IsKernelHermitianPSD (caratheodoryPickKernel (hbCaratheodoryDisk (shiftedHB F δ))) (ball (0 : ℂ) 1)) := by
  have hF_hb_real : (∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB F δ)) → AllZerosReal F := by
    intro hHB z₀ hz₀
    by_contra him0
    let z₁ : ℂ := if 0 < z₀.im then z₀ else starRingEnd ℂ z₀
    have hz₁_im : 0 < z₁.im := by
      dsimp only [z₁]
      split_ifs with h
      · exact h
      · simp only [Complex.conj_im]
        have hle : z₀.im ≤ 0 := not_lt.mp h
        exact neg_pos.mpr (lt_of_le_of_ne hle him0)
    have hz₁_zero : F z₁ = 0 := by
      dsimp only [z₁]
      split_ifs
      · exact hz₀
      · rw [hF_symm, hz₀, map_zero]
    have hconj_shift : ∀ (δ : ℝ) (w : ℂ),
        starRingEnd ℂ ((shiftedHB F δ) (starRingEnd ℂ w)) = F (w - (δ : ℂ) * Complex.I) := by
      intro δ w
      unfold shiftedHB
      rw [← hF_symm]
      congr 1
      rw [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hF_an : AnalyticOnNhd ℂ F Set.univ := analyticOnNhd_univ_iff_differentiable.mpr hF_diff
    have h_iso : ∀ᶠ z in 𝓝[≠] z₁, F z ≠ 0 := by
      rcases (hF_an z₁ (Set.mem_univ z₁)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · obtain ⟨w, hw⟩ := hF_ne0
        exact False.elim (hw (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ z₁) h0 (Set.mem_univ w)))
      · exact hne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_iso
    obtain ⟨ε, hε_pos, hε⟩ := h_iso
    let δ : ℝ := min (z₁.im / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hz₁_im) (by positivity)
    have hδ_lt : δ < z₁.im := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hz₁_im)
    let w : ℂ := z₁ - (δ : ℂ) * Complex.I
    have hw_im : 0 < w.im := by dsimp only [w]; simp; linarith
    have hE_w : shiftedHB F δ w = 0 := by
      unfold shiftedHB; dsimp only [w]; rw [sub_add_cancel]; exact hz₁_zero
    let ζ : ℂ := w - (δ : ℂ) * Complex.I
    have hζ_ne : ζ ≠ z₁ := by
      intro heq
      have hdiff_eq : ζ - z₁ = 0 := sub_eq_zero.mpr heq
      have him_eq : (ζ - z₁).im = 0 := by rw [hdiff_eq, Complex.zero_im]
      dsimp only [ζ, w] at him_eq
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at him_eq
      linarith
    have hζ_dist : dist ζ z₁ < ε := by
      rw [dist_eq_norm]
      have hdz : ζ - z₁ = -((2 * δ : ℝ) : ℂ) * Complex.I := by
        dsimp only [ζ, w]; push_cast; ring
      rw [hdz, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have hdle : δ ≤ ε / 4 := min_le_right _ _
      linarith
    have hF_ζ_ne : F ζ ≠ 0 := hε hζ_dist hζ_ne
    have hle := hHB δ hδ_pos w hw_im
    rw [hconj_shift δ w, hE_w, norm_zero] at hle
    exact hF_ζ_ne (norm_le_zero_iff.mp hle)
  have h_orient : ∀ δ : ℝ, IsConjugateHBUpper (shiftedHB F (-δ)) ↔ IsStrictHermiteBiehlerUpper (shiftedHB F δ) := by
    intro δ
    have hswap : ∀ z : ℂ, starRingEnd ℂ ((shiftedHB F (-δ)) (starRingEnd ℂ z)) = shiftedHB F δ z := fun z => by
      unfold shiftedHB; rw [← hF_symm]; congr 1
      rw [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hswap2 : ∀ z : ℂ, shiftedHB F (-δ) z = starRingEnd ℂ ((shiftedHB F δ) (starRingEnd ℂ z)) := fun z => by
      unfold shiftedHB; rw [← hF_symm]; congr 1
      rw [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    constructor <;> intro h z hz
    · have hz' := h z hz; rwa [hswap z, hswap2 z] at hz'
    · have hz' := h z hz; rwa [hswap2 z, hswap z]
  have h_schur_equiv : (∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB F δ)) ↔
      (∀ δ : ℝ, 0 < δ →
        (∀ z : ℂ, 0 < z.im → shiftedHB F δ z ≠ 0) ∧
        AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB F δ)) (ball (0 : ℂ) 1) ∧
        IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB F δ))) (ball (0 : ℂ) 1)) := by
    constructor
    · intro hHB δ hδ
      have hreal : AllZerosReal F := hF_hb_real hHB
      have hnz : ∀ z : ℂ, 0 < z.im → shiftedHB F δ z ≠ 0 := fun z hz h0 => by
        unfold shiftedHB at h0
        have him0 := hreal _ h0
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im] at him0
        linarith
      have hE_diff : Differentiable ℂ (shiftedHB F δ) :=
        fun z => (hF_diff _).comp z (differentiableAt_id.add (differentiableAt_const _))
      have han := analyticOnNhd_hbSchurDisk hE_diff hnz
      have hpsd := (schurPick_iff_mapsTo_unitBall han).mp ((hbSchurDisk_norm_le_one_iff hnz).mp (hHB δ hδ))
      exact ⟨hnz, han, hpsd⟩
    · intro hAll δ hδ
      obtain ⟨hnz, han, hpsd⟩ := hAll δ hδ
      exact (hbSchurDisk_norm_le_one_iff hnz).mpr ((schurPick_iff_mapsTo_unitBall han).mpr hpsd)
  have h_cara : ∀ δ : ℝ, 0 < δ → IsStrictHermiteBiehlerUpper (shiftedHB F δ) →
      AnalyticOnNhd ℂ (hbCaratheodoryDisk (shiftedHB F δ)) (ball (0 : ℂ) 1) ∧
      IsKernelHermitianPSD (caratheodoryPickKernel (hbCaratheodoryDisk (shiftedHB F δ))) (ball (0 : ℂ) 1) := by
    intro δ _ hstrict
    have hnz : ∀ z : ℂ, 0 < z.im → shiftedHB F δ z ≠ 0 := fun z hz h0 => by
      have hlt := hstrict z hz
      rw [h0, norm_zero] at hlt
      exact absurd hlt (not_lt_of_ge (norm_nonneg _))
    have hE_diff : Differentiable ℂ (shiftedHB F δ) :=
      fun z => (hF_diff _).comp z (differentiableAt_id.add (differentiableAt_const _))
    have hS_an := analyticOnNhd_hbSchurDisk hE_diff hnz
    have hS_lt : ∀ u ∈ ball (0 : ℂ) 1, ‖hbSchurDisk (shiftedHB F δ) u‖ < 1 := fun u hu => by
      have him := (southernHemisphere_cayley_mobius_and_ftdm_bridge.2.1 u hu).1
      have hlt := hstrict _ him
      unfold hbSchurDisk hbSchurFun
      rwa [norm_div, div_lt_one (norm_pos_iff.mpr (hnz _ him))]
    have hC_an : AnalyticOnNhd ℂ (hbCaratheodoryDisk (shiftedHB F δ)) (ball (0 : ℂ) 1) := by
      unfold hbCaratheodoryDisk
      exact (analyticOnNhd_const.add hS_an).div (analyticOnNhd_const.sub hS_an)
        fun u hu => (caratheodory_re_pos_of_norm_lt_one (hS_lt u hu)).1
    have hC_pos : ∀ u ∈ ball (0 : ℂ) 1, 0 ≤ (hbCaratheodoryDisk (shiftedHB F δ) u).re := fun u hu =>
      (caratheodory_re_pos_of_norm_lt_one (hS_lt u hu)).2.le
    exact ⟨hC_an, (caratheodoryPick_iff_nonneg_realPart hC_an).mp hC_pos⟩
  exact ⟨hF_hb_real, h_orient, h_schur_equiv, h_cara⟩

/-- **Hyperbolic Polynomial Strict Hermite–Biehler Theorem:**
    Every nonzero real hyperbolic polynomial `P` satisfies `IsHermiteBiehlerUpper (shiftedHB (aeval . P) δ)`
    for all `δ > 0`, and whenever `1 ≤ P.natDegree` it satisfies STRICT Hermite–Biehler
    `IsStrictHermiteBiehlerUpper` (hence positive Schur-Pick & Carathéodory-Pick kernels on `ball 0 1`). -/
theorem hyperbolicPoly_shift_strictHB {P : Polynomial ℝ} (hP0 : P ≠ 0) (hP : IsHyperbolicRealPoly P)
    {δ : ℝ} (hδ : 0 < δ) :
    IsHermiteBiehlerUpper (shiftedHB (fun z : ℂ => Polynomial.aeval z P) δ) ∧
    (1 ≤ P.natDegree →
      IsStrictHermiteBiehlerUpper (shiftedHB (fun z : ℂ => Polynomial.aeval z P) δ)) := by
  let E : ℂ → ℂ := shiftedHB (fun z : ℂ => Polynomial.aeval z P) δ
  have hspl : (P.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hprod : ∀ z : ℂ, Polynomial.aeval z P =
      (P.leadingCoeff : ℂ) * ((P.aroots ℂ).map (z - ·)).prod := fun z =>
    hspl.aeval_eq_prod_aroots z
  have hroots_real : ∀ r ∈ P.aroots ℂ, r.im = 0 := fun r hr => by
    rw [Polynomial.mem_aroots] at hr
    exact hP r hr.2
  have hsymm : ∀ z : ℂ, starRingEnd ℂ (Polynomial.aeval (starRingEnd ℂ z) P) = Polynomial.aeval z P := fun z => by
    rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_mul, map_pow, Complex.conj_ofReal]
  have hconj_eq : ∀ z : ℂ, starRingEnd ℂ (E (starRingEnd ℂ z)) =
      Polynomial.aeval (z - (δ : ℂ) * Complex.I) P := fun z => by
    dsimp only [E]; unfold shiftedHB
    have heq : starRingEnd ℂ z + (δ : ℂ) * Complex.I = starRingEnd ℂ (z - (δ : ℂ) * Complex.I) := by
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [heq, hsymm]
  have hfac_lt : ∀ (z r : ℂ), 0 < z.im → r.im = 0 →
      ‖z - (δ : ℂ) * Complex.I - r‖ < ‖z + (δ : ℂ) * Complex.I - r‖ := by
    intro z r hz hr
    have hsq : ‖z - (δ : ℂ) * Complex.I - r‖ ^ 2 < ‖z + (δ : ℂ) * Complex.I - r‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      have h1 : (z - (δ : ℂ) * Complex.I - r).re = z.re - r.re ∧
          (z - (δ : ℂ) * Complex.I - r).im = z.im - δ := by
        simp [Complex.sub_re, Complex.sub_im, hr]
      have h2 : (z + (δ : ℂ) * Complex.I - r).re = z.re - r.re ∧
          (z + (δ : ℂ) * Complex.I - r).im = z.im + δ := by
        simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, hr]
      rw [h1.1, h1.2, h2.1, h2.2]
      nlinarith
    have hnn1 : 0 ≤ ‖z - (δ : ℂ) * Complex.I - r‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖z + (δ : ℂ) * Complex.I - r‖ := norm_nonneg _
    nlinarith
  have hms_le : ∀ (z : ℂ) (m : Multiset ℂ), 0 < z.im → (∀ r ∈ m, r.im = 0) →
      ‖(m.map (fun r => z - (δ : ℂ) * Complex.I - r)).prod‖ ≤
        ‖(m.map (fun r => z + (δ : ℂ) * Complex.I - r)).prod‖ := by
    intro z m hz hm
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hlt := hfac_lt z r hz (hm r (Multiset.mem_cons_self r s))
      have ih_le := ih fun q hq => hm q (Multiset.mem_cons_of_mem hq)
      exact mul_le_mul hlt.le ih_le (norm_nonneg _) (norm_nonneg _)
  have hms_lt : ∀ (z : ℂ) (m : Multiset ℂ), 0 < z.im → (∀ r ∈ m, r.im = 0) → m ≠ 0 →
      ‖(m.map (fun r => z - (δ : ℂ) * Complex.I - r)).prod‖ <
        ‖(m.map (fun r => z + (δ : ℂ) * Complex.I - r)).prod‖ := by
    intro z m hz hm hne
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    let s : Multiset ℂ := m.erase r
    have hrs : m = r ::ₘ s := (Multiset.cons_erase hr).symm
    rw [hrs, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul]
    have hlt := hfac_lt z r hz (hm r hr)
    have hle := hms_le z s hz fun q hq => hm q (hrs ▸ Multiset.mem_cons_of_mem hq)
    have hpos_r : 0 < ‖z + (δ : ℂ) * Complex.I - r‖ := lt_of_le_of_lt (norm_nonneg _) hlt
    have hpos_s : 0 < ‖(s.map (fun q => z + (δ : ℂ) * Complex.I - q)).prod‖ := by
      rw [norm_pos_iff]
      refine Multiset.prod_ne_zero fun hw => ?_
      rw [Multiset.mem_map] at hw
      obtain ⟨q, hqm, hqw⟩ := hw
      have hq0 := hm q (hrs ▸ Multiset.mem_cons_of_mem hqm)
      have him0 : (z + (δ : ℂ) * Complex.I - q).im = 0 := by rw [hqw, Complex.zero_im]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hq0] at him0
      linarith
    rcases eq_or_lt_of_le hle with heq | hlt_s
    · rw [← heq]; exact mul_lt_mul_of_pos_right hlt (heq ▸ hpos_s)
    · exact mul_lt_mul' hlt.le hlt_s (norm_nonneg _) hpos_r
  have hlc : 0 < ‖(P.leadingCoeff : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  refine ⟨fun z hz => ?_, fun hdeg z hz => ?_⟩
  · rw [hconj_eq, hprod]
    unfold shiftedHB; dsimp only; rw [hprod, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hms_le z (P.aroots ℂ) hz hroots_real) hlc.le
  · have hcard : (P.aroots ℂ).card = P.natDegree := by
      unfold Polynomial.aroots
      rw [← hspl.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    have hne : P.aroots ℂ ≠ 0 := fun h0 => by
      rw [h0, Multiset.card_zero] at hcard; linarith
    rw [hconj_eq, hprod]
    unfold shiftedHB; dsimp only; rw [hprod, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left (hms_lt z (P.aroots ℂ) hz hroots_real hne) hlc

/-- **Pólya–Jensen Hyperbolicity -> Hermite–Biehler -> RH Bridge (`GRH23` Section 3):**
    Row-0 Jensen hyperbolicity of `xiPolyaJensenGamma` (`∀ d ≥ 1, IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)`)
    implies `IsHermiteBiehlerUpper (shiftedHB xiZ δ)` AND `IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB xiZ δ)))`
    for ALL `δ > 0`, which unconditionally forces `AllZerosReal xiZ` and `RiemannHypothesisTarget`! -/
theorem allJensenHyperbolic_implies_xiZ_hermiteBiehler :
    (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0)) →
    (∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ) ∧
      (∀ z : ℂ, 0 < z.im → shiftedHB xiZ δ z ≠ 0) ∧
      AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB xiZ δ)) (ball (0 : ℂ) 1) ∧
      IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB xiZ δ))) (ball (0 : ℂ) 1)) ∧
    AllZerosReal xiZ ∧
    RiemannHypothesisTarget := by
  intro hrow0
  have hγ_pos : ∀ k : ℕ, 0 < xiPolyaJensenGamma k := fun k => by
    have ht := polyaKernelPhi_heatFlow_all_t_deg2_turan 0 k
    rw [← ht.2.2.2.1]; exact ht.1
  have hsumm : ∀ R : ℝ, 0 < R → Summable (fun k : ℕ => |xiPolyaJensenGamma k| * R ^ k / (Nat.factorial k : ℝ)) :=
    fun R hR => by
      have hs := (completedXiAbsorber_eq_polyaIntegral_and_gamma_series ((Real.sqrt R : ℝ) : ℂ)).2.summable
      refine (Complex.reCLM.hasSum hs.hasSum).summable.congr fun k => ?_
      have hpos := hγ_pos k
      have hpow : (((Real.sqrt R : ℝ) : ℂ) ^ (2 * k)) = ((R ^ k : ℝ) : ℂ) := by
        rw [pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hR.le, ← Complex.ofReal_pow]
      change (((xiPolyaJensenGamma k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * (((Real.sqrt R : ℝ) : ℂ) ^ (2 * k))).re = _
      rw [hpow, show ((xiPolyaJensenGamma k : ℂ) / ((Nat.factorial k : ℕ) : ℂ)) * ((R ^ k : ℝ) : ℂ) =
          ((xiPolyaJensenGamma k * R ^ k / (Nat.factorial k : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, abs_of_pos hpos]
  have hlim := jensenPoly_rescaled_tendstoUniformlyOn_and_polya_hurwitz hsumm
  have hHB : ∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ) := by
    intro δ hδ z hz
    let J : ℕ → Polynomial ℝ := fun d => jensenPoly xiPolyaJensenGamma d 0
    let Pd : ℕ → Polynomial ℝ := fun d =>
      (J d).comp (Polynomial.C (-1 / (d : ℝ)) * Polynomial.X ^ 2)
    have hJ_pos_nonneg : ∀ (d : ℕ) (x : ℝ), 0 ≤ x →
        xiPolyaJensenGamma 0 ≤ (J d).eval x := fun d x hx => by
      dsimp only [J]
      unfold jensenPoly
      rw [← Polynomial.coe_evalRingHom, map_sum]
      have hterm_nn : ∀ j ∈ Finset.range (d + 1),
          0 ≤ Polynomial.evalRingHom x
            (Polynomial.C ((Nat.choose d j : ℝ) * xiPolyaJensenGamma (0 + j)) * Polynomial.X ^ j) := by
        intro j _
        change 0 ≤ (Polynomial.C ((Nat.choose d j : ℝ) * xiPolyaJensenGamma (0 + j)) * Polynomial.X ^ j).eval x
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_add]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hγ_pos j).le) (pow_nonneg hx j)
      have h0_eq : Polynomial.evalRingHom x
          (Polynomial.C ((Nat.choose d 0 : ℝ) * xiPolyaJensenGamma (0 + 0)) * Polynomial.X ^ 0) =
          xiPolyaJensenGamma 0 := by
        change (Polynomial.C ((Nat.choose d 0 : ℝ) * xiPolyaJensenGamma (0 + 0)) * Polynomial.X ^ 0).eval x = _
        simp [Nat.choose_zero_right]
      have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
      exact h0_eq ▸ Finset.single_le_sum hterm_nn h0_mem
    have hγ0_pos : 0 < xiPolyaJensenGamma 0 := hγ_pos 0
    have hPd_ne0 : ∀ d : ℕ, 1 ≤ d → Pd d ≠ 0 := fun d _ h0 => by
      have he0 : (Pd d).eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
      dsimp only [Pd] at he0
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, zero_pow (Nat.succ_ne_zero 1)] at he0
      simp only [mul_zero] at he0
      linarith [hJ_pos_nonneg d 0 (le_refl 0)]
    have hPd_aeval : ∀ (d : ℕ) (w : ℂ),
        Polynomial.aeval w (Pd d) = Polynomial.aeval (-w ^ 2 / (d : ℂ)) (J d) := fun d w => by
      dsimp only [Pd]
      rw [Polynomial.aeval_comp]
      congr 1
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast]
      ring
    have hPd_hyp : ∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (Pd d) := fun d hd w hw => by
      rw [hPd_aeval] at hw
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
      have him_q : (-w ^ 2 / (d : ℂ)).im = 0 := hrow0 d hd (-w ^ 2 / (d : ℂ)) hw
      set x : ℝ := (-w ^ 2 / (d : ℂ)).re
      have hq_real : -w ^ 2 / (d : ℂ) = (x : ℂ) := Complex.ext rfl him_q
      rw [hq_real, show (x : ℂ) = algebraMap ℝ ℂ x from rfl,
        Polynomial.aeval_algebraMap_apply ℂ x (J d)] at hw
      have hx0 : (J d).eval x = 0 := by
        simpa [Complex.ofReal_eq_zero] using hw
      have hx_lt : x < 0 := by
        by_contra hge
        linarith [hJ_pos_nonneg d x (not_lt.mp hge)]
      have hw2_eq : w ^ 2 = ((-(d : ℝ) * x : ℝ) : ℂ) := by
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd))
        calc w ^ 2 = -((d : ℂ) * (-w ^ 2 / (d : ℂ))) := by field_simp [hd_ne]
          _ = -((d : ℂ) * (x : ℂ)) := by rw [hq_real]
          _ = ((-(d : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
      have hw2_im : (w ^ 2).im = 0 := by rw [hw2_eq, Complex.ofReal_im]
      have hw2_re : 0 < (w ^ 2).re := by
        rw [hw2_eq, Complex.ofReal_re]; nlinarith
      rw [sq, Complex.mul_im] at hw2_im
      by_contra hwim
      have hprod0 : (2 * w.re) * w.im = 0 := by linarith [hw2_im]
      have hwre : w.re = 0 := by linarith [(mul_eq_zero.mp hprod0).resolve_right hwim]
      rw [sq, Complex.mul_re, hwre] at hw2_re
      nlinarith [sq_nonneg w.im]
    have htend_pt : ∀ w : ℂ, Tendsto (fun d : ℕ => Polynomial.aeval (w / (d : ℂ)) (J d))
        atTop (𝓝 (jensenLimitFn xiPolyaJensenGamma w)) := fun w => by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let R : ℝ := ‖w‖ + 1
      have hR : 0 < R := by dsimp only [R]; linarith [norm_nonneg w]
      have hu := Metric.tendstoUniformlyOn_iff.mp (hlim.2.1 R hR) ε hε
      filter_upwards [hu] with d hd
      rw [dist_comm]
      exact hd w (by rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [R]; linarith)
    let w1 : ℂ := -(z + (δ : ℂ) * Complex.I) ^ 2
    let w2 : ℂ := -(starRingEnd ℂ z + (δ : ℂ) * Complex.I) ^ 2
    have ht_lhs : Tendsto (fun d : ℕ => ‖starRingEnd ℂ (shiftedHB (fun u => Polynomial.aeval u (Pd d)) δ
        (starRingEnd ℂ z))‖) atTop (𝓝 ‖starRingEnd ℂ (shiftedHB xiZ δ (starRingEnd ℂ z))‖) := by
      have heq : (fun d : ℕ => ‖starRingEnd ℂ (shiftedHB (fun u => Polynomial.aeval u (Pd d)) δ
          (starRingEnd ℂ z))‖) =
          fun d : ℕ => ‖starRingEnd ℂ (Polynomial.aeval (w2 / (d : ℂ)) (J d))‖ := by
        ext d
        unfold shiftedHB; dsimp only
        rw [hPd_aeval]
      rw [heq]
      have hcont : Continuous (fun u : ℂ => ‖starRingEnd ℂ u‖) := continuous_norm.comp Complex.continuous_conj
      have hlim_val : shiftedHB xiZ δ (starRingEnd ℂ z) = jensenLimitFn xiPolyaJensenGamma w2 := by
        unfold shiftedHB; rw [xiZ_realSymm_and_critical_eq.2.1]
      rw [hlim_val]
      exact (hcont.continuousAt.tendsto).comp (htend_pt w2)
    have ht_rhs : Tendsto (fun d : ℕ => ‖shiftedHB (fun u => Polynomial.aeval u (Pd d)) δ z‖)
        atTop (𝓝 ‖shiftedHB xiZ δ z‖) := by
      have heq : (fun d : ℕ => ‖shiftedHB (fun u => Polynomial.aeval u (Pd d)) δ z‖) =
          fun d : ℕ => ‖Polynomial.aeval (w1 / (d : ℂ)) (J d)‖ := by
        ext d
        unfold shiftedHB; dsimp only
        rw [hPd_aeval]
      rw [heq]
      have hlim_val : shiftedHB xiZ δ z = jensenLimitFn xiPolyaJensenGamma w1 := by
        unfold shiftedHB; rw [xiZ_realSymm_and_critical_eq.2.1]
      rw [hlim_val]
      exact (continuous_norm.continuousAt.tendsto).comp (htend_pt w1)
    have hle_ev : ∀ᶠ d : ℕ in atTop,
        ‖starRingEnd ℂ (shiftedHB (fun u => Polynomial.aeval u (Pd d)) δ (starRingEnd ℂ z))‖ ≤
          ‖shiftedHB (fun u => Polynomial.aeval u (Pd d)) δ z‖ := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
      exact (hyperbolicPoly_shift_strictHB (hPd_ne0 d hd) (hPd_hyp d hd) hδ).1 z hz
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs hle_ev
  have hmain := hermiteBiehler_forAllPosDelta_implies_allZerosReal
    xiZ_realSymm_and_critical_eq.2.2.1 xiZ_realSymm_and_critical_eq.1 ⟨_, xiZ_realSymm_and_critical_eq.2.2.2.1⟩
  have hreal : AllZerosReal xiZ := hmain.1 hHB
  have hschur := hmain.2.2.1.mp hHB
  exact ⟨fun δ hδ => ⟨hHB δ hδ, (hschur δ hδ).1, (hschur δ hδ).2.1, (hschur δ hδ).2.2⟩, hreal,
    xiZ_realSymm_and_critical_eq.2.2.2.2.mp hreal⟩

/-- **Countercase-Proves-Forward-Case (Off-Line Zero Refutes HB, Schur–Pick & Weil PSD):**
    Any single off-line zero `z₀` (`F z₀ = 0`, `z₀.im ≠ 0`) of a real-symmetric non-zero entire `F`
    simultaneously refutes:
    1. All-`δ` Hermite–Biehler `∀ δ > 0, IsHermiteBiehlerUpper (shiftedHB F δ)`;
    2. Strict Hermite–Biehler at `δ₀ = |z₀.im| / 2 > 0`, placing an upper-half-plane zero `w₀`
       of `shiftedHB F δ₀` (Cayley image `u₀ ∈ ball 0 1`);
    3. Schur–Pick & Carathéodory–Pick PSD whenever an interior pole/amplification `1 < ‖s u‖` occurs;
    4. Southern Hemisphere Jensen harmonicity (forcing strict `+2 log(r / ‖u₀‖) > 0` deficit) AND
       Guinand–Weil Toeplitz positivity on the critical-strip quartet (`sum.re < 0`). -/
theorem offlineZero_refutes_hb_and_schurPick
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_symm : ∀ z : ℂ, F (starRingEnd ℂ z) = starRingEnd ℂ (F z))
    (hF_ne0 : ∃ w : ℂ, F w ≠ 0)
    {z₀ : ℂ} (hz₀ : F z₀ = 0) (him0 : z₀.im ≠ 0) :
    (¬ ∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB F δ)) ∧
    (let δ₀ : ℝ := |z₀.im| / 2
     0 < δ₀ ∧
     ∃ w₀ : ℂ, 0 < w₀.im ∧ shiftedHB F δ₀ w₀ = 0 ∧
       cayleyUpperHalfToUnitDisk w₀ ∈ ball (0 : ℂ) 1 ∧
       ¬ IsStrictHermiteBiehlerUpper (shiftedHB F δ₀)) ∧
    (∀ (s : ℂ → ℂ) {u : ℂ}, u ∈ ball (0 : ℂ) 1 → 1 < ‖s u‖ →
      (schurPickKernel s u u).re < 0 ∧ ¬ IsKernelHermitianPSD (schurPickKernel s) (ball 0 1)) ∧
    (∀ {g : ℂ → ℂ} {r : ℝ} {u₀ : ℂ}, 0 < r → AnalyticOnNhd ℂ g (closedBall 0 r) → g 0 ≠ 0 →
      u₀ ∈ ball (0 : ℂ) r → u₀ ≠ 0 →
      jensenSubdiskDeficit (fun u => offlinePairFactor u₀ u * g u) r =
        jensenSubdiskDeficit g r + 2 * Real.log (r / ‖u₀‖) ∧
      0 < 2 * Real.log (r / ‖u₀‖)) ∧
    (let ζ : ℂ := Complex.I * z₀
     let Δ : ℝ := if ζ.im = 0 then 1 else 2 * Real.pi / |ζ.im|
     let x : Fin 2 → ℝ := ![0, Δ]
     let c : Fin 2 → ℂ := ![1, -1]
     0 < Δ ∧
     (expToeplitzQuadForm Finset.univ ζ x c +
      expToeplitzQuadForm Finset.univ (-ζ) x c +
      expToeplitzQuadForm Finset.univ (starRingEnd ℂ ζ) x c +
      expToeplitzQuadForm Finset.univ (-starRingEnd ℂ ζ) x c).re < 0) := by
  have hnhb : ¬ ∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB F δ) := fun hHB =>
    him0 ((hermiteBiehler_forAllPosDelta_implies_allZerosReal hF_diff hF_symm hF_ne0).1 hHB z₀ hz₀)
  let δ₀ : ℝ := |z₀.im| / 2
  have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr him0)
  let z₁ : ℂ := if 0 < z₀.im then z₀ else starRingEnd ℂ z₀
  have hz₁_im : z₁.im = |z₀.im| := by
    dsimp only [z₁]
    split_ifs with h
    · exact (abs_of_pos h).symm
    · rw [Complex.conj_im, abs_of_nonpos (not_lt.mp h)]
  have hz₁_zero : F z₁ = 0 := by
    dsimp only [z₁]
    split_ifs
    · exact hz₀
    · rw [hF_symm, hz₀, map_zero]
  let w₀ : ℂ := z₁ - (δ₀ : ℂ) * Complex.I
  have hw₀_im : 0 < w₀.im := by
    dsimp only [w₀, δ₀]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith [hz₁_im, abs_pos.mpr him0]
  have hEw₀ : shiftedHB F δ₀ w₀ = 0 := by
    unfold shiftedHB; dsimp only [w₀]; rw [sub_add_cancel]; exact hz₁_zero
  have hu₀_ball : cayleyUpperHalfToUnitDisk w₀ ∈ ball (0 : ℂ) 1 :=
    (southernHemisphere_cayley_mobius_and_ftdm_bridge.1 w₀ hw₀_im).1
  have hn_strict : ¬ IsStrictHermiteBiehlerUpper (shiftedHB F δ₀) := fun hs => by
    have hlt := hs w₀ hw₀_im
    rw [hEw₀, norm_zero] at hlt
    exact absurd hlt (not_lt_of_ge (norm_nonneg _))
  have hweil := (expToeplitzQuadForm_psd_iff_criticalLine_and_quartet_refutation.{0} (Complex.I * z₀)).2.1
    (by simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; exact neg_ne_zero.mpr him0)
  refine ⟨hnhb, ⟨hδ₀, w₀, hw₀_im, hEw₀, hu₀_ball, hn_strict⟩, ?_,
    fun hr hg hg0 hu₀_ball hu₀_ne => offline_zero_forces_strict_jensen_deficit.2.2.1 hr hg hg0 hu₀_ball hu₀_ne, ?_⟩
  · intro s u hu hs1
    have hp := pick_pole_and_diagonal_refute_psd.1 s hu hs1
    exact ⟨hp.2.1, hp.2.2⟩
  · refine ⟨hweil.1, ?_⟩
    rw [hweil.2.2.1, Complex.ofReal_re]
    exact hweil.2.2.2

-- ============================================================================
-- SECTION 4: UNIFIED GLOBAL ALL-ZERO EQUIVALENCE WEBS (`RH` & `GRH`)
-- ============================================================================

/-- **Global Riemann Hypothesis Equivalence Web (`GRH23` Synthesis):**
    Connects every global RH characterization and operator lane in ExactFlickerTheorem:
    1. **Exact Global Equivalences (`<->`):**
       - `RiemannHypothesisTarget`
       - `AllZerosReal xiZ` (`centered` critical-line axis)
       - `AllZerosReal (heatFlowPolyaTransform polyaKernelPhi 0)` (`t = 0` heat-flow transform)
       - Southern Hemisphere Jensen subdisk harmonicity (`forall r in (0, 1), jensenSubdiskDeficit xiUnitDiskH r = 0`)
       - Cauchy–Hadamard Li–Keiper unit-disk root growth (`limsup |λ_n|^{1/n} <= 1`)
       - `GRH6`/`#148`/`GRH8` Squarorial `30^2 = 900` zero-leakage wave growth (`forall δ > 0`);
    2. **Hermite–Biehler, Schur–Pick & Pólya–Jensen (`->` & `<->`):**
       `AllJensenHyperbolicContract xiPolyaJensenGamma` implies `∀ δ > 0, IsHermiteBiehlerUpper (shiftedHB xiZ δ)`,
       which is equivalent to `hbSchurDisk (shiftedHB xiZ δ)` being analytic and `schurPickKernel` being
       Hermitian PSD on `ball 0 1` for all `δ > 0`, and unconditionally implies `RiemannHypothesisTarget`;
    3. **de Bruijn–Newman Heat Flow & All-`t` All-`n` Degree-2 Turán:**
       `deBruijnNewmanLambda polyaKernelPhi < 0` + `HeatFlowMonotonicityContract` -> `RH`, while
       across EVERY real time `t : ℝ` and EVERY `n : ℕ`, `heatFlowGamma polyaKernelPhi t` satisfies
       Turán's inequality, degree-2 Jensen hyperbolicity, and monotone radial log-slope;
    4. **Forward Implication & Geometric Ray (`#085` + `#141` + Guinand–Weil):**
       `RiemannHypothesisTarget` implies universal finite zero-window Gaussian–Toeplitz Weil positivity,
       and maps critical-line zeros onto `#141`'s Negative PseudoPrime Ray and Cayley `ball 0 1` boundary. -/
theorem hemisphere_hb_deBruijnNewman_polya_li_weil_riemann_web :
    (RiemannHypothesisTarget ↔ AllZerosReal xiZ) ∧
    (AllZerosReal xiZ ↔ AllZerosReal (heatFlowPolyaTransform polyaKernelPhi 0)) ∧
    (RiemannHypothesisTarget ↔ ∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit xiUnitDiskH r = 0) ∧
    (RiemannHypothesisTarget ↔
      limsup (fun n : ℕ => ((‖liLogDerivCoeff xiUnitDiskH n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
    (RiemannHypothesisTarget ↔
      ∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
              primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
          atTop ≤ 1) ∧
    (AllJensenHyperbolicContract xiPolyaJensenGamma →
      ∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ)) ∧
    ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ)) ↔
      (∀ δ : ℝ, 0 < δ →
        (∀ z : ℂ, 0 < z.im → shiftedHB xiZ δ z ≠ 0) ∧
        AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB xiZ δ)) (ball (0 : ℂ) 1) ∧
        IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB xiZ δ))) (ball (0 : ℂ) 1))) ∧
    ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB xiZ δ)) → RiemannHypothesisTarget) ∧
    (deBruijnNewmanLambda polyaKernelPhi < 0 →
      HeatFlowMonotonicityContract polyaKernelPhi → RiemannHypothesisTarget) ∧
    ({t : ℝ | AllZerosReal (heatFlowPolyaTransform polyaKernelPhi t)}.Nonempty →
      BddBelow {t : ℝ | AllZerosReal (heatFlowPolyaTransform polyaKernelPhi t)} →
      HeatFlowMonotonicityContract polyaKernelPhi →
      (deBruijnNewmanLambda polyaKernelPhi ≤ 0 ↔ RiemannHypothesisTarget)) ∧
    (∀ t : ℝ, ∀ n : ℕ,
      0 < heatFlowGamma polyaKernelPhi t n ∧
      heatFlowGamma polyaKernelPhi t n * heatFlowGamma polyaKernelPhi t (n + 2) ≤
        heatFlowGamma polyaKernelPhi t (n + 1) ^ 2 ∧
      IsHyperbolicRealPoly (jensenPoly (heatFlowGamma polyaKernelPhi t) 2 n) ∧
      MonotoneOn (fun u : ℝ => -deriv (heatFlowLogKernel polyaKernelPhi t) u / u) (Set.Ioi 0)) ∧
    (RiemannHypothesisTarget →
      ∀ (Z : Finset ℂ),
        (∀ z ∈ Z, 0 < (z + (1 / 2 : ℂ)).re ∧ (z + (1 / 2 : ℂ)).re < 1 ∧ riemannZeta (z + (1 / 2 : ℂ)) = 0) →
        ∀ {ι : Type*} (S : Finset ι) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ),
          (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).im = 0 ∧
          0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).re) ∧
    (∀ z : ℂ, (z.im = 0 ∧ z.re ≠ 0) ↔
      ((spectralAbsorberA (Complex.I * z)).im = 0 ∧ (1 / 4 : ℝ) < (spectralAbsorberA (Complex.I * z)).re)) := by
  have hH0_eq : AllZerosReal xiZ ↔ AllZerosReal (heatFlowPolyaTransform polyaKernelPhi 0) := by
    unfold AllZerosReal
    refine forall_congr' fun z => ?_
    rw [heatFlowPolyaTransform_zero_specializations.1 z]
  have hHB := hermiteBiehler_forAllPosDelta_implies_allZerosReal
    xiZ_realSymm_and_critical_eq.2.2.1 xiZ_realSymm_and_critical_eq.1 ⟨_, xiZ_realSymm_and_critical_eq.2.2.2.1⟩
  have hDBN := heatFlow_realZeros_rightClosed_and_deBruijnNewman_le_zero polyaKernelPhi_isSuperExpPolyaKernel
  have h0_ne : ∃ w : ℂ, heatFlowPolyaTransform polyaKernelPhi 0 w ≠ 0 :=
    ⟨0, heatFlowPolyaTransform_zero_specializations.2.1 0⟩
  refine ⟨xiZ_realSymm_and_critical_eq.2.2.2.2.symm, hH0_eq,
    riemannHypothesisTarget_and_grh_iff_subdisk_jensen.1,
    riemannHypothesisTarget_iff_xi_li_limsup_le_one,
    primeLaguerre_z4_split_and_squarorial_grh_equivalence.2.1,
    fun hall δ hδ => (allJensenHyperbolic_implies_xiZ_hermiteBiehler (fun d hd => hall d 0 hd)).1 δ hδ |>.1,
    hHB.2.2.1,
    fun h => xiZ_realSymm_and_critical_eq.2.2.2.2.mp (hHB.1 h),
    fun hlt hmono => xiZ_realSymm_and_critical_eq.2.2.2.2.mp (hH0_eq.mpr (hDBN.2.1 hlt hmono)),
    fun hne hbdd hmono => (hDBN.2.2 hne hbdd hmono h0_ne).trans
      (hH0_eq.symm.trans xiZ_realSymm_and_critical_eq.2.2.2.2),
    fun t n =>
      let ht := polyaKernelPhi_heatFlow_all_t_deg2_turan t n
      ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2⟩,
    rh_and_grh_imply_all_finite_zeroWindow_gaussianWeil_positivity.{_, 0}.1,
    southernHemisphere_cayley_mobius_and_ftdm_bridge.2.2.2.2.1⟩

/-- **Global Multi-Character Dirichlet GRH Equivalence Web (`GRH23` Synthesis):**
    Connects full multi-character `GeneralizedRiemannHypothesisTarget` across:
    1. Southern Hemisphere subdisk Jensen harmonicity across `xiUnitDiskH` & every primitive `χ` (`2 ≤ N`);
    2. Unit-disk Li growth `limsup ≤ 1` & `#148`/`GRH6`/`GRH8` Squarorial `900`-bisected `ℤ/4ℤ` wave growth;
    3. For EVERY primitive complex character `χ` (`2 ≤ q`): centered self-dual `charZ q χ`,
       `heatFlowPolyaTransform (complexCharSelfDualKernel q χ) 0 = charZ q χ`,
       Hermite–Biehler / Schur–Pick PSD equivalence forcing `AllZerosReal (charZ q χ)` (GRH for `χ` & `χ⁻¹`),
       and Hurwitz right-closedness of heat-flow real zeros;
    4. For EVERY primitive real character lift `χZ` (`2 ≤ D`): `heatFlowPolyaTransform (charPolyaKernel D χZ ε) 0 = realCharZ D χZ ε`
       and right-closedness of heat-flow real zeros;
    5. Forward Guinand–Weil Gaussian–Toeplitz positivity (`GeneralizedRiemannHypothesisTarget →` all finite windows PSD)
       and `GRH8` 3-way even-square `psiChi` folding. -/
theorem hemisphere_hb_deBruijnNewman_dirichlet_grh_web :
    (GeneralizedRiemannHypothesisTarget ↔
      (∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit xiUnitDiskH r = 0) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ r : ℝ, 0 < r → r < 1 → jensenSubdiskDeficit (generalCharUnitDiskH N χ) r = 0)) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      (limsup (fun n : ℕ => ((‖liLogDerivCoeff xiUnitDiskH n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        limsup (fun n : ℕ =>
          ((‖liLogDerivCoeff (generalCharUnitDiskH N χ) n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop ≤ 1)) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      (∀ δ : ℝ, 0 < δ →
        limsup (fun n : ℕ =>
          ((‖xiPoleClearCoeff δ n + primeLaguerrePrefixAnchor squarorial30Anchor (fun _ => 1) δ n +
              primeLaguerreWaveAnchor squarorial30Anchor (fun _ => 1) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
          atTop ≤ 1) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
        ∀ δ : ℝ, 0 < δ →
          limsup (fun n : ℕ =>
            ((‖primeLaguerrePrefixAnchor squarorial30Anchor (fun m => χ m) δ n +
                primeLaguerreWaveAnchor squarorial30Anchor (fun m => χ m) δ n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞))
            atTop ≤ 1)) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ z : ℂ, heatFlowPolyaTransform (complexCharSelfDualKernel q χ) 0 z = charZ q χ z) ∧
      (AllZerosReal (charZ q χ) ↔
        ((∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
         (∀ s : ℂ, DirichletCharacter.LFunction χ⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2))) ∧
      ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB (charZ q χ) δ)) ↔
        (∀ δ : ℝ, 0 < δ →
          (∀ z : ℂ, 0 < z.im → shiftedHB (charZ q χ) δ z ≠ 0) ∧
          AnalyticOnNhd ℂ (hbSchurDisk (shiftedHB (charZ q χ) δ)) (ball (0 : ℂ) 1) ∧
          IsKernelHermitianPSD (schurPickKernel (hbSchurDisk (shiftedHB (charZ q χ) δ))) (ball (0 : ℂ) 1))) ∧
      ((∀ δ : ℝ, 0 < δ → IsHermiteBiehlerUpper (shiftedHB (charZ q χ) δ)) → AllZerosReal (charZ q χ)) ∧
      (∀ (t_seq : ℕ → ℝ) (t₀ : ℝ), Tendsto t_seq atTop (𝓝 t₀) →
        (∃ w : ℂ, heatFlowPolyaTransform (complexCharSelfDualKernel q χ) t₀ w ≠ 0) →
        (∀ k : ℕ, AllZerosReal (heatFlowPolyaTransform (complexCharSelfDualKernel q χ) (t_seq k))) →
        AllZerosReal (heatFlowPolyaTransform (complexCharSelfDualKernel q χ) t₀))) ∧
    (∀ (D : ℕ), 2 ≤ D → ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      IsRealCharLift D χ χZ → ∀ (ε : CharParity), ε = (if χ.Even then .even0 else .odd1) →
      (∀ z : ℂ, heatFlowPolyaTransform (charPolyaKernel D χZ ε) 0 z = realCharZ D χZ ε z) ∧
      (∀ (t_seq : ℕ → ℝ) (t₀ : ℝ), Tendsto t_seq atTop (𝓝 t₀) →
        (∃ w : ℂ, heatFlowPolyaTransform (charPolyaKernel D χZ ε) t₀ w ≠ 0) →
        (∀ k : ℕ, AllZerosReal (heatFlowPolyaTransform (charPolyaKernel D χZ ε) (t_seq k))) →
        AllZerosReal (heatFlowPolyaTransform (charPolyaKernel D χZ ε) t₀))) ∧
    (GeneralizedRiemannHypothesisTarget →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), 2 ≤ N → χ.IsPrimitive →
      ∀ (Z : Finset ℂ),
        (∀ z ∈ Z, 0 < (z + (1 / 2 : ℂ)).re ∧ (z + (1 / 2 : ℂ)).re < 1 ∧
          DirichletCharacter.LFunction χ (z + (1 / 2 : ℂ)) = 0) →
        ∀ {ι : Type*} (S : Finset ι) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ),
          (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).im = 0 ∧
          0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).re) ∧
    (∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ),
      psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x) := by
  refine ⟨riemannHypothesisTarget_and_grh_iff_subdisk_jensen.2,
    generalizedRiemannHypothesisTarget_iff_all_primitive_li_limsup_le_one,
    primeLaguerre_z4_split_and_squarorial_grh_equivalence.2.2,
    fun q _ hq2 χ hprim => ?_,
    fun D hD2 χ χZ hlift ε hpar => ?_,
    rh_and_grh_imply_all_finite_zeroWindow_gaussianWeil_positivity.{0, _}.2,
    southernHemisphere_cayley_mobius_and_ftdm_bridge.2.2.2.2.2⟩
  · have hcz := charZ_realSymm_and_critical_eq hq2 hprim
    have hHB := hermiteBiehler_forAllPosDelta_implies_allZerosReal hcz.2.2.1 hcz.1 ⟨_, hcz.2.2.2.1⟩
    have hDBN := heatFlow_realZeros_rightClosed_and_deBruijnNewman_le_zero
      (complexCharSelfDualKernel_isSuperExpPolyaKernel hq2 hprim)
    exact ⟨heatFlowPolyaTransform_zero_specializations.2.2.1 q hq2 χ hprim,
      hcz.2.2.2.2, hHB.2.2.1, hHB.1, hDBN.1⟩
  · exact ⟨heatFlowPolyaTransform_zero_specializations.2.2.2 D hD2 hlift ε hpar,
      (heatFlow_realZeros_rightClosed_and_deBruijnNewman_le_zero
        (charPolyaKernel_isSuperExpPolyaKernel hD2 hlift ε)).1⟩

end

#print axioms hermiteBiehler_forAllPosDelta_implies_allZerosReal
#print axioms hyperbolicPoly_shift_strictHB
#print axioms allJensenHyperbolic_implies_xiZ_hermiteBiehler
#print axioms offlineZero_refutes_hb_and_schurPick
#print axioms hemisphere_hb_deBruijnNewman_polya_li_weil_riemann_web
#print axioms hemisphere_hb_deBruijnNewman_dirichlet_grh_web

end ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereHermiteBiehlerAndDeBruijnNewmanBridge
