module

public import RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
public import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import Operations.OMC.NegativePseudoPrimeParityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion

open Complex Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

@[expose] public section

/-!
# Unconditional Southern-Hemisphere Zero-Free Lens & FTDM Bridge (`GRH24`)

Transfers the unconditional all-height, all-conductor de la Vallée Poussin zero-free regions
(`ZetaZeroFreeStrip`, `DirichletZeroFreeStripAndSiegel`) via `#085`'s Möbius coordinate
`u(s) = 1 - 1 / s` into the Southern Hemisphere `‖u‖ < 1`:
1. Exact crescent geometry: `normSq (u - 1/2) - 1/4 = (1 - Re(s)) * normSq (1 - u)` and
   South-Pole distortion bounds `1 - Re(s) ≤ ‖u‖ / (1 + ‖u‖)` and `|Im(s)| ≤ ‖u‖ / (1 - ‖u‖^2)`.
2. Unconditional zero-free South-Pole disk `Metric.ball 0 (1 / 9000)` + logarithmic crescent
   for `xiUnitDiskH`.
3. Unconditional zero-free South-Pole disk `Metric.ball 0 (1 / (3614 * log (4 * N)))` for every
   non-real primitive character `χ` (`χ ^ 2 ≠ 1`), plus concrete `chi5Order4` instantiation.
4. Unconditional off-axis South-Pole disk exclusion + at-most-one real zero in
   `(-1 / (18732 * log (4 * N)), 0)` + `#123` Siegel positivity completion for real primitive `χ`.
5. FTDM structural wiring (`#140`, `#141`, `#148`, `GRH6`, `GRH8`) and off-line countercase
   refutations (explicitly noting that closing the remaining collar `r_lens ≤ ‖u‖ < 1` remains open).
-/

-- ============================================================================
-- SECTION 1: #085 SOUTHERN HEMISPHERE CRESCENT & SOUTH-POLE MAPPING BOUNDS
-- ============================================================================

theorem mobius_crescent_exact {u : ℂ} (hu : u ≠ 1) :
    let s : ℂ := 1 / (1 - u)
    (1 - u ≠ 0 ∧ s ≠ 0 ∧ mobiusUnitDiskU s = u) ∧
    Complex.normSq (u - 1 / 2) - 1 / 4 = (1 - s.re) * Complex.normSq (1 - u) ∧
    1 - s.re = (Complex.normSq u - u.re) / Complex.normSq (1 - u) ∧
    s.re = (1 - u.re) / Complex.normSq (1 - u) ∧
    s.im = u.im / Complex.normSq (1 - u) := by
  intro s
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
  have hmob : mobiusUnitDiskU s = u := by
    unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring
  have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
  have hs_re : s.re = (1 - u.re) / Complex.normSq (1 - u) := by
    dsimp only [s]
    rw [one_div, Complex.inv_re, Complex.sub_re, Complex.one_re]
  have hs_im : s.im = u.im / Complex.normSq (1 - u) := by
    dsimp only [s]
    rw [one_div, Complex.inv_im, Complex.sub_im, Complex.one_im]
    ring
  have hns_1u : Complex.normSq (1 - u) = 1 - 2 * u.re + Complex.normSq u := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hns_half : Complex.normSq (u - 1 / 2) - 1 / 4 = Complex.normSq u - u.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
      show ((1 / 2 : ℂ)).im = 0 by norm_num]
    ring
  have h1ms_re : 1 - s.re = (Complex.normSq u - u.re) / Complex.normSq (1 - u) := by
    rw [hs_re]
    field_simp [hns_pos.ne']
    rw [hns_1u]
    ring
  have hcresc : Complex.normSq (u - 1 / 2) - 1 / 4 = (1 - s.re) * Complex.normSq (1 - u) := by
    rw [hns_half, h1ms_re]
    field_simp [hns_pos.ne']
  exact ⟨⟨h1u, hs0, hmob⟩, hcresc, h1ms_re, hs_re, hs_im⟩

theorem mobius_south_pole_re_im_bounds {u : ℂ} (hu : ‖u‖ < 1) :
    let s : ℂ := 1 / (1 - u)
    1 - s.re ≤ ‖u‖ / (1 + ‖u‖) ∧
    (u ≠ 0 → 1 - s.re < ‖u‖) ∧
    |s.im| ≤ ‖u‖ / (1 - ‖u‖ ^ 2) ∧
    (‖u‖ ≤ 1 / 5000 → |s.im| < 1 / 1000) := by
  intro s
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨h1u, _, _⟩, _, h1ms_re, _, hs_im⟩ := mobius_crescent_exact hu1
  have hns_1u_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
  have hns_u_eq : Complex.normSq u = ‖u‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  have hns_1u_eq : Complex.normSq (1 - u) = 1 - 2 * u.re + ‖u‖ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    have him2 : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    linarith only [him2]
  have h_re_abs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have h1p_pos : 0 < 1 + ‖u‖ := by linarith [norm_nonneg u]
  have h1m_pos : 0 < 1 - ‖u‖ := by linarith
  have hre_bound : 1 - s.re ≤ ‖u‖ / (1 + ‖u‖) := by
    rw [h1ms_re, div_le_div_iff₀ hns_1u_pos h1p_pos]
    have hdiff : ‖u‖ * Complex.normSq (1 - u) - (1 + ‖u‖) * (Complex.normSq u - u.re) =
        (1 - ‖u‖) * (‖u‖ + u.re) := by
      rw [hns_u_eq, hns_1u_eq]; ring
    have hnn : 0 ≤ (1 - ‖u‖) * (‖u‖ + u.re) :=
      mul_nonneg h1m_pos.le (by linarith [abs_le.mp h_re_abs])
    linarith only [hdiff, hnn]
  have hre_strict : u ≠ 0 → 1 - s.re < ‖u‖ := fun hu0 => by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hlt : ‖u‖ / (1 + ‖u‖) < ‖u‖ := by
      rw [div_lt_iff₀ h1p_pos]
      nlinarith only [hu_pos]
    exact hre_bound.trans_lt hlt
  have h1m2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have him_bound : |s.im| ≤ ‖u‖ / (1 - ‖u‖ ^ 2) := by
    rw [hs_im, abs_div, abs_of_pos hns_1u_pos, div_le_div_iff₀ hns_1u_pos h1m2_pos]
    have hsq : ((1 - ‖u‖ ^ 2) * |u.im|) ^ 2 ≤ (‖u‖ * Complex.normSq (1 - u)) ^ 2 := by
      have him2 : u.im ^ 2 = ‖u‖ ^ 2 - u.re ^ 2 := by
        have h1 : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        linarith only [h1]
      have hdiff : (‖u‖ * Complex.normSq (1 - u)) ^ 2 - ((1 - ‖u‖ ^ 2) * |u.im|) ^ 2 =
          ((1 + ‖u‖ ^ 2) * u.re - 2 * ‖u‖ ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, hns_1u_eq, him2]; ring
      have hnn := sq_nonneg ((1 + ‖u‖ ^ 2) * u.re - 2 * ‖u‖ ^ 2)
      linarith only [hdiff, hnn]
    exact mul_comm _ (|u.im|) ▸ (sq_le_sq₀ (mul_nonneg h1m2_pos.le (abs_nonneg _))
      (mul_nonneg (norm_nonneg u) hns_1u_pos.le)).mp hsq
  have him_small : ‖u‖ ≤ 1 / 5000 → |s.im| < 1 / 1000 := fun h5000 => by
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    calc |s.im| ≤ ‖u‖ / (1 - ‖u‖ ^ 2) := him_bound
      _ ≤ (1 / 5000) / (1 / 2) := div_le_div₀ (by norm_num) h5000 (by norm_num) hden_ge
      _ < 1 / 1000 := by norm_num
  exact ⟨hre_bound, hre_strict, him_bound, him_small⟩

-- ============================================================================
-- SECTION 2: UNCONDITIONAL HEMISPHERE ZERO-FREE DISKS FOR ξ & L(s, χ)
-- ============================================================================

private lemma xiUnitDiskH_ne_zero_of_zeta_ne_zero {u : ℂ} (hu : ‖u‖ < 1) (hu0 : u ≠ 0)
    (hzeta : riemannZeta (1 / (1 - u)) ≠ 0) : xiUnitDiskH u ≠ 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨_, hs0, hmob⟩, _, _, _, _⟩ := mobius_crescent_exact hu1
  set s : ℂ := 1 / (1 - u)
  have hs1 : s ≠ 1 := fun h => by
    have : mobiusUnitDiskU s = 0 := by rw [h]; unfold mobiusUnitDiskU; norm_num
    rw [hmob] at this; exact hu0 this
  have hcomp_ne : completedRiemannZeta s ≠ 0 := fun h0 => by
    rw [riemannZeta_def_of_ne_zero hs0, h0, zero_div] at hzeta
    exact hzeta rfl
  rw [← hmob, xiUnitDiskH_origin_and_circle_ray.2.1 s hs0,
    completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) hcomp_ne

theorem xiUnitDiskH_hemisphere_crescent_zero_free :
    (∀ u : ℂ, ‖u‖ < 1 → u ≠ 0 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (8000 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (1 / 9000), xiUnitDiskH u ≠ 0) ∧
    (∀ r : ℝ, -1 < r → r < 1 → xiUnitDiskH (r : ℂ) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hu0 hcresc
    have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
    obtain ⟨⟨h1u, _, _⟩, hcr, _, _, _⟩ := mobius_crescent_exact hu1
    have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
    set s : ℂ := 1 / (1 - u)
    have hre_bound : 1 - 1 / (8000 * Real.log (|s.im| + 3)) ≤ s.re := by
      have hle1 : (1 - s.re) * Complex.normSq (1 - u) ≤
          (1 / (8000 * Real.log (|s.im| + 3))) * Complex.normSq (1 - u) := by
        rw [← hcr]; simpa [div_eq_inv_mul, mul_comm] using hcresc
      have h1ms := le_of_mul_le_mul_right hle1 hns_pos
      linarith only [h1ms]
    exact xiUnitDiskH_ne_zero_of_zeta_ne_zero hu hu0
      (riemannZeta_deLaValleePoussin_zero_free hre_bound)
  · intro u hu
    by_cases hu0 : u = 0
    · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu_norm : ‖u‖ < 1 / 9000 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hu_lt1 : ‖u‖ < 1 := hu_norm.trans (by norm_num)
      obtain ⟨_, hre_strict, _, him_small⟩ := mobius_south_pole_re_im_bounds hu_lt1
      set s : ℂ := 1 / (1 - u)
      have him_lt : |s.im| < 1 / 1000 := him_small (by linarith)
      have hlog_lt : Real.log (|s.im| + 3) < 11 / 10 := by
        have hlt : |s.im| + 3 < 3001 / 1000 := by linarith
        exact (Real.log_lt_log (by positivity) hlt).trans log_three_point_zero_zero_one_lt
      have hlog_pos : 0 < Real.log (|s.im| + 3) :=
        zero_lt_one.trans (lt_of_lt_of_le one_lt_log_three
          (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])))
      have hden_lt : 8000 * Real.log (|s.im| + 3) < 9000 := by linarith only [hlog_lt]
      have h1m_lt : 1 - s.re < 1 / (8000 * Real.log (|s.im| + 3)) := by
        calc 1 - s.re < ‖u‖ := hre_strict hu0
          _ < 1 / 9000 := hu_norm
          _ < 1 / (8000 * Real.log (|s.im| + 3)) :=
              div_lt_div_of_pos_left one_pos (by positivity) hden_lt
      exact xiUnitDiskH_ne_zero_of_zeta_ne_zero hu_lt1 hu0
        (riemannZeta_deLaValleePoussin_zero_free (by linarith only [h1m_lt]))
  · intro r hr1 hr2
    by_cases hr0 : r = 0
    · rw [hr0, Complex.ofReal_zero, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu_lt1 : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr ⟨hr1, hr2⟩
      have hrC0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
      by_cases hneg : r < 0
      · set s_real : ℝ := 1 / (1 - r)
        have hs_lo : 1 / 2 < s_real := by
          dsimp only [s_real]; rw [lt_div_iff₀ (by linarith)]; linarith
        have hs_hi : s_real < 1 := by
          dsimp only [s_real]; rw [div_lt_one (by linarith)]; linarith
        have hxi_s := conditional_no_siegel_zero_of_absorber_positivity
          completedXiAbsorber_noSiegelZero hs_lo hs_hi
        have hs_eq : (1 : ℂ) / (1 - (r : ℂ)) = (s_real : ℂ) := by
          dsimp only [s_real]; push_cast; rfl
        have hmob : mobiusUnitDiskU (s_real : ℂ) = (r : ℂ) := by
          rw [← hs_eq]
          exact (mobius_crescent_exact (fun h => hr2.ne (by exact_mod_cast h))).1.2.2
        have hprod_eq : ((s_real : ℂ) * (1 - (s_real : ℂ))) = ((s_real * (1 - s_real) : ℝ) : ℂ) := by
          push_cast; ring
        rw [← hmob, xiUnitDiskH_origin_and_circle_ray.2.1 (s_real : ℂ)
          (Complex.ofReal_ne_zero.mpr (by linarith)), hprod_eq]
        exact hxi_s
      · have h1ms_re : 1 ≤ (1 / (1 - (r : ℂ))).re := by
          have h1 : (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, Complex.ofReal_re, le_div_iff₀ (by linarith)]
          have hpos_r : 0 < r := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hr0)
          linarith
        exact xiUnitDiskH_ne_zero_of_zeta_ne_zero hu_lt1 hrC0
          (riemannZeta_ne_zero_of_one_le_re h1ms_re)

private lemma generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {u : ℂ} (hu : ‖u‖ < 1)
    (hL : DirichletCharacter.LFunction χ (1 / (1 - u)) ≠ 0) :
    generalCharUnitDiskH N χ u ≠ 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨_, hs0, _⟩, _, _, _, _⟩ := mobius_crescent_exact hu1
  set s : ℂ := 1 / (1 - u)
  have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := fun h0 => by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h0, zero_div] at hL
    exact hL rfl
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hpow_ne : (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hN_c0)
  unfold generalCharUnitDiskH
  rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
  exact mul_ne_zero hpow_ne hcomp_ne

theorem generalCharUnitDiskH_nonreal_hemisphere_zero_free {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (hχ2 : χ ^ 2 ≠ 1) :
    (∀ u : ℂ, ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (3614 * Real.log ((N : ℝ) * (|(1 / (1 - u)).im| + 3))) →
      generalCharUnitDiskH N χ u ≠ 0) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (4 * (N : ℝ)))),
      generalCharUnitDiskH N χ u ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro u hu hcresc
    have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
    obtain ⟨⟨h1u, _, _⟩, hcr, _, _, _⟩ := mobius_crescent_exact hu1
    have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
    set s : ℂ := 1 / (1 - u)
    have hre_bound : 1 - 1 / (3614 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re := by
      have hle1 : (1 - s.re) * Complex.normSq (1 - u) ≤
          (1 / (3614 * Real.log ((N : ℝ) * (|s.im| + 3)))) * Complex.normSq (1 - u) := by
        rw [← hcr]; simpa [div_eq_inv_mul, mul_comm] using hcresc
      have h1ms := le_of_mul_le_mul_right hle1 hns_pos
      linarith only [h1ms]
    exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 h_prim hu
      (dirichletL_nonreal_deLaValleePoussin_zero_free hχ2 hre_bound)
  · intro u hu
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hlog4N_gt : (5 / 3 : ℝ) < Real.log (4 * (N : ℝ)) :=
      lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by linarith))
    have hu_norm : ‖u‖ < 1 / (3614 * Real.log (4 * (N : ℝ))) := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    have hu_5000 : ‖u‖ ≤ 1 / 5000 := by
      refine hu_norm.le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hlog4N_gt]
    have hu_lt1 : ‖u‖ < 1 := hu_5000.trans_lt (by norm_num)
    obtain ⟨hre_bound, _, _, him_small⟩ := mobius_south_pole_re_im_bounds hu_lt1
    set s : ℂ := 1 / (1 - u)
    have him_lt : |s.im| < 1 / 1000 := him_small hu_5000
    have hlog_lt : Real.log ((N : ℝ) * (|s.im| + 3)) < Real.log (4 * (N : ℝ)) :=
      Real.log_lt_log (by positivity) (by nlinarith [abs_nonneg s.im])
    have hlog_pos : 0 < Real.log ((N : ℝ) * (|s.im| + 3)) :=
      lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six
        (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])))
    have h1m_le : 1 - s.re ≤ 1 / (3614 * Real.log ((N : ℝ) * (|s.im| + 3))) := by
      calc 1 - s.re ≤ ‖u‖ / (1 + ‖u‖) := hre_bound
        _ ≤ ‖u‖ := div_le_self (norm_nonneg u) (by linarith [norm_nonneg u])
        _ ≤ 1 / (3614 * Real.log (4 * (N : ℝ))) := hu_norm.le
        _ ≤ 1 / (3614 * Real.log ((N : ℝ) * (|s.im| + 3))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hlog_lt])
    exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 h_prim hu_lt1
      (dirichletL_nonreal_deLaValleePoussin_zero_free hχ2 (by linarith only [h1m_le]))

theorem chi5Order4_hemisphere_south_pole_disk_zero_free :
    ∀ u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (20 : ℝ))),
      generalCharUnitDiskH 5 chi5Order4 u ≠ 0 := by
  have h_prim : chi5Order4.IsPrimitive := chi5Order4_isPrimitive_and_nonreal.1
  have hχ2 : chi5Order4 ^ 2 ≠ 1 := fun h =>
    chi5Order4_isPrimitive_and_nonreal.2.1 (inv_eq_of_mul_eq_one_left (pow_two chi5Order4 ▸ h))
  intro u hu
  have h20 : (4 * ((5 : ℕ) : ℝ)) = 20 := by norm_num
  rw [← h20] at hu
  exact (generalCharUnitDiskH_nonreal_hemisphere_zero_free (N := 5) (by norm_num) h_prim hχ2).2 u hu

theorem generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk
    {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) (hχ2 : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    let r_real : ℝ := 1 / (18732 * Real.log (4 * (N : ℝ)))
    (∀ u ∈ Metric.ball (0 : ℂ) r_real, u.im ≠ 0 → generalCharUnitDiskH N χ u ≠ 0) ∧
    (∀ r : ℝ, 0 ≤ r → r < r_real → generalCharUnitDiskH N χ (r : ℂ) ≠ 0) ∧
    (∀ r₁ r₂ : ℝ, -r_real < r₁ → r₁ < 0 → -r_real < r₂ → r₂ < 0 →
      generalCharUnitDiskH N χ (r₁ : ℂ) = 0 →
      generalCharUnitDiskH N χ (r₂ : ℂ) = 0 → r₁ = r₂) ∧
    (∀ (χZ : ℤ → ℤ), χ.rootNumber = 1 → (∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) →
      NoSiegelZeroPositivityContract (completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_real, generalCharUnitDiskH N χ u ≠ 0) := by
  intro r_real
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog4N_gt : (5 / 3 : ℝ) < Real.log (4 * (N : ℝ)) :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by linarith))
  have hr_pos : 0 < r_real := by dsimp only [r_real]; positivity
  have hr_le : r_real ≤ 1 / 5000 := by
    dsimp only [r_real]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hlog4N_gt]
  have h_off : ∀ u ∈ Metric.ball (0 : ℂ) r_real, u.im ≠ 0 → generalCharUnitDiskH N χ u ≠ 0 := by
    intro u hu hu_im
    have hu_norm : ‖u‖ < r_real := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hu_5000 : ‖u‖ ≤ 1 / 5000 := hu_norm.le.trans hr_le
    have hu_lt1 : ‖u‖ < 1 := hu_5000.trans_lt (by norm_num)
    have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu_lt1; exact lt_irrefl 1 hu_lt1
    obtain ⟨⟨h1u, _, _⟩, _, _, _, hs_im⟩ := mobius_crescent_exact hu1
    obtain ⟨hre_bound, _, _, him_small⟩ := mobius_south_pole_re_im_bounds hu_lt1
    set s : ℂ := 1 / (1 - u)
    have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u
    have hs_im_ne : s.im ≠ 0 := by
      rw [hs_im]; exact div_ne_zero hu_im hns_pos.ne'
    have him_lt : |s.im| < 1 / 1000 := him_small hu_5000
    have hlog_lt : Real.log ((N : ℝ) * (|s.im| + 3)) < Real.log (4 * (N : ℝ)) :=
      Real.log_lt_log (by positivity) (by nlinarith [abs_nonneg s.im])
    have hlog_pos : 0 < Real.log ((N : ℝ) * (|s.im| + 3)) :=
      lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six
        (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])))
    have h1m_le : 1 - s.re ≤ 1 / (18732 * Real.log ((N : ℝ) * (|s.im| + 3))) := by
      calc 1 - s.re ≤ ‖u‖ / (1 + ‖u‖) := hre_bound
        _ ≤ ‖u‖ := div_le_self (norm_nonneg u) (by linarith [norm_nonneg u])
        _ ≤ r_real := hu_norm.le
        _ ≤ 1 / (18732 * Real.log ((N : ℝ) * (|s.im| + 3))) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hlog_lt])
    exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 h_prim hu_lt1
      (dirichletL_real_deLaValleePoussin_zero_free_off_real hχ2 hχ hs_im_ne
        (by linarith only [h1m_le]))
  have h_pos_ray : ∀ r : ℝ, 0 ≤ r → r < r_real → generalCharUnitDiskH N χ (r : ℂ) ≠ 0 := by
    intro r hr0 hr_lt
    have hu_lt1 : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr0]; linarith only [hr_lt, hr_le]
    have hre1 : 1 ≤ (1 / (1 - (r : ℂ))).re := by
      have h1 : (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.ofReal_re, le_div_iff₀ (by linarith only [hr_lt, hr_le])]
      linarith only [hr0]
    exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 h_prim hu_lt1
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hre1)
  have h_uniq : ∀ r₁ r₂ : ℝ, -r_real < r₁ → r₁ < 0 → -r_real < r₂ → r₂ < 0 →
      generalCharUnitDiskH N χ (r₁ : ℂ) = 0 →
      generalCharUnitDiskH N χ (r₂ : ℂ) = 0 → r₁ = r₂ := by
    have hs_zero : ∀ r : ℝ, -r_real < r → r < 0 →
        generalCharUnitDiskH N χ (r : ℂ) = 0 →
        1 - 1 / (18732 * Real.log (3 * (N : ℝ))) ≤ (1 / (1 - r)) ∧
          (1 / (1 - r)) < 1 ∧
          DirichletCharacter.LFunction χ ((1 / (1 - r) : ℝ) : ℂ) = 0 := by
      intro r hr_lo hr_hi hH0
      have hu_lt1 : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonpos hr_hi.le]; linarith only [hr_lo, hr_le]
      have hL0 : DirichletCharacter.LFunction χ (1 / (1 - (r : ℂ))) = 0 := by
        by_contra hne
        exact absurd hH0 (generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 h_prim hu_lt1 hne)
      have hsC : (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by push_cast; rfl
      rw [hsC] at hL0
      have hlog3N_lt : Real.log (3 * (N : ℝ)) < Real.log (4 * (N : ℝ)) :=
        Real.log_lt_log (by positivity) (by linarith)
      have hlog3N_pos : 0 < Real.log (3 * (N : ℝ)) :=
        lt_trans (by norm_num) (lt_of_lt_of_le five_thirds_lt_log_six
          (Real.log_le_log (by norm_num) (by linarith)))
      have h1ms : 1 - (1 / (1 - r)) < 1 / (18732 * Real.log (3 * (N : ℝ))) := by
        have h1eq : 1 - 1 / (1 - r) = (-r) / (1 - r) := by field_simp [show 1 - r ≠ 0 by linarith]; ring
        have hdiv : (-r) / (1 - r) < -r := div_lt_self (by linarith) (by linarith)
        calc 1 - 1 / (1 - r) = (-r) / (1 - r) := h1eq
          _ < -r := hdiv
          _ < r_real := by linarith
          _ < 1 / (18732 * Real.log (3 * (N : ℝ))) :=
              div_lt_div_of_pos_left one_pos (by positivity) (by linarith only [hlog3N_lt])
      have hs_lt1 : 1 / (1 - r) < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact ⟨by linarith only [h1ms], hs_lt1, hL0⟩
    intro r₁ r₂ hr₁_lo hr₁_hi hr₂_lo hr₂_hi hz₁ hz₂
    obtain ⟨hlo₁, hlt₁, hL₁⟩ := hs_zero r₁ hr₁_lo hr₁_hi hz₁
    obtain ⟨hlo₂, hlt₂, hL₂⟩ := hs_zero r₂ hr₂_lo hr₂_hi hz₂
    have hs_eq := (dirichletL_real_siegel_zero_at_most_one_simple hχ2 hχ).2
      (1 / (1 - r₁)) (1 / (1 - r₂)) hlo₁ hlt₁ hlo₂ hlt₂ hL₁ hL₂
    have hden : 1 - r₁ = 1 - r₂ := by
      have := congrArg (· ⁻¹) hs_eq
      simpa only [one_div, inv_inv] using this
    linarith only [hden]
  have h_siegel_gate : ∀ (χZ : ℤ → ℤ), χ.rootNumber = 1 → (∀ n : ℤ, (χZ n : ℂ) = χ (n : ZMod N)) →
      NoSiegelZeroPositivityContract (completedCharAbsorber N χZ (if χ.Even then .even0 else .odd1)) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_real, generalCharUnitDiskH N χ u ≠ 0 := by
    intro χZ hroot hmatch hpos u hu
    by_cases him : u.im ≠ 0
    · exact h_off u hu him
    · have him0 : u.im = 0 := not_ne_iff.mp him
      have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using him0)
      rw [hu_eq]
      have hu_abs : |u.re| < r_real := by
        rw [Metric.mem_ball, dist_zero_right, hu_eq, Complex.norm_real, Real.norm_eq_abs] at hu
        exact hu
      by_cases hr0 : 0 ≤ u.re
      · exact h_pos_ray u.re hr0 (abs_lt.mp hu_abs).2
      · have hr_neg : u.re < 0 := not_le.mp hr0
        set σ : ℝ := 1 / (1 - u.re)
        have hσ_lo : 1 / 2 < σ := by
          dsimp only [σ]; rw [lt_div_iff₀ (by linarith only [hr_neg])]
          linarith only [(abs_lt.mp hu_abs).1, hr_le]
        have hσ_hi : σ < 1 := by
          dsimp only [σ]; rw [div_lt_one (by linarith only [hr_neg])]
          linarith only [hr_neg]
        have hχinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left (pow_two χ ▸ hχ2)
        have hne_abs := conditional_no_siegel_zero_of_absorber_positivity hpos hσ_lo hσ_hi
        have h_bridge := (generalCharAbsorber_eq_completedLFunction hN2 h_prim (σ : ℂ)).2.2
          χZ hχinv hroot hmatch
        have hs_eq : (1 : ℂ) / (1 - (u.re : ℂ)) = (σ : ℂ) := by
          dsimp only [σ]; push_cast; rfl
        have hprod_eq : ((σ : ℂ) * (1 - (σ : ℂ))) = ((σ * (1 - σ) : ℝ) : ℂ) := by
          push_cast; ring
        unfold generalCharUnitDiskH
        rw [hs_eq, h_bridge, hprod_eq]
        exact hne_abs
  exact ⟨h_off, h_pos_ray, h_uniq, h_siegel_gate⟩

-- ============================================================================
-- SECTION 3: FTDM (#140, #141, #148, GRH6, GRH8) STRUCTURAL WIRING
-- ============================================================================

theorem ftdm_neg_pseudoprime_and_third_degree_flattening_bundle :
    (∀ T : ℕ, T % 2 ≠ 0 → T % 3 ≠ 0 → (-((T * T : ℕ) : ℤ)) % 6 = 5) ∧
    (∀ E : ℤ, 6 ≤ (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card) ∧
    (∀ T : ℕ, ∀ orientPos : Bool,
      gaussIntToComplex (evalGaussRSC (mkNegPseudoPrimeRSC T orientPos)) = -((T * T : ℕ) : ℂ)) ∧
    (∀ z : ℂ, ((spectralAbsorberA z).im = 0 ∧ (1 / 4 : ℝ) < (spectralAbsorberA z).re) ↔
      (z.re = 0 ∧ z.im ≠ 0)) ∧
    (∀ zp : ℂ, ‖zp‖ < 1 → 1 / (1 - Complex.I * zp) = (1 + Complex.I * zp) / (1 + zp * zp)) ∧
    (∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ),
      psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x ∧
      (∀ T : ℕ,
        (χ.Odd → χ (-((T * T : ℕ) : ZMod q)) = -(χ (T : ZMod q)) ^ 2) ∧
        (χ.Even → χ (-((T * T : ℕ) : ZMod q)) = (χ (T : ZMod q)) ^ 2))) ∧
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}, (1 / 2 : ℝ) < s.re →
      DirichletCharacter.LFunction (χ ^ 2) (2 * s) ≠ 0) :=
  ⟨fun T h2 h3 => neg_rough_pseudosquare_mod_six_eq_five T h2 h3,
   fun E => (mod30_wheel_at_least_six_sqa_immune_lanes E).2.2.1,
   fun T orientPos => gaussIntToComplex_mkNegPseudoPrimeRSC T orientPos,
   fun z => spectralAbsorberA_critical_line_isomorphism z,
   fun zp hz => (quarter_turn_euler_factor_identity zp hz).2.2,
   fun χ x => ⟨(psiChi_exact_three_way_even_depth_split χ x).1,
     (psiChi_exact_three_way_even_depth_split χ x).2.2.1⟩,
   fun {_q} _ χ {_s} hs => (even_depth_LSeries_analytic_and_pole_isolation_on_half_plane χ hs).1⟩

-- ============================================================================
-- SECTION 4: COUNTERCASE REFUTATIONS & HONEST CONSOLIDATED GRH24 THEOREM
-- ============================================================================

theorem offline_countercase_refutation_and_honest_grh24_closure :
    -- (1) Any off-line counterexample zero inside the unconditional zeta South-Pole disk or crescent is impossible
    (¬ ∃ u ∈ Metric.ball (0 : ℂ) (1 / 9000), xiUnitDiskH u = 0) ∧
    (¬ ∃ s : ℂ, 1 - 1 / (8000 * Real.log (|s.im| + 3)) ≤ s.re ∧ riemannZeta s = 0) ∧
    -- (2) Any non-real primitive L-function zero inside its unconditional South-Pole disk or crescent is impossible
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ^ 2 ≠ 1 →
      (¬ ∃ u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (4 * (N : ℝ)))),
        generalCharUnitDiskH N χ u = 0) ∧
      (¬ ∃ s : ℂ, 1 - 1 / (3614 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re ∧
        DirichletCharacter.LFunction χ s = 0)) ∧
    -- (3) Countercase-proves-forward-case: any critical-strip off-line zero of `ζ` forces a zero in the
    --     outer Southern Hemisphere collar `1 / 9000 ≤ ‖u‖ < 1` and refutes `RiemannHypothesisTarget`
    ((∃ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ s.re ≠ 1 / 2) →
      ¬ RiemannHypothesisTarget ∧
      ∃ u : ℂ, 1 / 9000 ≤ ‖u‖ ∧ ‖u‖ < 1 ∧ xiUnitDiskH u = 0) ∧
    -- (4) Concrete non-real complex character anchor (`chi5Order4`, `GRH22c.1`)
    (∀ u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (20 : ℝ))),
      generalCharUnitDiskH 5 chi5Order4 u ≠ 0) ∧
    -- (5) Real primitive `χ` (`χ^2 = 1`): unconditional off-axis South-Pole disk + Siegel exclusivity
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      (∀ u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (N : ℝ)))), u.im ≠ 0 →
        generalCharUnitDiskH N χ u ≠ 0) ∧
      (∀ β₁ β₂ : ℝ, 1 - 1 / (18732 * Real.log (3 * (N : ℝ))) ≤ β₁ → β₁ < 1 →
        1 - 1 / (18732 * Real.log (3 * (N : ℝ))) ≤ β₂ → β₂ < 1 →
        DirichletCharacter.LFunction χ (β₁ : ℂ) = 0 →
        DirichletCharacter.LFunction χ (β₂ : ℂ) = 0 → β₁ = β₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, hu, hz⟩
    exact xiUnitDiskH_hemisphere_crescent_zero_free.2.1 u hu hz
  · rintro ⟨s, hs, hz⟩
    exact riemannZeta_deLaValleePoussin_zero_free hs hz
  · intro N _ hN2 χ hprim hχ2
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hz⟩
      exact (generalCharUnitDiskH_nonreal_hemisphere_zero_free hN2 hprim hχ2).2 u hu hz
    · rintro ⟨s, hs, hz⟩
      exact dirichletL_nonreal_deLaValleePoussin_zero_free hχ2 hs hz
  · rintro ⟨s, hz0, h0, h1, hne⟩
    have hnotRH : ¬ RiemannHypothesisTarget := fun hRH => hne (hRH s hz0 h0 h1)
    have hnot_disk : ¬ (∀ u : ℂ, ‖u‖ < 1 → xiUnitDiskH u ≠ 0) := fun h =>
      hnotRH (riemannHypothesisTarget_iff_unitDisk_nonzero.mpr h)
    push Not at hnot_disk
    obtain ⟨u, hu1, hu0⟩ := hnot_disk
    have hge : 1 / 9000 ≤ ‖u‖ := by
      by_contra hlt
      exact xiUnitDiskH_hemisphere_crescent_zero_free.2.1 u
        (Metric.mem_ball.mpr (by simpa [dist_zero_right] using not_le.mp hlt)) hu0
    exact ⟨hnotRH, u, hge, hu1, hu0⟩
  · exact chi5Order4_hemisphere_south_pole_disk_zero_free
  · intro N _ hN2 χ hprim hχ2 hχ
    refine ⟨(generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk hN2 hprim hχ2 hχ).1,
      (dirichletL_real_siegel_zero_at_most_one_simple hχ2 hχ).2⟩

/-- **Tightened `#085` Hemisphere Crescent + South-Pole Ball (`1 / 3698`, `1 / 5200`, `GRH38`):**
    Combines `riemannZeta_deLaValleePoussin_zero_free_tight_3698` with the `1 / 5200` South-Pole ball
    (`|s.im| < 1 / 1000`, `3698 * (11 / 10) = 4067.8 < 5200`) and full `1 / 5200 ≤ ‖u‖ < 1` collar. -/
theorem xiUnitDiskH_hemisphere_crescent_zero_free_tight_3698 :
    (∀ u : ℂ, ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (3698 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) (1 / 5200), xiUnitDiskH u ≠ 0) ∧
    (∀ u : ℂ, 1 / 5200 ≤ ‖u‖ → ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (3698 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0) := by
  have hcresc_fn : ∀ u : ℂ, ‖u‖ < 1 →
      Complex.normSq (u - 1 / 2) - 1 / 4 ≤
        Complex.normSq (1 - u) / (3698 * Real.log (|(1 / (1 - u)).im| + 3)) →
      xiUnitDiskH u ≠ 0 := by
    intro u hu hcresc
    by_cases hu0 : u = 0
    · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
      obtain ⟨⟨h1u_ne, _, _⟩, hcr, _, _, _⟩ := mobius_crescent_exact hu1
      have hns_pos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.mpr h1u_ne
      set s : ℂ := 1 / (1 - u)
      have hre_bound : 1 - 1 / (3698 * Real.log (|s.im| + 3)) ≤ s.re := by
        have hle1 : (1 - s.re) * Complex.normSq (1 - u) ≤
            (1 / (3698 * Real.log (|s.im| + 3))) * Complex.normSq (1 - u) := by
          rw [← hcr]; simpa [div_eq_inv_mul, mul_comm] using hcresc
        have h1ms := le_of_mul_le_mul_right hle1 hns_pos
        linarith only [h1ms]
      exact xiUnitDiskH_ne_zero_of_zeta_ne_zero hu hu0
        (riemannZeta_deLaValleePoussin_zero_free_tight_3698 hre_bound)
  refine ⟨hcresc_fn, ?_, fun u _ hu1 hc => hcresc_fn u hu1 hc⟩
  · intro u hu
    by_cases hu0 : u = 0
    · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
    · have hu_norm : ‖u‖ < 1 / 5200 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hu_lt1 : ‖u‖ < 1 := hu_norm.trans (by norm_num)
      obtain ⟨_, hre_strict, _, him_small⟩ := mobius_south_pole_re_im_bounds hu_lt1
      set s : ℂ := 1 / (1 - u)
      have him_lt : |s.im| < 1 / 1000 := him_small (by linarith)
      have hlog_lt : Real.log (|s.im| + 3) < 11 / 10 := by
        have hlt : |s.im| + 3 < 3001 / 1000 := by linarith
        exact (Real.log_lt_log (by positivity) hlt).trans log_three_point_zero_zero_one_lt
      have hlog_pos : 0 < Real.log (|s.im| + 3) :=
        zero_lt_one.trans (lt_of_lt_of_le one_lt_log_three
          (Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])))
      have hden_lt : 3698 * Real.log (|s.im| + 3) < 5200 := by linarith only [hlog_lt]
      have h1m_lt : 1 - s.re < 1 / (3698 * Real.log (|s.im| + 3)) := by
        calc 1 - s.re < ‖u‖ := hre_strict hu0
          _ < 1 / 5200 := hu_norm
          _ < 1 / (3698 * Real.log (|s.im| + 3)) :=
              div_lt_div_of_pos_left one_pos (by positivity) hden_lt
      exact xiUnitDiskH_ne_zero_of_zeta_ne_zero hu_lt1 hu0
        (riemannZeta_deLaValleePoussin_zero_free_tight_3698 (by linarith only [h1m_lt]))

end

#print axioms mobius_crescent_exact
#print axioms mobius_south_pole_re_im_bounds
#print axioms xiUnitDiskH_hemisphere_crescent_zero_free
#print axioms xiUnitDiskH_hemisphere_crescent_zero_free_tight_3698
#print axioms generalCharUnitDiskH_nonreal_hemisphere_zero_free
#print axioms chi5Order4_hemisphere_south_pole_disk_zero_free
#print axioms generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk
#print axioms ftdm_neg_pseudoprime_and_third_degree_flattening_bundle
#print axioms offline_countercase_refutation_and_honest_grh24_closure

end ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
