module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.AbsMax

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators

@[expose] public section

/-!
# Caratheodory-Pick & Schur-Pick-Nevanlinna Kernel Positivity on the Unit Disk

Implements Section 2 of the GRH23 Hemisphere / Hermite-Biehler / de Bruijn-Newman equivalence web:
1. Unconditional Caratheodory-Pick equivalence on `Metric.ball (0 : C) 1`:
   an analytic function `c` on `ball 0 1` satisfies `0 ≤ (c u).re` everywhere iff
   `caratheodoryPickKernel c u v = (c u + conj (c v)) / (1 - u * conj v)` is Hermitian PSD
   across all finite node sets inside `ball 0 1` (proved unconditionally via Herglotz
   circle-average representation on `r ∈ (r₀, 1)` + radial limit `r → 1⁻`).
2. Unconditional Schur-Pick-Nevanlinna equivalence on `Metric.ball (0 : C) 1`:
   an analytic function `s` on `ball 0 1` satisfies `‖s u‖ ≤ 1` everywhere iff
   `schurPickKernel s u v = (1 - s u * conj (s v)) / (1 - u * conj v)` is Hermitian PSD
   (proved via Maximum Modulus when `‖s u₀‖ = 1` and Cayley transform when `‖s‖ < 1`).
3. Countercase-proves-forward-case: any single off-line pole/contraction violation `1 < ‖s u₀‖`
   or `(c u₀).re < 0` forces a strictly negative diagonal Pick pivot `< 0`, directly refuting PSD.
-/

-- ============================================================================
-- SECTION 1: PUBLIC DEFINITIONS
-- ============================================================================

/-- Caratheodory-Pick Hermitian kernel `(c u + conj (c v)) / (1 - u * conj v)` on `ball 0 1`. -/
noncomputable def caratheodoryPickKernel (c : ℂ → ℂ) (u v : ℂ) : ℂ :=
  (c u + starRingEnd ℂ (c v)) / (1 - u * starRingEnd ℂ v)

/-- Schur-Pick-Nevanlinna Hermitian kernel `(1 - s u * conj (s v)) / (1 - u * conj v)` on `ball 0 1`. -/
noncomputable def schurPickKernel (s : ℂ → ℂ) (u v : ℂ) : ℂ :=
  (1 - s u * starRingEnd ℂ (s v)) / (1 - u * starRingEnd ℂ v)

/-- Finite-node Hermitian positive semidefiniteness of a kernel `K : C -> C -> C` on `U : Set C`. -/
def IsKernelHermitianPSD (K : ℂ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ (n : ℕ) (nodes : Fin n → ℂ), (∀ i, nodes i ∈ U) → ∀ w : Fin n → ℂ,
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (w i) * K (nodes i) (nodes j) * w j).re

-- ============================================================================
-- SECTION 2: HERGLOTZ CIRCLE-AVERAGE IDENTITY & CARATHEODORY-PICK EQUIVALENCE
-- ============================================================================

private theorem herglotz_kernel_circleAverage_id {c : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : DiffContOnCl ℂ c (ball 0 r)) {u v : ℂ} (hu : u ∈ ball (0 : ℂ) r) (hv : v ∈ ball (0 : ℂ) r) :
    (c u + starRingEnd ℂ (c v)) / ((r : ℂ) ^ 2 - u * starRingEnd ℂ v) =
      2 * Real.circleAverage (fun ζ => (((c ζ).re : ℝ) : ℂ) / ((ζ - u) * starRingEnd ℂ (ζ - v))) 0 r := by
  have hun : ‖u‖ < r := mem_ball_zero_iff.mp hu
  have hvn : ‖v‖ < r := mem_ball_zero_iff.mp hv
  have hden_ne : (r : ℂ) ^ 2 - u * starRingEnd ℂ v ≠ 0 := fun h0 => by
    have heq : (r : ℂ) ^ 2 = u * starRingEnd ℂ v := sub_eq_zero.mp h0
    have hn := congrArg norm heq
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_mul, Complex.norm_conj] at hn
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hzeta_ne : ∀ (w : ℂ), ‖w‖ < r → ∀ ζ ∈ sphere (0 : ℂ) |r|, ζ - w ≠ 0 := fun w hw ζ hζ h0 => by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hζ
    have : ζ = w := sub_eq_zero.mp h0
    linarith [this ▸ hw]
  have hc_abs : DiffContOnCl ℂ c (ball 0 |r|) := by rwa [abs_of_pos hr]
  have hu_abs : u ∈ ball (0 : ℂ) |r| := by rwa [abs_of_pos hr]
  have hc_sph : ContinuousOn c (sphere (0 : ℂ) |r|) := by
    rw [abs_of_pos hr]
    exact hc.continuousOn.mono (sphere_subset_closedBall.trans (by rw [closure_ball 0 hr.ne']))
  let S₁ : ℂ → ℂ := fun ζ => ((ζ + u) / (ζ - u)) * c ζ
  let S₃ : ℂ → ℂ := fun ζ => starRingEnd ℂ ((ζ + v) / (ζ - v)) * c ζ
  let S₂ : ℂ → ℂ := fun ζ => starRingEnd ℂ ((ζ + v) / (ζ - v)) * starRingEnd ℂ (c ζ)
  let S₄ : ℂ → ℂ := fun ζ => ((ζ + u) / (ζ - u)) * starRingEnd ℂ (c ζ)
  have hS₁ : Real.circleAverage S₁ 0 r = 2 * c u - c 0 := by
    have hdiv : Real.circleAverage (fun ζ => (((ζ - 0) / (ζ - u)) • c ζ)) 0 r = c u :=
      hc_abs.circleAverage_smul_div hu_abs
    have hmean : Real.circleAverage c 0 r = c 0 := hc_abs.circleAverage
    have hci_scaled : CircleIntegrable (fun ζ => (2 : ℂ) • (((ζ - 0) / (ζ - u)) • c ζ)) 0 r := by
      refine (ContinuousOn.mul continuousOn_const
        (((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_).mul
          hc_sph)).circleIntegrable'
      intro ζ hζ
      exact hzeta_ne u hun ζ (by simpa [mem_sphere_zero_iff_norm] using hζ)
    have hci2 : CircleIntegrable c 0 r := hc_sph.circleIntegrable'
    have hcongr : Set.EqOn S₁ (fun ζ => (2 : ℂ) • (((ζ - 0) / (ζ - u)) • c ζ) - c ζ) (sphere 0 |r|) := by
      intro ζ hζ
      have hne := hzeta_ne u hun ζ hζ
      dsimp only [S₁, smul_eq_mul]
      field_simp [hne]; ring
    rw [Real.circleAverage_congr_sphere hcongr,
      Real.circleAverage_fun_sub hci_scaled hci2,
      show Real.circleAverage (fun ζ => (2 : ℂ) • (((ζ - 0) / (ζ - u)) • c ζ)) 0 r =
        (2 : ℂ) • Real.circleAverage (fun ζ => ((ζ - 0) / (ζ - u)) • c ζ) 0 r from
          Real.circleAverage_fun_smul,
      smul_eq_mul, hdiv, hmean]
  have hS₃_analytic : ∀ w : ℂ, ‖w‖ < r →
      Real.circleAverage (fun ζ => starRingEnd ℂ ((ζ + w) / (ζ - w)) * c ζ) 0 r = c 0 := fun w hw => by
    let g : ℂ → ℂ := fun ζ => (((r : ℂ) ^ 2 + ζ * starRingEnd ℂ w) / ((r : ℂ) ^ 2 - ζ * starRingEnd ℂ w)) * c ζ
    have hden_g : ∀ ζ ∈ closedBall (0 : ℂ) r, (r : ℂ) ^ 2 - ζ * starRingEnd ℂ w ≠ 0 := fun ζ hζ h0 => by
      have hzn : ‖ζ‖ ≤ r := mem_closedBall_zero_iff.mp hζ
      have heq : (r : ℂ) ^ 2 = ζ * starRingEnd ℂ w := sub_eq_zero.mp h0
      have hn := congrArg norm heq
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_mul, Complex.norm_conj] at hn
      nlinarith [norm_nonneg ζ, norm_nonneg w]
    have hg_diff : DifferentiableOn ℂ g (ball 0 r) := by
      refine (DifferentiableOn.div (differentiableOn_const _ |>.add (differentiableOn_id.mul (differentiableOn_const _)))
        (differentiableOn_const _ |>.sub (differentiableOn_id.mul (differentiableOn_const _)))
        fun ζ hζ => hden_g ζ (ball_subset_closedBall hζ)).mul hc.differentiableOn
    have hg_cont : ContinuousOn g (closure (ball 0 r)) := by
      have hcl : closure (ball (0 : ℂ) r) = closedBall (0 : ℂ) r := closure_ball 0 hr.ne'
      refine (ContinuousOn.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) fun ζ hζ =>
          hden_g ζ (hcl ▸ hζ)).mul hc.continuousOn
    have hg_dcl : DiffContOnCl ℂ g (ball 0 |r|) := by rw [abs_of_pos hr]; exact ⟨hg_diff, hg_cont⟩
    have hmean_g := hg_dcl.circleAverage
    have hg0 : g 0 = c 0 := by dsimp only [g]; simp [hr.ne']
    have hcongr : Set.EqOn (fun ζ => starRingEnd ℂ ((ζ + w) / (ζ - w)) * c ζ) g (sphere 0 |r|) := by
      intro ζ hζ
      have hzn : ‖ζ‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr] using hζ
      have hzc : ζ * starRingEnd ℂ ζ = (r : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]; norm_cast
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hzn]; exact hr)
      have hcζ : starRingEnd ℂ ζ = (r : ℂ) ^ 2 / ζ := by
        have := hzc; field_simp [hζ0]; linear_combination this
      have hden_z : (r : ℂ) ^ 2 - ζ * starRingEnd ℂ w ≠ 0 :=
        hden_g ζ (by rw [mem_closedBall_zero_iff, hzn])
      dsimp only [g]
      rw [map_div₀, map_add, map_sub, hcζ]
      congr 1
      field_simp [hζ0, hden_z]
    rw [Real.circleAverage_congr_sphere hcongr, hmean_g, hg0]
  have hS₃ : Real.circleAverage S₃ 0 r = c 0 := hS₃_analytic v hvn
  have hS₂ : Real.circleAverage S₂ 0 r = 2 * starRingEnd ℂ (c v) - starRingEnd ℂ (c 0) := by
    have hS₁v : Real.circleAverage (fun ζ => ((ζ + v) / (ζ - v)) * c ζ) 0 r = 2 * c v - c 0 := by
      have hci_scaled : CircleIntegrable (fun ζ => (2 : ℂ) • (((ζ - 0) / (ζ - v)) • c ζ)) 0 r := by
        refine (ContinuousOn.mul continuousOn_const
          (((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_).mul
            hc_sph)).circleIntegrable'
        intro ζ hζ
        exact hzeta_ne v hvn ζ (by simpa [mem_sphere_zero_iff_norm] using hζ)
      have hci2 : CircleIntegrable c 0 r := hc_sph.circleIntegrable'
      have hv_abs : v ∈ ball (0 : ℂ) |r| := by rwa [abs_of_pos hr]
      have hdiv := hc_abs.circleAverage_smul_div hv_abs
      have hcongr : Set.EqOn (fun ζ => ((ζ + v) / (ζ - v)) * c ζ)
          (fun ζ => (2 : ℂ) • (((ζ - 0) / (ζ - v)) • c ζ) - c ζ) (sphere 0 |r|) := by
        intro ζ hζ; have hne := hzeta_ne v hvn ζ hζ; dsimp only [smul_eq_mul]; field_simp [hne]; ring
      rw [Real.circleAverage_congr_sphere hcongr, Real.circleAverage_fun_sub hci_scaled hci2,
        Real.circleAverage_fun_smul, smul_eq_mul, hdiv, hc_abs.circleAverage]
    have hci_v : CircleIntegrable (fun ζ => ((ζ + v) / (ζ - v)) * c ζ) 0 r := by
      refine (ContinuousOn.mul ?_ hc_sph).circleIntegrable'
      refine (continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
      intro ζ hζ; exact hzeta_ne v hvn ζ hζ
    have hcomp := (Complex.conjCLE.toContinuousLinearMap).circleAverage_comp_comm hci_v
    have hfun_eq : ((Complex.conjCLE.toContinuousLinearMap) ∘ fun ζ => ((ζ + v) / (ζ - v)) * c ζ) = S₂ := by
      ext ζ; simp [S₂]
    rw [← hfun_eq, hcomp, hS₁v]
    dsimp only [ContinuousLinearEquiv.coe_coe]
    rw [Complex.conjCLE_apply]
    simp
    left; exact map_ofNat (starRingEnd ℂ) 2
  have hS₄ : Real.circleAverage S₄ 0 r = starRingEnd ℂ (c 0) := by
    have hci_u : CircleIntegrable (fun ζ => starRingEnd ℂ ((ζ + u) / (ζ - u)) * c ζ) 0 r := by
      refine (ContinuousOn.mul ?_ hc_sph).circleIntegrable'
      refine Complex.continuous_conj.continuousOn.comp
        ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_)
        (fun _ _ => Set.mem_univ _)
      intro ζ hζ; exact hzeta_ne u hun ζ hζ
    have hcomp := (Complex.conjCLE.toContinuousLinearMap).circleAverage_comp_comm hci_u
    have hfun_eq : ((Complex.conjCLE.toContinuousLinearMap) ∘
        fun ζ => starRingEnd ℂ ((ζ + u) / (ζ - u)) * c ζ) = S₄ := by
      ext ζ; simp [S₄]
    rw [← hfun_eq, hcomp, hS₃_analytic u hun]
    simp
  have hci₁ : CircleIntegrable S₁ 0 r := by
    refine (ContinuousOn.mul ?_ hc_sph).circleIntegrable'
    refine (continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
    intro ζ hζ; exact hzeta_ne u hun ζ hζ
  have hci₂ : CircleIntegrable S₂ 0 r := by
    refine (ContinuousOn.mul ?_ (Complex.continuous_conj.comp_continuousOn hc_sph)).circleIntegrable'
    refine Complex.continuous_conj.continuousOn.comp
      ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_)
      (fun _ _ => Set.mem_univ _)
    intro ζ hζ; exact hzeta_ne v hvn ζ hζ
  have hci₃ : CircleIntegrable S₃ 0 r := by
    refine (ContinuousOn.mul ?_ hc_sph).circleIntegrable'
    refine Complex.continuous_conj.continuousOn.comp
      ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_)
      (fun _ _ => Set.mem_univ _)
    intro ζ hζ; exact hzeta_ne v hvn ζ hζ
  have hci₄ : CircleIntegrable S₄ 0 r := by
    refine (ContinuousOn.mul ?_ (Complex.continuous_conj.comp_continuousOn hc_sph)).circleIntegrable'
    refine (continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
    intro ζ hζ; exact hzeta_ne u hun ζ hζ
  have hsum_avg : Real.circleAverage (fun ζ => S₁ ζ + S₂ ζ + S₃ ζ + S₄ ζ) 0 r =
      2 * (c u + starRingEnd ℂ (c v)) := by
    have h12 : CircleIntegrable (fun ζ => S₁ ζ + S₂ ζ) 0 r := hci₁.add hci₂
    have h123 : CircleIntegrable (fun ζ => S₁ ζ + S₂ ζ + S₃ ζ) 0 r := h12.add hci₃
    rw [Real.circleAverage_fun_add h123 hci₄, Real.circleAverage_fun_add h12 hci₃,
      Real.circleAverage_fun_add hci₁ hci₂, hS₁, hS₂, hS₃, hS₄]
    ring
  have hcongr_main : Set.EqOn (fun ζ => S₁ ζ + S₂ ζ + S₃ ζ + S₄ ζ)
      (fun ζ => (4 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) •
        ((((c ζ).re : ℝ) : ℂ) / ((ζ - u) * starRingEnd ℂ (ζ - v)))) (sphere 0 |r|) := by
    intro ζ hζ
    have hzn : ‖ζ‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr] using hζ
    have hzc : ζ * starRingEnd ℂ ζ = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]; norm_cast
    have hne_u := hzeta_ne u hun ζ hζ
    have hne_v : starRingEnd ℂ (ζ - v) ≠ 0 := fun h0 => hzeta_ne v hvn ζ hζ (by simpa using congrArg (starRingEnd ℂ) h0)
    have hre_id : c ζ + starRingEnd ℂ (c ζ) = (2 : ℂ) * ((c ζ).re : ℂ) := by
      rw [Complex.add_conj]; push_cast; ring
    dsimp only [S₁, S₂, S₃, S₄, smul_eq_mul]
    calc ((ζ + u) / (ζ - u)) * c ζ + starRingEnd ℂ ((ζ + v) / (ζ - v)) * starRingEnd ℂ (c ζ) +
          starRingEnd ℂ ((ζ + v) / (ζ - v)) * c ζ + ((ζ + u) / (ζ - u)) * starRingEnd ℂ (c ζ)
        = (((ζ + u) / (ζ - u)) + starRingEnd ℂ ((ζ + v) / (ζ - v))) * (c ζ + starRingEnd ℂ (c ζ)) := by ring
      _ = (((ζ + u) / (ζ - u)) + (starRingEnd ℂ ζ + starRingEnd ℂ v) / starRingEnd ℂ (ζ - v)) *
            ((2 : ℂ) * ((c ζ).re : ℂ)) := by rw [map_div₀, map_add, hre_id]
      _ = (4 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) * (((c ζ).re : ℂ) / ((ζ - u) * starRingEnd ℂ (ζ - v))) := by
            field_simp [hne_u, hne_v]
            have hcross : (ζ + u) * starRingEnd ℂ (ζ - v) + (ζ - u) * (starRingEnd ℂ ζ + starRingEnd ℂ v) =
                2 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v) := by
              rw [map_sub]
              calc (ζ + u) * (starRingEnd ℂ ζ - starRingEnd ℂ v) + (ζ - u) * (starRingEnd ℂ ζ + starRingEnd ℂ v)
                  = 2 * (ζ * starRingEnd ℂ ζ) - 2 * (u * starRingEnd ℂ v) := by ring
                _ = 2 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v) := by rw [hzc]; ring
            calc ((ζ + u) * starRingEnd ℂ (ζ - v) + (ζ - u) * (starRingEnd ℂ ζ + starRingEnd ℂ v)) *
                  2 * ((c ζ).re : ℂ)
                = (2 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) * 2 * ((c ζ).re : ℂ) := by rw [hcross]
              _ = _ := by ring
  rw [Real.circleAverage_congr_sphere hcongr_main, Real.circleAverage_fun_smul, smul_eq_mul] at hsum_avg
  have havg_div : 2 * Real.circleAverage (fun ζ => (((c ζ).re : ℝ) : ℂ) / ((ζ - u) * starRingEnd ℂ (ζ - v))) 0 r =
      (c u + starRingEnd ℂ (c v)) / ((r : ℂ) ^ 2 - u * starRingEnd ℂ v) := by
    have h4 : (2 : ℂ) * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v) ≠ 0 := mul_ne_zero two_ne_zero hden_ne
    apply mul_left_cancel₀ h4
    calc (2 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) *
          (2 * Real.circleAverage (fun ζ => (((c ζ).re : ℝ) : ℂ) / ((ζ - u) * starRingEnd ℂ (ζ - v))) 0 r)
        = (4 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) *
            Real.circleAverage (fun ζ => (((c ζ).re : ℝ) : ℂ) / ((ζ - u) * starRingEnd ℂ (ζ - v))) 0 r := by ring
      _ = 2 * (c u + starRingEnd ℂ (c v)) := hsum_avg
      _ = (2 * ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) *
            ((c u + starRingEnd ℂ (c v)) / ((r : ℂ) ^ 2 - u * starRingEnd ℂ v)) := by
          field_simp [hden_ne]
  exact havg_div.symm

/-- **Caratheodory-Pick Positivity Equivalence (`GRH23` Section 2):**
    An analytic function `c` on the unit disk `ball 0 1` satisfies `0 ≤ (c u).re` everywhere
    if and only if its Caratheodory-Pick kernel `caratheodoryPickKernel c` is Hermitian positive
    semidefinite on every finite node set inside `ball 0 1`. -/
theorem caratheodoryPick_iff_nonneg_realPart {c : ℂ → ℂ} (hc : AnalyticOnNhd ℂ c (ball 0 1)) :
    (∀ u ∈ ball (0 : ℂ) 1, 0 ≤ (c u).re) ↔
      IsKernelHermitianPSD (caratheodoryPickKernel c) (ball 0 1) := by
  constructor
  · intro hre n nodes hnodes w
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let i₀ : Fin n := ⟨0, hn⟩
      set r₀ : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i => ‖nodes i‖)
      have hr₀_nn : 0 ≤ r₀ := (norm_nonneg (nodes i₀)).trans
        (Finset.le_sup' (fun i => ‖nodes i‖) (Finset.mem_univ i₀))
      have hr₀_lt : r₀ < 1 := (Finset.sup'_lt_iff _).mpr fun i _ => mem_ball_zero_iff.mp (hnodes i)
      have hnodes_le : ∀ i, ‖nodes i‖ ≤ r₀ := fun i => Finset.le_sup' (fun j => ‖nodes j‖) (Finset.mem_univ i)
      let r_seq : ℕ → ℝ := fun k => 1 - (1 - r₀) / ((k + 2 : ℕ) : ℝ)
      have hr_in : ∀ k : ℕ, r₀ < r_seq k ∧ r_seq k < 1 ∧ 0 < r_seq k := fun k => by
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
        have hpos : 0 < (1 - r₀) / ((k + 2 : ℕ) : ℝ) := div_pos (by linarith) (by linarith)
        have hlt : (1 - r₀) / ((k + 2 : ℕ) : ℝ) < 1 - r₀ := div_lt_self (by linarith) (by linarith)
        dsimp only [r_seq]; constructor <;> [linarith; constructor <;> linarith]
      have hquad_nn : ∀ k : ℕ, 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (w i) * ((c (nodes i) + starRingEnd ℂ (c (nodes j))) /
            ((r_seq k : ℂ) ^ 2 - nodes i * starRingEnd ℂ (nodes j))) * w j).re := by
        intro k
        obtain ⟨hr_gt, hr_lt, hr_pos⟩ := hr_in k
        have hc_dcl : DiffContOnCl ℂ c (ball 0 (r_seq k)) := by
          refine ⟨(hc.mono (ball_subset_ball hr_lt.le)).differentiableOn, ?_⟩
          rw [closure_ball 0 hr_pos.ne']
          exact (hc.mono (closedBall_subset_ball hr_lt)).continuousOn
        have hnode_mem : ∀ i, nodes i ∈ ball (0 : ℂ) (r_seq k) := fun i =>
          mem_ball_zero_iff.mpr ((hnodes_le i).trans_lt hr_gt)
        have hzeta_ne : ∀ i : Fin n, ∀ ζ ∈ sphere (0 : ℂ) |(r_seq k)|, ζ - nodes i ≠ 0 := fun i ζ hζ h0 => by
          rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hζ
          have : ζ = nodes i := sub_eq_zero.mp h0
          linarith [this ▸ hnodes_le i]
        have hc_sph : ContinuousOn c (sphere (0 : ℂ) |r_seq k|) := by
          rw [abs_of_pos hr_pos]
          exact hc_dcl.continuousOn.mono (sphere_subset_closedBall.trans (by rw [closure_ball 0 hr_pos.ne']))
        have hci_pair : ∀ i j : Fin n, CircleIntegrable
            (fun ζ => (((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j))) 0 (r_seq k) := by
          intro i j
          refine (ContinuousOn.div (Complex.continuous_ofReal.comp_continuousOn
            (Complex.continuous_re.comp_continuousOn hc_sph)) ?_ ?_).circleIntegrable'
          · exact (continuousOn_id.sub continuousOn_const).mul
              (Complex.continuous_conj.comp_continuousOn (continuousOn_id.sub continuousOn_const))
          · intro ζ hζ
            refine mul_ne_zero (hzeta_ne i ζ (by simpa [mem_sphere_zero_iff_norm] using hζ))
              (fun h0 => hzeta_ne j ζ (by simpa [mem_sphere_zero_iff_norm] using hζ) ?_)
            simpa using congrArg (starRingEnd ℂ) h0
        have hci_scaled : ∀ i j : Fin n, CircleIntegrable
            (fun ζ => (2 * starRingEnd ℂ (w i) * w j) •
              ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k) := by
          intro i j
          refine (ContinuousOn.mul continuousOn_const (ContinuousOn.div
            (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hc_sph))
            ((continuousOn_id.sub continuousOn_const).mul
              (Complex.continuous_conj.comp_continuousOn (continuousOn_id.sub continuousOn_const))) ?_)).circleIntegrable'
          intro ζ hζ
          refine mul_ne_zero (hzeta_ne i ζ (by simpa [mem_sphere_zero_iff_norm] using hζ))
            (fun h0 => hzeta_ne j ζ (by simpa [mem_sphere_zero_iff_norm] using hζ) ?_)
          simpa using congrArg (starRingEnd ℂ) h0
        have hci_inner : ∀ i : Fin n, CircleIntegrable
            (fun ζ => ∑ j : Fin n, (2 * starRingEnd ℂ (w i) * w j) •
              ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k) :=
          fun i => CircleIntegrable.fun_sum Finset.univ fun j _ => hci_scaled i j
        have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ (w i) * ((c (nodes i) + starRingEnd ℂ (c (nodes j))) /
              ((r_seq k : ℂ) ^ 2 - nodes i * starRingEnd ℂ (nodes j))) * w j) =
            Real.circleAverage (fun ζ => ∑ i : Fin n, ∑ j : Fin n,
              (2 * starRingEnd ℂ (w i) * w j) •
                ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k) := by
          have hij : ∀ i j : Fin n,
              starRingEnd ℂ (w i) * ((c (nodes i) + starRingEnd ℂ (c (nodes j))) /
                ((r_seq k : ℂ) ^ 2 - nodes i * starRingEnd ℂ (nodes j))) * w j =
              Real.circleAverage (fun ζ => (2 * starRingEnd ℂ (w i) * w j) •
                ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k) := fun i j => by
            rw [herglotz_kernel_circleAverage_id hr_pos hc_dcl (hnode_mem i) (hnode_mem j),
              Real.circleAverage_fun_smul]
            simp only [smul_eq_mul]; ring
          simp_rw [hij]
          have hsum_j : ∀ i : Fin n,
              (∑ j : Fin n, Real.circleAverage (fun ζ => (2 * starRingEnd ℂ (w i) * w j) •
                ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k)) =
              Real.circleAverage (fun ζ => ∑ j : Fin n, (2 * starRingEnd ℂ (w i) * w j) •
                ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k) := fun i =>
            (Real.circleAverage_fun_sum (fun j _ => hci_scaled i j)).symm
          simp_rw [hsum_j]
          exact (Real.circleAverage_fun_sum (fun i _ => hci_inner i)).symm
        have hcongr_inner : Real.circleAverage (fun ζ => ∑ i : Fin n, ∑ j : Fin n,
            (2 * starRingEnd ℂ (w i) * w j) •
              ((((c ζ).re : ℝ) : ℂ) / ((ζ - nodes i) * starRingEnd ℂ (ζ - nodes j)))) 0 (r_seq k) =
            Real.circleAverage (fun ζ => ((2 * (c ζ).re *
              ‖∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)‖ ^ 2 : ℝ) : ℂ)) 0 (r_seq k) := by
          refine Real.circleAverage_congr_sphere fun ζ _ => ?_
          simp only [smul_eq_mul]
          have hfactor_c : ((‖∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)‖ ^ 2 : ℝ) : ℂ) =
              (∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)) *
                (∑ j : Fin n, w j / starRingEnd ℂ (ζ - nodes j)) := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
            congr 1
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, hfactor_c, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [div_eq_mul_inv, mul_inv]; ring
        have hci_real : CircleIntegrable
            (fun ζ => ((2 * (c ζ).re * ‖∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)‖ ^ 2 : ℝ) : ℂ))
            0 (r_seq k) := by
          refine (Complex.continuous_ofReal.comp_continuousOn ?_).circleIntegrable'
          have hre_c : ContinuousOn (fun ζ => (c ζ).re) (sphere (0 : ℂ) |r_seq k|) :=
            Complex.continuous_re.comp_continuousOn hc_sph
          have hsum_c : ContinuousOn (fun ζ => ∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i))
              (sphere (0 : ℂ) |r_seq k|) :=
            continuousOn_finsetSum Finset.univ fun i _ =>
              continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun ζ hζ => by
                exact hzeta_ne i ζ hζ
          exact ((continuousOn_const.mul hre_c).mul ((continuous_norm.pow 2).comp_continuousOn hsum_c))
        rw [hsum_eq, hcongr_inner]
        have hre_comm := (Complex.reCLM.circleAverage_comp_comm hci_real).symm
        change (Real.circleAverage (fun ζ => ((2 * (c ζ).re *
            ‖∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)‖ ^ 2 : ℝ) : ℂ)) 0 (r_seq k)).re ≥ 0
        rw [show (Real.circleAverage (fun ζ => ((2 * (c ζ).re *
            ‖∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)‖ ^ 2 : ℝ) : ℂ)) 0 (r_seq k)).re =
            Complex.reCLM (Real.circleAverage (fun ζ => ((2 * (c ζ).re *
            ‖∑ i : Fin n, starRingEnd ℂ (w i) / (ζ - nodes i)‖ ^ 2 : ℝ) : ℂ)) 0 (r_seq k)) from rfl, hre_comm]
        exact Real.circleAverage_nonneg_of_nonneg fun ζ hζ => by
          have hzn : ζ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hζ; linarith
          dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re]
          exact mul_nonneg (mul_nonneg (by norm_num) (hre ζ hzn)) (sq_nonneg _)
      have htend_r : Tendsto r_seq atTop (𝓝 1) := by
        have hdiv0 : Tendsto (fun k : ℕ => (1 - r₀) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa [r_seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
      have htend_sum : Tendsto (fun k : ℕ => (∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (w i) * ((c (nodes i) + starRingEnd ℂ (c (nodes j))) /
            ((r_seq k : ℂ) ^ 2 - nodes i * starRingEnd ℂ (nodes j))) * w j).re) atTop
          (𝓝 (∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ (w i) * caratheodoryPickKernel c (nodes i) (nodes j) * w j).re) := by
        refine (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ => ?_)
        have hden1 : (1 : ℂ) - nodes i * starRingEnd ℂ (nodes j) ≠ 0 := fun h0 => by
          have heq : (1 : ℂ) = nodes i * starRingEnd ℂ (nodes j) := sub_eq_zero.mp h0
          have hn := congrArg norm heq
          rw [norm_one, norm_mul, Complex.norm_conj] at hn
          have hi := mem_ball_zero_iff.mp (hnodes i)
          have hj := mem_ball_zero_iff.mp (hnodes j)
          nlinarith [norm_nonneg (nodes i), norm_nonneg (nodes j)]
        have ht_num : Tendsto (fun k : ℕ => ((r_seq k : ℂ) ^ 2 - nodes i * starRingEnd ℂ (nodes j))) atTop
            (𝓝 (1 - nodes i * starRingEnd ℂ (nodes j))) := by
          have ht1 := ((Complex.continuous_ofReal.tendsto 1).comp htend_r).pow 2
          simpa using ht1.sub tendsto_const_nhds
        exact (tendsto_const_nhds.mul (tendsto_const_nhds.div ht_num hden1)).mul tendsto_const_nhds
      exact ge_of_tendsto htend_sum (Eventually.of_forall hquad_nn)
  · intro hpsd u hu
    have h1 := hpsd 1 (fun _ => u) (fun _ => hu) (fun _ => 1)
    simp only [Fin.sum_univ_one, map_one, one_mul, mul_one] at h1
    unfold caratheodoryPickKernel at h1
    have hnsq_lt : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]
    have hre_id : (c u + starRingEnd ℂ (c u)) / (1 - u * starRingEnd ℂ u) =
        (((2 * (c u).re / (1 - Complex.normSq u) : ℝ) : ℂ)) := by
      rw [Complex.add_conj, Complex.mul_conj]; push_cast; ring
    rw [hre_id, Complex.ofReal_re] at h1
    nlinarith [div_nonneg_iff.mp h1 |>.resolve_right (fun h => by linarith)]

-- ============================================================================
-- SECTION 3: SCHUR-PICK-NEVANLINNA EQUIVALENCE & PICK POLE REFUTATION
-- ============================================================================

/-- **Schur-Pick-Nevanlinna Positivity Equivalence (`GRH23` Section 2):**
    An analytic function `s` on `ball 0 1` maps `ball 0 1` into `closedBall 0 1` (`‖s u‖ ≤ 1`)
    if and only if `schurPickKernel s` is Hermitian positive semidefinite on `ball 0 1`. -/
theorem schurPick_iff_mapsTo_unitBall {s : ℂ → ℂ} (hs : AnalyticOnNhd ℂ s (ball 0 1)) :
    (∀ u ∈ ball (0 : ℂ) 1, ‖s u‖ ≤ 1) ↔
      IsKernelHermitianPSD (schurPickKernel s) (ball 0 1) := by
  constructor
  · intro hbd n nodes hnodes w
    by_cases hmax : ∃ u₀ ∈ ball (0 : ℂ) 1, ‖s u₀‖ = 1
    · obtain ⟨u₀, hu₀, hnorm1⟩ := hmax
      have hmax_on : IsMaxOn (norm ∘ s) (ball (0 : ℂ) 1) u₀ := fun u hu => by
        dsimp only [Function.comp_apply]; rw [hnorm1]; exact hbd u hu
      have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball 0 1).isPreconnected isOpen_ball hs.differentiableOn hu₀ hmax_on
      have hker0 : ∀ i j : Fin n, schurPickKernel s (nodes i) (nodes j) = 0 := fun i j => by
        unfold schurPickKernel
        have hi : s (nodes i) = s u₀ := hconst (hnodes i)
        have hj : s (nodes j) = s u₀ := hconst (hnodes j)
        rw [hi, hj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow, Complex.ofReal_one,
          sub_self, zero_div]
      simp [hker0]
    · push Not at hmax
      have hlt1 : ∀ u ∈ ball (0 : ℂ) 1, ‖s u‖ < 1 := fun u hu => lt_of_le_of_ne (hbd u hu) (hmax u hu)
      have hne1 : ∀ u ∈ ball (0 : ℂ) 1, 1 - s u ≠ 0 := fun u hu h0 => by
        have := sub_eq_zero.mp h0; linarith [hlt1 u hu, show ‖s u‖ = 1 by rw [← this, norm_one]]
      let c : ℂ → ℂ := fun u => (1 + s u) / (1 - s u)
      have hc_an : AnalyticOnNhd ℂ c (ball 0 1) :=
        (analyticOnNhd_const.add hs).div (analyticOnNhd_const.sub hs) hne1
      have hc_re : ∀ u ∈ ball (0 : ℂ) 1, 0 ≤ (c u).re := fun u hu => by
        dsimp only [c]
        have hsq : ((1 + s u) / (1 - s u)).re = (1 - Complex.normSq (s u)) / Complex.normSq (1 - s u) := by
          have hc_ne : starRingEnd ℂ (1 - s u) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (hne1 u hu)
          have hdiv : (1 + s u) / (1 - s u) =
              ((1 + s u) * starRingEnd ℂ (1 - s u)) / (Complex.normSq (1 - s u) : ℂ) := by
            calc (1 + s u) / (1 - s u)
                = ((1 + s u) * starRingEnd ℂ (1 - s u)) / ((1 - s u) * starRingEnd ℂ (1 - s u)) :=
                  (mul_div_mul_right _ _ hc_ne).symm
              _ = ((1 + s u) * starRingEnd ℂ (1 - s u)) / (Complex.normSq (1 - s u) : ℂ) := by
                  rw [Complex.mul_conj]
          have hre_num : ((1 + s u) * starRingEnd ℂ (1 - s u)).re = 1 - Complex.normSq (s u) := by
            simp [Complex.mul_re, Complex.normSq_apply]; ring
          rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, hre_num]; ring
        rw [hsq]
        exact div_nonneg (by rw [Complex.normSq_eq_norm_sq]; nlinarith [hlt1 u hu, norm_nonneg (s u)])
          (Complex.normSq_nonneg _)
      have hpsd_c := (caratheodoryPick_iff_nonneg_realPart hc_an).mp hc_re n nodes hnodes
        (fun i => starRingEnd ℂ (1 - s (nodes i)) * w i)
      have hid_eq : (∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ (starRingEnd ℂ (1 - s (nodes i)) * w i) *
            caratheodoryPickKernel c (nodes i) (nodes j) *
            (starRingEnd ℂ (1 - s (nodes j)) * w j)) =
          2 * ∑ i : Fin n, ∑ j : Fin n,
            starRingEnd ℂ (w i) * schurPickKernel s (nodes i) (nodes j) * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hker_rel : (1 - s (nodes i)) * starRingEnd ℂ (1 - s (nodes j)) *
            caratheodoryPickKernel c (nodes i) (nodes j) =
            2 * schurPickKernel s (nodes i) (nodes j) := by
          unfold caratheodoryPickKernel schurPickKernel c
          rw [map_div₀, map_add, map_sub, map_one]
          have h1 := hne1 (nodes i) (hnodes i)
          have h2 : 1 - starRingEnd ℂ (s (nodes j)) ≠ 0 := by
            simpa [map_sub, map_one] using (map_ne_zero (starRingEnd ℂ)).mpr (hne1 (nodes j) (hnodes j))
          have h3 : (1 : ℂ) - nodes i * starRingEnd ℂ (nodes j) ≠ 0 := fun h0 => by
            have hn := congrArg norm (sub_eq_zero.mp h0)
            rw [norm_one, norm_mul, Complex.norm_conj] at hn
            nlinarith [mem_ball_zero_iff.mp (hnodes i), mem_ball_zero_iff.mp (hnodes j),
              norm_nonneg (nodes i), norm_nonneg (nodes j)]
          field_simp [h1, h2, h3]; ring
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        calc (1 - s (nodes i)) * starRingEnd ℂ (w i) *
              caratheodoryPickKernel c (nodes i) (nodes j) *
              (starRingEnd ℂ (1 - s (nodes j)) * w j)
            = starRingEnd ℂ (w i) * ((1 - s (nodes i)) * starRingEnd ℂ (1 - s (nodes j)) *
                caratheodoryPickKernel c (nodes i) (nodes j)) * w j := by ring
          _ = 2 * (starRingEnd ℂ (w i) * schurPickKernel s (nodes i) (nodes j) * w j) := by
              rw [hker_rel]; ring
      rw [hid_eq, Complex.mul_re, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
        zero_mul, sub_zero] at hpsd_c
      linarith
  · intro hpsd u hu
    have h1 := hpsd 1 (fun _ => u) (fun _ => hu) (fun _ => 1)
    simp only [Fin.sum_univ_one, map_one, one_mul, mul_one] at h1
    unfold schurPickKernel at h1
    have hnsq_lt : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]
    have hre_id : (1 - s u * starRingEnd ℂ (s u)) / (1 - u * starRingEnd ℂ u) =
        (((1 - Complex.normSq (s u)) / (1 - Complex.normSq u) : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.mul_conj]; push_cast; ring
    rw [hre_id, Complex.ofReal_re] at h1
    have hs_nsq : Complex.normSq (s u) ≤ 1 := by
      have : 0 ≤ 1 - Complex.normSq (s u) := by
        nlinarith [div_nonneg_iff.mp h1 |>.resolve_right (fun h => by linarith)]
      linarith
    rw [Complex.normSq_eq_norm_sq] at hs_nsq
    nlinarith [norm_nonneg (s u)]

/-- **Countercase-Proves-Forward-Case (Off-Line Pole / Diagonal Refutation of Pick PSD):**
    1. A single interior violation `1 < ‖s u₀‖` forces a strictly negative diagonal Pick entry
       `(schurPickKernel s u₀ u₀).re < 0`, immediately falsifying `IsKernelHermitianPSD (schurPickKernel s)`;
    2. A single interior `(c u₀).re < 0` forces `(caratheodoryPickKernel c u₀ u₀).re < 0`,
       immediately falsifying `IsKernelHermitianPSD (caratheodoryPickKernel c)`. -/
theorem pick_pole_and_diagonal_refute_psd :
    (∀ (s : ℂ → ℂ) {u₀ : ℂ}, u₀ ∈ ball (0 : ℂ) 1 → 1 < ‖s u₀‖ →
      (schurPickKernel s u₀ u₀).re = (1 - ‖s u₀‖ ^ 2) / (1 - ‖u₀‖ ^ 2) ∧
      (schurPickKernel s u₀ u₀).re < 0 ∧
      ¬ IsKernelHermitianPSD (schurPickKernel s) (ball 0 1)) ∧
    (∀ (c : ℂ → ℂ) {u₀ : ℂ}, u₀ ∈ ball (0 : ℂ) 1 → (c u₀).re < 0 →
      (caratheodoryPickKernel c u₀ u₀).re = 2 * (c u₀).re / (1 - ‖u₀‖ ^ 2) ∧
      (caratheodoryPickKernel c u₀ u₀).re < 0 ∧
      ¬ IsKernelHermitianPSD (caratheodoryPickKernel c) (ball 0 1)) := by
  refine ⟨fun s {u₀} hu hs1 => ?_, fun c {u₀} hu hc0 => ?_⟩
  · have hu_lt : ‖u₀‖ < 1 := mem_ball_zero_iff.mp hu
    have hden_pos : 0 < 1 - ‖u₀‖ ^ 2 := by nlinarith [norm_nonneg u₀]
    have hnum_neg : 1 - ‖s u₀‖ ^ 2 < 0 := by nlinarith
    have hre : (schurPickKernel s u₀ u₀).re = (1 - ‖s u₀‖ ^ 2) / (1 - ‖u₀‖ ^ 2) := by
      unfold schurPickKernel
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      norm_cast
    have hneg : (schurPickKernel s u₀ u₀).re < 0 := hre ▸ div_neg_of_neg_of_pos hnum_neg hden_pos
    refine ⟨hre, hneg, fun hpsd => ?_⟩
    have h1 := hpsd 1 (fun _ => u₀) (fun _ => hu) (fun _ => 1)
    simp only [Fin.sum_univ_one, map_one, one_mul, mul_one] at h1
    linarith
  · have hu_lt : ‖u₀‖ < 1 := mem_ball_zero_iff.mp hu
    have hden_pos : 0 < 1 - ‖u₀‖ ^ 2 := by nlinarith [norm_nonneg u₀]
    have hre : (caratheodoryPickKernel c u₀ u₀).re = 2 * (c u₀).re / (1 - ‖u₀‖ ^ 2) := by
      unfold caratheodoryPickKernel
      rw [Complex.add_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hneg : (caratheodoryPickKernel c u₀ u₀).re < 0 := hre ▸ div_neg_of_neg_of_pos (by linarith) hden_pos
    refine ⟨hre, hneg, fun hpsd => ?_⟩
    have h1 := hpsd 1 (fun _ => u₀) (fun _ => hu) (fun _ => 1)
    simp only [Fin.sum_univ_one, map_one, one_mul, mul_one] at h1
    linarith

end

#print axioms caratheodoryPick_iff_nonneg_realPart
#print axioms schurPick_iff_mapsTo_unitBall
#print axioms pick_pole_and_diagonal_refute_psd

end ExactFlickerTheorem.RiemannHypothesis.Research.PickNevanlinnaAndCaratheodoryBridge
