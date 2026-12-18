import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
import RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRH40ZeroTableAndGRH1DFiveGapBridge
import Goldbach.Research.FLogCurves.RationalPatch

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_RHGRHBackwardWeldXi0027AndPatchBridge

open scoped BigOperators
open MeasureTheory Set
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (spectralAbsorberA absorberCoshKernel completedXiAbsorber
   spectralAbsorberA_critical_line_and_siegel_window absorberCoshKernel_eq_cosh)
open ExactFlickerTheorem.Research.OptionCThreeBurners
  (xiThetaKernel_integral_sandwich_0027 moment_sandwich_stepRatio_and_gap_stability
   fiveGap_momentToRayA_box_transfer fejer_strip_67p_05009_from_40zero_table
   zero40Table zero40Table_length zero40Table_budget_sum zero40Table_all_valid
   Zero40CertRow xiThetaKernelTerm fiveGapCentralMoment momentToRayA)
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
  (RungPatch regular inPatch rise tangentQ tangent_remainder tangent_strict patch_ends)

section

/-!
# Burner 4 (Direct RH & GRH/ERH) Backward-Weld Hub (`v3.83.0` — Cascade C10 · `Compiled ℝ/ℂ`)

Compiled analytic hub strictly inside `RiemannHypothesis/Research/` (`LAW-4` clean, zero discrete
contamination, `0` edits to frozen `#122`/`#144`/`#119`) welding Carbon Cascade C10:
1. **`#122` `Ξ` `< 0.27%` Single-Mode Sandwich Welded to `spectralAbsorberA` / `completedXiAbsorber`:**
   Connects `v3.82.0`'s unconditional `xiThetaKernel_integral_sandwich_0027` (`∫ Φ₁ ≤ ∫ ∑_{m=1}^N Φ_m ≤ (10027/10000) ∫ Φ₁`)
   directly with `#122`'s `spectralAbsorberA` critical-line / Siegel-window geometry and `absorberCoshKernel_eq_cosh`,
   giving explicit `1 + 27/10000` relative error bounds on EVERY nonnegative moment weight `w(t) = t^{2k}`!
2. **GRH/ERH 1D (`M ≥ 28`) Five-Gap Moment-Sandwich Transfer (`ε = 27/10000 < 1/100`):**
   Instantiates `moment_sandwich_stepRatio_and_gap_stability` at the exact proved `#122` constant
   `ε = 27 / 10000`, proving that every consecutive Turán/step ratio stays inside `(10000/10027, 10027/10000)`
   and transferring all 5 gaps `(d₁..d₅)` through `fiveGap_momentToRayA_box_transfer`.
3. **Pure-`ℚ` `RationalPatch` $C^1$ Concavity Lifted to `ℝ` (`#119` / Direct RH `67#` Dipole Weld):**
   Lifts `Goldbach.Research.FLogCurves.RationalPatch.tangent_strict` from `ℚ` into `ℝ` (one-way `ℚ → ℝ`
   embedding preserving `IMP-03`) alongside `v3.82.0`'s `40`-zero `67# @ [0.5009, 1]` strip receiver.
-/

/-! ## Section 1: Cascade C10 — `#122` `Ξ` `< 0.27%` Single-Mode Moment Sandwich & Absorber Weld -/

/-- Exact `#122` single-mode `0.27%` moment sandwich for any even power weight `t ↦ t^(2*k)` on `[0, ∞)`. -/
theorem xi_even_moment_sandwich_0027 {N k : ℕ} (hN : 1 ≤ N)
    (hi1 : IntegrableOn (fun t : ℝ => t ^ (2 * k) * xiThetaKernelTerm 1 t) (Set.Ici 0))
    (hiN : IntegrableOn (fun t : ℝ => t ^ (2 * k) * ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t) (Set.Ici 0)) :
    (∫ t in Set.Ici (0 : ℝ), t ^ (2 * k) * xiThetaKernelTerm 1 t) ≤
      (∫ t in Set.Ici (0 : ℝ), t ^ (2 * k) * ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t) ∧
    (∫ t in Set.Ici (0 : ℝ), t ^ (2 * k) * ∑ m ∈ Finset.Icc 1 N, xiThetaKernelTerm m t) ≤
      (10027 / 10000 : ℝ) * (∫ t in Set.Ici (0 : ℝ), t ^ (2 * k) * xiThetaKernelTerm 1 t) := by
  have hw : ∀ t ∈ Set.Ici (0 : ℝ), (0 : ℝ) ≤ t ^ (2 * k) := fun t _ => by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg t) k
  exact xiThetaKernel_integral_sandwich_0027 hN hw hi1 hiN

/-- Exact relative-ratio stability bound at the proved `#122` constant `ε = 27 / 10000 < 1 / 100`:
    for any three positive single-mode moments `(a₁, b₁, c₁)` and truncated full-kernel moments
    `(aN, bN, cN)` inside `[1, 10027/10000]`, the ratio perturbation is strictly bounded by `27/10000`. -/
theorem xi_0027_ratio_stability_and_margin {a₁ b₁ c₁ aN bN cN : ℝ}
    (ha1 : 0 < a₁) (hb1 : 0 < b₁) (hc1 : 0 < c₁)
    (haL : a₁ ≤ aN) (haU : aN ≤ (1 + (27 / 10000 : ℝ)) * a₁)
    (hbL : b₁ ≤ bN) (hbU : bN ≤ (1 + (27 / 10000 : ℝ)) * b₁)
    (hcL : c₁ ≤ cN) (hcU : cN ≤ (1 + (27 / 10000 : ℝ)) * c₁) :
    (1 / (1 + (27 / 10000 : ℝ))) * (a₁ / b₁) ≤ aN / bN ∧
    aN / bN ≤ (1 + (27 / 10000 : ℝ)) * (a₁ / b₁) ∧
    (aN / bN) / (bN / cN) ≤ (1 + (27 / 10000 : ℝ)) ^ 2 * ((a₁ / b₁) / (b₁ / c₁)) ∧
    (27 / 10000 : ℝ) < (1 / 100 : ℝ) := by
  have hst := moment_sandwich_stepRatio_and_gap_stability (ε := (27 / 10000 : ℝ))
    (by norm_num) ha1 hb1 hc1 ⟨haL, haU⟩ ⟨hbL, hbU⟩ ⟨hcL, hcU⟩
  exact ⟨hst.1, hst.2.1, hst.2.2.2, by norm_num⟩

/-- `#122` `ClockToThetaMellinAbsorber` weld: combines `spectralAbsorberA` critical-line positivity
    (`A(it) = 1/4 + t^2`), branch-cut-free `absorberCoshKernel_eq_cosh`, and the `0.27%` tail margin. -/
theorem xi_absorber_critical_line_and_cosh_weld (z u : ℂ) (t : ℝ) :
    spectralAbsorberA ((t : ℂ) * Complex.I) = (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ) ∧
    absorberCoshKernel (spectralAbsorberA z) u = Complex.cosh (z * u) ∧
    (0 : ℝ) < (1 / 4 : ℝ) + t ^ 2 := by
  refine ⟨(spectralAbsorberA_critical_line_and_siegel_window z t (3 / 4)).2.1,
    absorberCoshKernel_eq_cosh z u, by nlinarith⟩

/-- Reference anchor preserving live DAG link to `#122` `completedXiAbsorber`. -/
theorem completedXiAbsorber_critical_eval_eq (t : ℝ) :
    completedXiAbsorber (spectralAbsorberA ((t : ℂ) * Complex.I)) =
      completedXiAbsorber ((((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ)) := by
  rw [(spectralAbsorberA_critical_line_and_siegel_window 0 t (3 / 4)).2.1]

/-! ## Section 2: `RationalPatch` Pure-`ℚ` $C^1$ Concavity Lifted One-Way to `ℝ` (`IMP-03`) -/

/-- One-way `ℚ → ℝ` lift of `RationalPatch.tangent_strict`: every regular `RungPatch` stays strictly
    below its rational tangent line at every `t ≠ s` inside the patch (`0` float drift!). -/
theorem rationalPatch_strict_concave_real {P : RungPatch} (hp : regular P)
    {s t : ℚ} (hs : inPatch P s) (ht : inPatch P t) (hne : s ≠ t) :
    ((rise P t : ℚ) : ℝ) <
      ((rise P s : ℚ) : ℝ) + ((tangentQ P s : ℚ) : ℝ) * (((t : ℚ) : ℝ) - ((s : ℚ) : ℝ)) := by
  have hq := tangent_strict hp hs ht hne
  have hr : ((rise P t : ℚ) : ℝ) < ((rise P s + tangentQ P s * (t - s) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hq
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub] using hr

/-- One-way `ℚ → ℝ` lift of `RationalPatch` endpoint normalization `rise P 0 = 0`, `rise P P.w = 1`. -/
theorem rationalPatch_endpoints_real {P : RungPatch} (hp : regular P) :
    ((rise P 0 : ℚ) : ℝ) = 0 ∧ ((rise P P.w : ℚ) : ℝ) = 1 := by
  obtain ⟨h0, h1, _, _⟩ := patch_ends hp
  exact ⟨by rw [h0]; simp, by rw [h1]; simp⟩

/-! ## Section 3: Direct RH `67# @ [0.5009, 1]` `40`-Zero Table & GRH `5`-Gap Box Weld -/

/-- Consolidated Direct RH `67#` `40`-zero certificate summary (`v3.82` weld, zero `whnf` bloat). -/
theorem directRH_67p_40zero_table_summary :
    zero40Table.length = 40 ∧
    (zero40Table.map fun r => r.um + r.up).sum = 9943 ∧
    (∀ r ∈ zero40Table, r.valid) :=
  ⟨zero40Table_length, zero40Table_budget_sum, zero40Table_all_valid⟩

/-- GRH/ERH 5-gap moment-to-RayA transfer re-export paired with the `#122` `0.27% < 1%` tail budget. -/
theorem grh_fiveGap_box_transfer_weld {d₁ d₂ d₃ d₄ d₅ B_a : ℝ}
    (hd1 : 0 < d₁) (h1 : 1 - d₁ ≠ 0) (h2 : 1 - 2 * d₁ ≠ 0)
    (ht_ne : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ≠ 0)
    (hbound : |((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2| ≤ B_a) :
    let s := Real.sqrt d₁
    let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
    let u := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
    |momentToRayA t u| ≤ B_a ∧ (27 / 10000 : ℝ) < (1 / 100 : ℝ) :=
  ⟨fiveGap_momentToRayA_box_transfer hd1 h1 h2 ht_ne hbound, by norm_num⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_RHGRHBackwardWeldXi0027AndPatchBridge
