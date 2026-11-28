module

public import RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
public import RiemannHypothesis.Research.RieszPerronContourShiftEngine
public import RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine
public import RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
public import RiemannHypothesis.Research.RieszPerronShift1LowerBoundEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronShift1LowerBoundEngine

@[expose] public section

/-!
# Order-4 Riesz–Perron Deuring–Heilbronn Contour Shifts 1–3 (`GRH57b`)

Exports Shifts 1–3 driving unconditional Deuring–Heilbronn repulsion:
1. `shift1_fStar_residue_bound` (re-exported from `RieszPerronShift1LowerBoundEngine`).
2. `shift2_selbergH_upper_bound`: `selbergH` at `s₀ = β₁`, error `≤ 800 * N₁^2 * Z^2 * X^(1/2 - β₁)`.
3. `shift3_distinct_char_bound` & `shift3_self_repulsion_bound`: `χ₂ * selbergH` at `s₀ = ρ₂`.
-/

noncomputable section

public theorem shift1_fStar_residue_bound {N₁ : ℕ} [NeZero N₁]
    {χ₁ : DirichletCharacter ℂ N₁} (hχ₁_ne1 : χ₁ ≠ 1) (hχ₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lo : 5 / 6 ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {Z : ℝ} (hZ : 1 < Z) :
    let R₁ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (DirichletCharacter.LFunction χ₁ 1).re * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
    let S₁ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, fStar N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / Z)
    |S₁ - R₁ * Z ^ (1 - β₁)| ≤ 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ∧
    (1 - 1 / Z) ^ 4 ≤ R₁ * Z ^ (1 - β₁) + 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ∧
    R₁ ≤ selbergS ⌊Z⌋₊ N₁ χ₁ + 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) :=
  RieszPerronShift1LowerBoundEngine.shift1_fStar_residue_bound hχ₁_ne1 hχ₁2 hβ₁_lo hβ₁_lt hβ₁_zero hZ

public theorem shift2_selbergH_upper_bound {Z N₁ : ℕ} [NeZero N₁] (hZ : 1 ≤ Z)
    {χ₁ : DirichletCharacter ℂ N₁} (hχ₁_ne1 : χ₁ ≠ 1) (hχ₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lo : 5 / 6 ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {X : ℝ} (hX : 1 < X) :
    let A₀ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (DirichletCharacter.LFunction χ₁ 1).re * (selbergS Z N₁ χ₁)⁻¹ *
      (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
    let S₂ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, selbergH Z N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)
    |S₂ - A₀ * X ^ (1 - β₁)| ≤ 800 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - β₁) := by
  intro A₀ S₂
  set σ_L : ℝ := 1 / 2 - β₁; set w₀ : ℂ := ((1 - β₁ : ℝ) : ℂ)
  have hσ_mem : σ_L ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ) := by
    dsimp only [σ_L]; exact ⟨by linarith, by linarith⟩
  have hX_pos : 0 < X := by linarith
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  let E₁ : ℂ → ℂ := fun w => ∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-((β₁ : ℂ) + w)))
  let L₁_clean : ℂ → ℂ := fun w =>
    dslope (DirichletCharacter.LFunction χ₁) (β₁ : ℂ) ((β₁ : ℂ) + w) * riesz4Mellin₀ w
  let P₂ : ℂ → ℂ := fun w =>
    E₁ w * riemannZeta₁ ((β₁ : ℂ) + w) * L₁_clean w * selbergPolyG Z N₁ χ₁ ((β₁ : ℂ) + w) * (X : ℂ) ^ w
  let H₂ : ℂ → ℂ := fun w =>
    E₁ w * riemannZeta ((β₁ : ℂ) + w) * L₁_clean w * selbergPolyG Z N₁ χ₁ ((β₁ : ℂ) + w) * (X : ℂ) ^ w
  have hP₂_diff : DifferentiableOn ℂ P₂ {w : ℂ | -1 < w.re} := by
    have hL₁_diff : DifferentiableOn ℂ L₁_clean {w : ℂ | -1 < w.re} :=
      (dslope_LFunction_diff hχ₁_ne1 (β₁ : ℂ)).differentiableOn.mul
        ((differentiableOn_const 24).div (by fun_prop) fun _ hw => riesz4Mellin₀_denom_ne_zero hw)
    have hG_diff : Differentiable ℂ (fun w : ℂ => selbergPolyG Z N₁ χ₁ ((β₁ : ℂ) + w)) := by
      simpa only [selbergPolyG, one_mul, one_pow] using differentiable_selbergPoly_general (Z := Z) χ₁ (fun _ => 1) (β₁ : ℂ)
    exact ((((riesz4_euler_prod_diff N₁ (β₁ : ℂ)).differentiableOn.mul
      (differentiable_riemannZeta₁.comp (differentiable_id.const_add (β₁ : ℂ))).differentiableOn).mul
      hL₁_diff).mul hG_diff.differentiableOn).mul (differentiable_id.const_cpow (Or.inl hX0)).differentiableOn
  have h_eq : ∀ w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}, w ≠ w₀ → H₂ w = P₂ w / (w - w₀) := fun w _ hne => by
    have hs1 : (β₁ : ℂ) + w ≠ 1 := fun h => hne (by dsimp only [w₀]; push_cast; linear_combination h)
    have hsub : (β₁ : ℂ) + w - 1 = w - w₀ := by dsimp only [w₀]; push_cast; ring
    dsimp only [H₂, P₂]; rw [riemannZeta_eq_inv_sub_mul hs1, hsub]; ring
  have hH₂_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → 2 ≤ |t| →
      ‖H₂ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (12000 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3) / (1 + t ^ 2) := fun σ t hσm ht => by
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set z : ℂ := (β₁ : ℂ) + w
    have hw_ne0 : w ≠ 0 := fun h => by
      have him := congrArg Complex.im h
      simp [w] at him; rw [him, abs_zero] at ht; linarith
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := by simp [z, w]; linarith [hσm.1, show σ_L = 1 / 2 - β₁ from rfl]
    have hz_hi : z.re ≤ 4 := by simp [z, w]; linarith [hσm.2, hβ₁_lt]
    have hE_bd : ‖E₁ w‖ ≤ (N₁ : ℝ) := by
      dsimp only [E₁]
      simpa only [one_mul] using euler_prod_norm_le_self N₁ (fun _ => 1) (fun _ => by simp) (by change (0 : ℝ) ≤ z.re; linarith)
    have hζ_bd : ‖riemannZeta z‖ ≤ 3 * (4 * (|t| + 1)) := by
      simpa using riemannZeta_shifted_strip_tail_norm_le (s₀ := (β₁ : ℂ)) hz_lo hz_hi (by simpa using ht)
    have hL_bd : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 2 * (N₁ : ℝ) * (4 * (|t| + 1)) := by
      simpa using LFunction_shifted_strip_tail_norm_le hχ₁_ne1 (s₀ := (β₁ : ℂ)) hz_lo hz_hi
    have hG_bd : ‖selbergPolyG Z N₁ χ₁ z‖ ≤ (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) := by
      simpa only [selbergPolyG, one_mul, one_pow] using
        selbergPoly_strip_uniform_bound χ₁ hχ₁2 (fun _ => 1) (fun _ => by simp) (by linarith)
    have hM_bd : ‖riesz4Mellin w‖ ≤ 48 / (|t| ^ 3 * (1 + t ^ 2)) := riesz4Mellin_tail_bound (σ := σ) ht
    have hX_bd : ‖(X : ℂ) ^ w‖ ≤ X ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simpa [w] using Real.rpow_le_rpow_of_exponent_le hX.le hσm.2
    have hnum_bd := mellin_tail_poly_bd ht
    have ht_pos : 0 < |t| := by linarith
    calc ‖H₂ w‖ = ‖E₁ w‖ * ‖riemannZeta z‖ * (‖DirichletCharacter.LFunction χ₁ z‖ * ‖riesz4Mellin w‖) *
          ‖selbergPolyG Z N₁ χ₁ z‖ * ‖(X : ℂ) ^ w‖ := by
          dsimp only [H₂, L₁_clean, z]; rw [norm_mul, norm_mul, norm_mul, norm_mul, dslope_mellin_eq_ne0 hβ₁_zero hw_ne0, norm_mul]
      _ ≤ (N₁ : ℝ) * (3 * (4 * (|t| + 1))) * ((2 * (N₁ : ℝ) * (4 * (|t| + 1))) * (48 / (|t| ^ 3 * (1 + t ^ 2)))) *
          ((Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z)) * X ^ 3 := by gcongr
      _ = 96 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3 * ((|t| + 1) ^ 2 * 48) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by ring
      _ ≤ 96 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3 * (108 * |t| ^ 3) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by gcongr
      _ = (10368 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3) / (1 + t ^ 2) := by
          field_simp [ht_pos.ne']; ring
      _ ≤ _ := by gcongr; norm_num
  have hH₂_line : ∀ t : ℝ, ‖H₂ ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (16 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - β₁)) *
        (‖riesz4Mellin ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) := fun t => by
    set w : ℂ := (σ_L : ℂ) + (t : ℂ) * Complex.I
    have hw_ne0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w, σ_L] at this; linarith
    have hbw : (β₁ : ℂ) + w = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
      dsimp only [w, σ_L]; push_cast; ring
    have hE_bd : ‖E₁ w‖ ≤ (N₁ : ℝ) := by
      dsimp only [E₁]; rw [hbw]
      simpa only [one_mul] using euler_prod_norm_le_self N₁ (fun _ => 1) (fun _ => by simp) (by norm_num)
    have hζ_bd : ‖riemannZeta ((β₁ : ℂ) + w)‖ ≤ 2 * (|t| + 3) := by rw [hbw]; exact riemannZeta_half_line_norm_le t
    have hL_bd : ‖DirichletCharacter.LFunction χ₁ ((β₁ : ℂ) + w)‖ ≤ 2 * (N₁ : ℝ) * (|t| + 3) := by
      rw [hbw]; exact LFunction_half_line_norm_le hχ₁_ne1 t
    have hG_bd : ‖selbergPolyG Z N₁ χ₁ ((β₁ : ℂ) + w)‖ ≤ 4 * (Z : ℝ) ^ 2 := by
      rw [hbw]; exact selbergPolyG_norm_le_four_sq χ₁ hχ₁2 t
    have hX_bd : ‖(X : ℂ) ^ w‖ = X ^ (1 / 2 - β₁) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simp [w, σ_L]
    calc ‖H₂ w‖ = ‖E₁ w‖ * ‖riemannZeta ((β₁ : ℂ) + w)‖ * ‖DirichletCharacter.LFunction χ₁ ((β₁ : ℂ) + w)‖ *
          ‖riesz4Mellin w‖ * ‖selbergPolyG Z N₁ χ₁ ((β₁ : ℂ) + w)‖ * ‖(X : ℂ) ^ w‖ := by
          dsimp only [H₂, L₁_clean]; rw [norm_mul, norm_mul, norm_mul, norm_mul, dslope_mellin_eq_ne0 hβ₁_zero hw_ne0, norm_mul]; ring
      _ ≤ (N₁ : ℝ) * (2 * (|t| + 3)) * (2 * (N₁ : ℝ) * (|t| + 3)) * ‖riesz4Mellin w‖ *
          (4 * (Z : ℝ) ^ 2) * X ^ (1 / 2 - β₁) := by rw [hX_bd]; gcongr
      _ = (16 * (N₁ : ℝ) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - β₁)) * (‖riesz4Mellin w‖ * (|t| + 3) ^ 2) := by ring
  have hshift := riesz4_simple_pole_shift_and_bound hσ_mem (by simp [σ_L, w₀]; linarith) (by simp [w₀]; linarith)
    (by norm_num) (by positivity) (by positivity) hP₂_diff h_eq hH₂_tail hH₂_line
  have hR_perron : (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H₂ (3 + (t : ℂ) * Complex.I) = (S₂ : ℂ) := by
    have hcongr : ∫ t : ℝ, H₂ (3 + (t : ℂ) * Complex.I) =
        ∫ t : ℝ, LSeries (fun n => (selbergH Z N₁ χ₁ n : ℂ)) ((β₁ : ℂ) + (3 + (t : ℂ) * Complex.I)) *
          riesz4Mellin (3 + (t : ℂ) * Complex.I) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      set w : ℂ := 3 + (t : ℂ) * Complex.I
      have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
      have hbw1 : (β₁ : ℂ) + w ≠ 1 := fun h => by have := congrArg Complex.re h; simp [w] at this; linarith
      have hre1 : 1 < ((β₁ : ℂ) + w).re := by simp [w]; linarith
      have htriv : (∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-((β₁ : ℂ) + w)))) * riemannZeta ((β₁ : ℂ) + w) =
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) ((β₁ : ℂ) + w) := by
        simpa [DirichletCharacter.LFunctionTrivChar] using
          (DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N₁) hbw1).symm
      dsimp only [H₂, E₁, L₁_clean]
      rw [dslope_mellin_eq_ne0 hβ₁_zero hw0, mul_assoc (∏ p ∈ N₁.primeFactors, _) (riemannZeta _) _,
        ← mul_assoc (∏ p ∈ N₁.primeFactors, _) (riemannZeta _) _, htriv, LSeries_selbergH_eq χ₁ hχ₁2 hre1]; ring
    rw [hcongr, riesz4_LSeries_perron_eq_vertical_integral hX.le (lt_of_le_of_lt
      (abscissa_selbergH_le_one χ₁ hχ₁2) (by exact_mod_cast (by simp; linarith : (1 : ℝ) < (β₁ : ℂ).re + 3)))]
    dsimp only [S₂]; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : (n : ℂ) ^ (-(β₁ : ℂ)) = (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hn]
  have hA₀_eq : P₂ w₀ = ((A₀ * X ^ (1 - β₁) : ℝ) : ℂ) := by
    have hw₀_ne : w₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hβ₁_lt.ne')
    have hbw : (β₁ : ℂ) + w₀ = 1 := by dsimp only [w₀]; push_cast; ring
    have hz1 : riemannZeta₁ 1 = 1 := by rw [riemannZeta₁_eq_abel_integral_of_re_pos (by norm_num)]; simp
    have hL_C : DirichletCharacter.LFunction χ₁ 1 = ((DirichletCharacter.LFunction χ₁ 1).re : ℂ) :=
      Complex.ext rfl (real_L1_im_zero hχ₁_ne1 hχ₁2)
    have hM_real : riesz4Mellin w₀ =
        (((24 / ((1 - β₁) * (1 - β₁ + 1) * (1 - β₁ + 2) * (1 - β₁ + 3) * (1 - β₁ + 4)) : ℝ)) : ℂ) := by
      unfold riesz4Mellin; dsimp only [w₀]; push_cast; ring
    have hM_C : riesz4Mellin w₀ = ((riesz4Mellin w₀).re : ℂ) := by
      rw [hM_real, Complex.ofReal_re]
    have hE_eq : E₁ w₀ = ((∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹) : ℝ) : ℂ) := by
      dsimp only [E₁]; rw [hbw]; push_cast; refine Finset.prod_congr rfl fun p _ => ?_; rw [Complex.cpow_neg_one]
    have hX_pow : (X : ℂ) ^ w₀ = ((X ^ (1 - β₁) : ℝ) : ℂ) := by
      dsimp only [w₀]; exact (Complex.ofReal_cpow hX_pos.le _).symm
    dsimp only [P₂, L₁_clean]
    rw [hE_eq, dslope_mellin_eq_ne0 hβ₁_zero hw₀_ne, hbw, hz1, mul_one,
      hL_C, hM_C, selbergPolyG_at_one hZ χ₁ hχ₁2, hX_pow]
    dsimp only [A₀]; simp only [Complex.ofReal_mul, Complex.ofReal_inv]; ring
  rw [hR_perron, hA₀_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hshift
  exact hshift.trans_eq (by ring)

public theorem shift3_distinct_char_bound {Z N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {ρ₂ : ℂ} (hρ₂_lo : 5 / 6 ≤ ρ₂.re) (hρ₂_lt : ρ₂.re < 1)
    (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0)
    {X : ℝ} (hX : 1 < X) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
      800 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re) := by
  set N₁₂ : ℕ := Nat.lcm N₁ N₂
  have hNe₁₂ : NeZero N₁₂ := ⟨Nat.lcm_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
  have hN₁₂_le : N₁₂ ≤ N₁ * N₂ := Nat.le_of_dvd (mul_pos (NeZero.pos N₁) (NeZero.pos N₂))
    (Nat.lcm_dvd (Nat.dvd_mul_right N₁ N₂) (Nat.dvd_mul_left N₂ N₁))
  have hχ₂_ne1 : χ₂ ≠ 1 := ne_one_of_isPrimitive_two_le hN₂ h₂p
  set ψ₁ : DirichletCharacter ℂ N₁₂ := DirichletCharacter.mul (1 : DirichletCharacter ℂ N₁) χ₂
  set ψ₂ : DirichletCharacter ℂ N₁₂ := DirichletCharacter.mul χ₁ χ₂
  have hψ₁_eq : ψ₁ = DirichletCharacter.changeLevel (Nat.dvd_lcm_right N₁ N₂) χ₂ := by
    dsimp only [ψ₁]; rw [DirichletCharacter.mul, map_one, one_mul]
  have hψ₁_ne1 : ψ₁ ≠ 1 := by rw [hψ₁_eq, ne_eq, DirichletCharacter.changeLevel_eq_one_iff]; exact hχ₂_ne1
  have hψ₂_ne1 : ψ₂ ≠ 1 := mul_ne_one_of_real_primitive_and_distinct_primitive h₁p h₂p h₁2 hdist
  set σ_L : ℝ := 1 / 2 - ρ₂.re
  have hσ_mem : σ_L ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ) := by
    dsimp only [σ_L]; exact ⟨by linarith, by linarith⟩
  have hσ_gt : -1 < σ_L := by linarith [hσ_mem.1]
  have hX_pos : 0 < X := by linarith
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  let E₁₂ : ℂ → ℂ := fun w => ∏ p ∈ N₁₂.primeFactors, (1 - χ₂ (p : ZMod N₂) * (p : ℂ) ^ (-(ρ₂ + w)))
  let H₃ : ℂ → ℂ := fun w =>
    dslope (DirichletCharacter.LFunction χ₂) ρ₂ (ρ₂ + w) * E₁₂ w *
      DirichletCharacter.LFunction ψ₂ (ρ₂ + w) * selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ (ρ₂ + w) *
      riesz4Mellin₀ w * (X : ℂ) ^ w
  have hE_diff : Differentiable ℂ E₁₂ := by
    have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Differentiable ℂ (fun w : ℂ =>
        ∏ p ∈ S, (1 - χ₂ (p : ZMod N₂) * (p : ℂ) ^ (-(ρ₂ + w)))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [differentiable_const]
      | @insert p S hpS ih =>
        intro hS
        simp only [Finset.prod_insert hpS]
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S)).ne_zero
        exact ((differentiable_const 1).sub
          (((differentiable_id.const_add ρ₂).neg.const_cpow (Or.inl hpC)).const_mul _)).mul
          (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
    exact hprod _ fun p hp => Nat.prime_of_mem_primeFactors hp
  have hH₃_diff : DifferentiableOn ℂ H₃ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3} :=
    (((((dslope_LFunction_diff hχ₂_ne1 ρ₂).differentiableOn.mul hE_diff.differentiableOn).mul
      ((DirichletCharacter.differentiable_LFunction hψ₂_ne1).comp
        (differentiable_id.const_add ρ₂)).differentiableOn).mul
      (differentiable_selbergPoly_general χ₁ (fun p => χ₂ (p : ZMod N₂)) ρ₂).differentiableOn).mul
      (differentiableOn_riesz4Mellin₀ hσ_gt)).mul
      (differentiable_id.const_cpow (Or.inl hX0)).differentiableOn
  have hH₃_eq_ne0 : ∀ {w : ℂ}, w ≠ 0 →
      H₃ w = DirichletCharacter.LFunction ψ₁ (ρ₂ + w) * DirichletCharacter.LFunction ψ₂ (ρ₂ + w) *
        selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ (ρ₂ + w) * riesz4Mellin w * (X : ℂ) ^ w := fun {w} hw0 => by
    dsimp only [H₃, E₁₂]
    rw [dslope_of_ne _ (by simpa using hw0), slope_def_field, hρ₂_zero, sub_zero, add_sub_cancel_left,
      hψ₁_eq, DirichletCharacter.LFunction_changeLevel (Nat.dvd_lcm_right N₁ N₂) χ₂ (Or.inl hχ₂_ne1),
      riesz4Mellin_eq_div_self hw0]; ring
  have hH₃_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → |ρ₂.im| + 2 ≤ |t| →
      ‖H₃ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (10000 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3) /
          (1 + t ^ 2) := fun σ t hσm ht => by
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set z : ℂ := ρ₂ + w
    have hw_ne0 : w ≠ 0 := fun h => by
      have him := congrArg Complex.im h
      simp [w] at him; rw [him, abs_zero] at ht; linarith [abs_nonneg ρ₂.im]
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := by simp [z, w]; linarith [hσm.1, show σ_L = 1 / 2 - ρ₂.re from rfl]
    have hz_hi : z.re ≤ 4 := by simp [z, w]; linarith [hσm.2, hρ₂_lt]
    have hN12 : (N₁₂ : ℝ) ≤ (N₁ * N₂ : ℝ) := by exact_mod_cast hN₁₂_le
    have hψ1_bd : ‖DirichletCharacter.LFunction ψ₁ z‖ ≤ 2 * (N₁ * N₂ : ℝ) * ((|ρ₂.im| + 4) * (|t| + 1)) :=
      (LFunction_shifted_strip_tail_norm_le hψ₁_ne1 hz_lo hz_hi).trans (by gcongr)
    have hψ2_bd : ‖DirichletCharacter.LFunction ψ₂ z‖ ≤ 2 * (N₁ * N₂ : ℝ) * ((|ρ₂.im| + 4) * (|t| + 1)) :=
      (LFunction_shifted_strip_tail_norm_le hψ₂_ne1 hz_lo hz_hi).trans (by gcongr)
    have hG_bd : ‖selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ z‖ ≤ (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) :=
      selbergPoly_strip_uniform_bound χ₁ h₁2 (fun p => χ₂ (p : ZMod N₂)) (fun _ => χ₂.norm_le_one _) (by linarith)
    have ht2 : 2 ≤ |t| := by linarith [abs_nonneg ρ₂.im]
    have hM_bd : ‖riesz4Mellin w‖ ≤ 48 / (|t| ^ 3 * (1 + t ^ 2)) := riesz4Mellin_tail_bound (σ := σ) ht2
    have hX_bd : ‖(X : ℂ) ^ w‖ ≤ X ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simpa [w] using Real.rpow_le_rpow_of_exponent_le hX.le hσm.2
    have hnum_bd := mellin_tail_poly_bd ht2
    have ht_pos : 0 < |t| := by linarith
    rw [hH₃_eq_ne0 hw_ne0, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖DirichletCharacter.LFunction ψ₁ z‖ * ‖DirichletCharacter.LFunction ψ₂ z‖ *
          ‖selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ z‖ * ‖riesz4Mellin w‖ * ‖(X : ℂ) ^ w‖
        ≤ (2 * (N₁ * N₂ : ℝ) * ((|ρ₂.im| + 4) * (|t| + 1))) *
            (2 * (N₁ * N₂ : ℝ) * ((|ρ₂.im| + 4) * (|t| + 1))) *
            ((Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z)) * (48 / (|t| ^ 3 * (1 + t ^ 2))) * X ^ 3 := by gcongr
      _ = 4 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3 *
            ((|t| + 1) ^ 2 * 48) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by ring
      _ ≤ 4 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3 *
            (108 * |t| ^ 3) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by gcongr
      _ = (432 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3) / (1 + t ^ 2) := by
          field_simp [ht_pos.ne']; ring
      _ ≤ _ := by gcongr; norm_num
  have hshift := riesz4_contour_shift_holomorphic_of_tail (by linarith [hσ_mem.2] : σ_L ≤ 3)
    (by positivity) (by positivity) hH₃_diff hH₃_tail
  have hR_perron : (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H₃ (3 + (t : ℂ) * Complex.I) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ) := by
    have hcongr : ∫ t : ℝ, H₃ (3 + (t : ℂ) * Complex.I) =
        ∫ t : ℝ, LSeries (fun n => χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ)) (ρ₂ + (3 + (t : ℂ) * Complex.I)) *
          riesz4Mellin (3 + (t : ℂ) * Complex.I) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      set w : ℂ := 3 + (t : ℂ) * Complex.I
      have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
      have hre1 : 1 < (ρ₂ + w).re := by simp [w]; linarith
      change H₃ w = LSeries (fun n => χ₂ (n : ZMod N₂) * (selbergH Z N₁ χ₁ n : ℂ)) (ρ₂ + w) *
        riesz4Mellin w * (X : ℂ) ^ w
      rw [hH₃_eq_ne0 hw0, LSeries_selbergH_twist_eq χ₁ χ₂ h₁2 hre1]
    rw [hcongr, riesz4_LSeries_perron_eq_vertical_integral hX.le (lt_of_le_of_lt
      (abscissa_selbergH_twist_le_one χ₁ χ₂ h₁2) (by exact_mod_cast (by linarith : (1 : ℝ) < ρ₂.re + 3)))]
  rw [← hR_perron, hshift]
  have hcont : Continuous (fun t : ℝ => H₃ ((σ_L : ℂ) + (t : ℂ) * Complex.I)) :=
    hH₃_diff.continuousOn.comp_continuous (by fun_prop) fun _ => ⟨by simp, by simp; linarith [hσ_mem.2]⟩
  have hline : ∀ t : ℝ, ‖H₃ ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (16 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) *
        (‖riesz4Mellin ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) := fun t => by
    set w : ℂ := (σ_L : ℂ) + (t : ℂ) * Complex.I
    have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w, σ_L] at this; linarith
    have hzw : ρ₂ + w = (1 / 2 : ℂ) + ((ρ₂.im + t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> [simp [w, σ_L]; simp [w]]
    have hN12 : (N₁₂ : ℝ) ≤ (N₁ * N₂ : ℝ) := by exact_mod_cast hN₁₂_le
    have hψ1_bd : ‖DirichletCharacter.LFunction ψ₁ (ρ₂ + w)‖ ≤ 2 * (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) * (|t| + 3) := by
      rw [hzw]; exact (LFunction_shifted_half_line_norm_le hψ₁_ne1 ρ₂.im t).trans (by gcongr)
    have hψ2_bd : ‖DirichletCharacter.LFunction ψ₂ (ρ₂ + w)‖ ≤ 2 * (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) * (|t| + 3) := by
      rw [hzw]; exact (LFunction_shifted_half_line_norm_le hψ₂_ne1 ρ₂.im t).trans (by gcongr)
    have hG_bd : ‖selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ (ρ₂ + w)‖ ≤ 4 * (Z : ℝ) ^ 2 := by
      rw [hzw]; exact selbergPolyGTwist_norm_le_four_sq χ₁ χ₂ h₁2 (ρ₂.im + t)
    have hX_bd : ‖(X : ℂ) ^ w‖ = X ^ (1 / 2 - ρ₂.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simp [w, σ_L]
    rw [hH₃_eq_ne0 hw0, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖DirichletCharacter.LFunction ψ₁ (ρ₂ + w)‖ * ‖DirichletCharacter.LFunction ψ₂ (ρ₂ + w)‖ *
          ‖selbergPolyGTwist Z N₁ N₂ χ₁ χ₂ (ρ₂ + w)‖ * ‖riesz4Mellin w‖ * ‖(X : ℂ) ^ w‖
        ≤ (2 * (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) * (|t| + 3)) *
            (2 * (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) * (|t| + 3)) *
            (4 * (Z : ℝ) ^ 2) * ‖riesz4Mellin w‖ * X ^ (1 / 2 - ρ₂.re) := by rw [hX_bd]; gcongr
      _ = (16 * (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) *
            (‖riesz4Mellin w‖ * (|t| + 3) ^ 2) := by ring
  exact (vertical_integral_riesz4_bound (by positivity) hσ_mem hcont hline).trans_eq (by ring)

public theorem shift3_self_repulsion_bound {Z N₁ : ℕ} [NeZero N₁] (hZ : 1 ≤ Z)
    (hN₁ : 2 ≤ N₁) {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {ρ₁ : ℂ} (hρ₁_lo : 5 / 6 ≤ ρ₁.re) (hρ₁_lt : ρ₁.re < 1)
    (hρ₁_zero : DirichletCharacter.LFunction χ₁ ρ₁ = 0)
    {X : ℝ} (hX : 1 < X) :
    let R_self : ℂ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℂ)⁻¹)) *
      DirichletCharacter.LFunction χ₁ 1 * ((selbergS Z N₁ χ₁ : ℝ) : ℂ)⁻¹ *
      riesz4Mellin (1 - ρ₁) * (X : ℂ) ^ (1 - ρ₁)
    ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₁ (n : ZMod N₁) * (selbergH Z N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₁) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)) - R_self‖ ≤
      800 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 3) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - ρ₁.re) := by
  intro R_self
  have hχ₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have hNe_lcm : NeZero (Nat.lcm N₁ N₁) := ⟨Nat.lcm_ne_zero (NeZero.ne N₁) (NeZero.ne N₁)⟩
  have hL_1 : ∀ s : ℂ, DirichletCharacter.LFunction (DirichletCharacter.mul (1 : DirichletCharacter ℂ N₁) χ₁) s =
      DirichletCharacter.LFunction χ₁ s := fun s => by
    rw [show DirichletCharacter.mul (1 : DirichletCharacter ℂ N₁) χ₁ =
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right N₁ N₁) χ₁ by rw [DirichletCharacter.mul, map_one, one_mul],
      DirichletCharacter.LFunction_changeLevel (Nat.dvd_lcm_right N₁ N₁) χ₁ (Or.inl hχ₁_ne1)]
    have hprod : (∏ p ∈ (Nat.lcm N₁ N₁).primeFactors, (1 - χ₁ (p : ZMod N₁) * (p : ℂ) ^ (-s))) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hpd : p ∣ N₁ := by rw [Nat.lcm_self] at hp; exact Nat.dvd_of_mem_primeFactors hp
      have hnu : ¬ IsUnit (p : ZMod N₁) := fun hu =>
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (((ZMod.isUnit_iff_coprime p N₁).mp hu).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd)
      simp [χ₁.map_nonunit hnu]
    rw [hprod, mul_one]
  have hL_sq : ∀ s : ℂ, s ≠ 1 →
      DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₁) s =
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) s := fun s hs1 => by
    have h_eq1 : ∀ n : ℕ, (DirichletCharacter.mul χ₁ χ₁) (n : ZMod (Nat.lcm N₁ N₁)) =
        (1 : DirichletCharacter ℂ N₁) (n : ZMod N₁) := fun n => by
      have hlcm : Nat.lcm N₁ N₁ = N₁ := Nat.lcm_self N₁
      by_cases hc : Nat.Coprime n N₁
      · have huN : IsUnit (n : ZMod N₁) := (ZMod.isUnit_iff_coprime n N₁).mpr hc
        have huL : IsUnit (n : ZMod (Nat.lcm N₁ N₁)) := (ZMod.isUnit_iff_coprime n _).mpr (by rw [hlcm]; exact hc)
        rw [(mul_apply_natCast_split χ₁ χ₁ n).1 huL, MulChar.one_apply huN,
          ← MulChar.mul_apply, ← pow_two, h₁2, MulChar.one_apply huN]
      · have hnuN : ¬ IsUnit (n : ZMod N₁) := fun hu => hc ((ZMod.isUnit_iff_coprime n N₁).mp hu)
        have hnuL : ¬ IsUnit (n : ZMod (Nat.lcm N₁ N₁)) := fun hu =>
          hc (by have h := (ZMod.isUnit_iff_coprime n (Nat.lcm N₁ N₁)).mp hu; rwa [hlcm] at h)
        rw [(mul_apply_natCast_split χ₁ χ₁ n).2 hnuL |>.1, (1 : DirichletCharacter ℂ N₁).map_nonunit hnuN]
    have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    have hdiff1 : DifferentiableOn ℂ (DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₁)) {1}ᶜ :=
      fun z hz => (DirichletCharacter.differentiableAt_LFunction _ z (Or.inl hz)).differentiableWithinAt
    have hdiff2 : DifferentiableOn ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁)) {1}ᶜ :=
      fun z hz => (DirichletCharacter.differentiableAt_LFunction _ z (Or.inl hz)).differentiableWithinAt
    refine (hdiff1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hdiff2.analyticOnNhd isOpen_compl_singleton) hpc (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) ?_ hs1
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : 1 < (2 : ℂ).re))
      fun z (hz : 1 < z.re) => ?_
    rw [DirichletCharacter.LFunction_eq_LSeries _ hz, DirichletCharacter.LFunction_eq_LSeries _ hz]
    exact LSeries_congr (fun {n} _ => h_eq1 n) z
  have hG_tw_eq : selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ 1 = ((selbergS Z N₁ χ₁ : ℝ) : ℂ)⁻¹ := by
    rw [← selbergPolyG_at_one hZ χ₁ h₁2]
    unfold selbergPolyGTwist selbergPolyG
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    congr 1; refine Finset.prod_congr rfl fun p hp => ?_
    have hcop_p : Nat.Coprime p N₁ := (((Finset.mem_filter.mp hd₁).2.2.mul_left
      (Finset.mem_filter.mp hd₂).2.2).coprime_dvd_left
      (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))).coprime_dvd_left
      (Nat.dvd_of_mem_primeFactors hp)
    have hsq : χ₁ (p : ZMod N₁) ^ 2 = 1 := by
      calc χ₁ (p : ZMod N₁) ^ 2 = (χ₁ ^ 2) (p : ZMod N₁) := by rw [pow_two, pow_two, MulChar.mul_apply]
        _ = 1 := by rw [h₁2, MulChar.one_apply ((ZMod.isUnit_iff_coprime p N₁).mpr hcop_p)]
    rw [hsq, one_mul, mul_add, ← pow_two, hsq]; ring
  set σ_L : ℝ := 1 / 2 - ρ₁.re; set w₀ : ℂ := 1 - ρ₁
  have hσ_mem : σ_L ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ) := by
    dsimp only [σ_L]; exact ⟨by linarith, by linarith⟩
  have hX_pos : 0 < X := by linarith
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  let E₁ : ℂ → ℂ := fun w => ∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-(ρ₁ + w)))
  let L₁_clean : ℂ → ℂ := fun w => dslope (DirichletCharacter.LFunction χ₁) ρ₁ (ρ₁ + w) * riesz4Mellin₀ w
  let P₃ : ℂ → ℂ := fun w =>
    E₁ w * riemannZeta₁ (ρ₁ + w) * L₁_clean w * selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ (ρ₁ + w) * (X : ℂ) ^ w
  let H₃ : ℂ → ℂ := fun w =>
    E₁ w * riemannZeta (ρ₁ + w) * L₁_clean w * selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ (ρ₁ + w) * (X : ℂ) ^ w
  have hP₃_diff : DifferentiableOn ℂ P₃ {w : ℂ | -1 < w.re} := by
    have hL₁_diff : DifferentiableOn ℂ L₁_clean {w : ℂ | -1 < w.re} :=
      (dslope_LFunction_diff hχ₁_ne1 ρ₁).differentiableOn.mul
        ((differentiableOn_const 24).div (by fun_prop) fun _ hw => riesz4Mellin₀_denom_ne_zero hw)
    exact ((((riesz4_euler_prod_diff N₁ ρ₁).differentiableOn.mul
      (differentiable_riemannZeta₁.comp (differentiable_id.const_add ρ₁)).differentiableOn).mul
      hL₁_diff).mul (differentiable_selbergPoly_general χ₁ (fun p => χ₁ (p : ZMod N₁)) ρ₁).differentiableOn).mul
      (differentiable_id.const_cpow (Or.inl hX0)).differentiableOn
  have h_eq : ∀ w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}, w ≠ w₀ → H₃ w = P₃ w / (w - w₀) := fun w _ hne => by
    have hs1 : ρ₁ + w ≠ 1 := fun h => hne (by dsimp only [w₀]; linear_combination h)
    have hsub : ρ₁ + w - 1 = w - w₀ := by dsimp only [w₀]; ring
    dsimp only [H₃, P₃]; rw [riemannZeta_eq_inv_sub_mul hs1, hsub]; ring
  have hH₃_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → |ρ₁.im| + 2 ≤ |t| →
      ‖H₃ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (10000 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3) /
          (1 + t ^ 2) := fun σ t hσm ht => by
    set w : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I; set z : ℂ := ρ₁ + w
    have hw_ne0 : w ≠ 0 := fun h => by
      have him := congrArg Complex.im h
      simp [w] at him; rw [him, abs_zero] at ht; linarith [abs_nonneg ρ₁.im]
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := by simp [z, w]; linarith [hσm.1, show σ_L = 1 / 2 - ρ₁.re from rfl]
    have hz_hi : z.re ≤ 4 := by simp [z, w]; linarith [hσm.2, hρ₁_lt]
    have hE_bd : ‖E₁ w‖ ≤ (N₁ : ℝ) := by
      dsimp only [E₁]
      simpa only [one_mul] using euler_prod_norm_le_self N₁ (fun _ => 1) (fun _ => by simp) (by change (0 : ℝ) ≤ z.re; linarith)
    have hζ_bd := riemannZeta_shifted_strip_tail_norm_le hz_lo hz_hi ht
    have hL_bd := LFunction_shifted_strip_tail_norm_le hχ₁_ne1 (s₀ := ρ₁) hz_lo hz_hi
    have hG_bd : ‖selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ z‖ ≤ (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) :=
      selbergPoly_strip_uniform_bound χ₁ h₁2 (fun p => χ₁ (p : ZMod N₁)) (fun _ => χ₁.norm_le_one _) (by linarith)
    have ht2 : 2 ≤ |t| := by linarith [abs_nonneg ρ₁.im]
    have hM_bd : ‖riesz4Mellin w‖ ≤ 48 / (|t| ^ 3 * (1 + t ^ 2)) := riesz4Mellin_tail_bound (σ := σ) ht2
    have hX_bd : ‖(X : ℂ) ^ w‖ ≤ X ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simpa [w] using Real.rpow_le_rpow_of_exponent_le hX.le hσm.2
    have hnum_bd := mellin_tail_poly_bd ht2
    have ht_pos : 0 < |t| := by linarith
    calc ‖H₃ w‖ = ‖E₁ w‖ * ‖riemannZeta z‖ * (‖DirichletCharacter.LFunction χ₁ z‖ * ‖riesz4Mellin w‖) *
          ‖selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ z‖ * ‖(X : ℂ) ^ w‖ := by
          dsimp only [H₃, L₁_clean, z]; rw [norm_mul, norm_mul, norm_mul, norm_mul, dslope_mellin_eq_ne0 hρ₁_zero hw_ne0, norm_mul]
      _ ≤ (N₁ : ℝ) * (3 * ((|ρ₁.im| + 4) * (|t| + 1))) *
          ((2 * (N₁ : ℝ) * ((|ρ₁.im| + 4) * (|t| + 1))) * (48 / (|t| ^ 3 * (1 + t ^ 2)))) *
          ((Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z)) * X ^ 3 := by gcongr
      _ = 6 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3 *
            ((|t| + 1) ^ 2 * 48) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by ring
      _ ≤ 6 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3 *
            (108 * |t| ^ 3) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by gcongr
      _ = (648 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 4) ^ 2 * (Z : ℝ) ^ 2 * (3 : ℝ) ^ (Z * Z) * X ^ 3) / (1 + t ^ 2) := by
          field_simp [ht_pos.ne']; ring
      _ ≤ _ := by gcongr; norm_num
  have hH₃_line : ∀ t : ℝ, ‖H₃ ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (16 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 3) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - ρ₁.re)) *
        (‖riesz4Mellin ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) := fun t => by
    set w : ℂ := (σ_L : ℂ) + (t : ℂ) * Complex.I
    have hw_ne0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w, σ_L] at this; linarith
    have hzw : ρ₁ + w = (1 / 2 : ℂ) + ((ρ₁.im + t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> [simp [w, σ_L]; simp [w]]
    have hE_bd : ‖E₁ w‖ ≤ (N₁ : ℝ) := by
      dsimp only [E₁]; rw [hzw]
      simpa only [one_mul] using euler_prod_norm_le_self N₁ (fun _ => 1) (fun _ => by simp) (by norm_num)
    have hζ_bd : ‖riemannZeta (ρ₁ + w)‖ ≤ 2 * (|ρ₁.im| + 3) * (|t| + 3) := by
      rw [hzw]; exact riemannZeta_shifted_half_line_norm_le ρ₁.im t
    have hL_bd : ‖DirichletCharacter.LFunction χ₁ (ρ₁ + w)‖ ≤ 2 * (N₁ : ℝ) * (|ρ₁.im| + 3) * (|t| + 3) := by
      rw [hzw]; exact LFunction_shifted_half_line_norm_le hχ₁_ne1 ρ₁.im t
    have hG_bd : ‖selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ (ρ₁ + w)‖ ≤ 4 * (Z : ℝ) ^ 2 := by
      rw [hzw]; exact selbergPolyGTwist_norm_le_four_sq χ₁ χ₁ h₁2 (ρ₁.im + t)
    have hX_bd : ‖(X : ℂ) ^ w‖ = X ^ (1 / 2 - ρ₁.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]; simp [w, σ_L]
    calc ‖H₃ w‖ = ‖E₁ w‖ * ‖riemannZeta (ρ₁ + w)‖ * ‖DirichletCharacter.LFunction χ₁ (ρ₁ + w)‖ *
          ‖riesz4Mellin w‖ * ‖selbergPolyGTwist Z N₁ N₁ χ₁ χ₁ (ρ₁ + w)‖ * ‖(X : ℂ) ^ w‖ := by
          dsimp only [H₃, L₁_clean]; rw [norm_mul, norm_mul, norm_mul, norm_mul, dslope_mellin_eq_ne0 hρ₁_zero hw_ne0, norm_mul]; ring
      _ ≤ (N₁ : ℝ) * (2 * (|ρ₁.im| + 3) * (|t| + 3)) * (2 * (N₁ : ℝ) * (|ρ₁.im| + 3) * (|t| + 3)) *
          ‖riesz4Mellin w‖ * (4 * (Z : ℝ) ^ 2) * X ^ (1 / 2 - ρ₁.re) := by rw [hX_bd]; gcongr
      _ = (16 * (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 3) ^ 2 * (Z : ℝ) ^ 2 * X ^ (1 / 2 - ρ₁.re)) *
            (‖riesz4Mellin w‖ * (|t| + 3) ^ 2) := by ring
  have hshift := riesz4_simple_pole_shift_and_bound hσ_mem (by simp [σ_L, w₀]; linarith) (by simp [w₀]; linarith)
    (abs_nonneg ρ₁.im |>.trans (by linarith)) (by positivity) (by positivity) hP₃_diff h_eq hH₃_tail hH₃_line
  have hR_perron : (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H₃ (3 + (t : ℂ) * Complex.I) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₁ (n : ZMod N₁) * (selbergH Z N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₁) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ) := by
    have hcongr : ∫ t : ℝ, H₃ (3 + (t : ℂ) * Complex.I) =
        ∫ t : ℝ, LSeries (fun n => χ₁ (n : ZMod N₁) * (selbergH Z N₁ χ₁ n : ℂ)) (ρ₁ + (3 + (t : ℂ) * Complex.I)) *
          riesz4Mellin (3 + (t : ℂ) * Complex.I) * (X : ℂ) ^ (3 + (t : ℂ) * Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      set w : ℂ := 3 + (t : ℂ) * Complex.I
      have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
      have hbw1 : ρ₁ + w ≠ 1 := fun h => by have := congrArg Complex.re h; simp [w] at this; linarith
      have hre1 : 1 < (ρ₁ + w).re := by simp [w]; linarith
      have htriv : (∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-(ρ₁ + w)))) * riemannZeta (ρ₁ + w) =
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) (ρ₁ + w) := by
        simpa [DirichletCharacter.LFunctionTrivChar] using
          (DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N₁) hbw1).symm
      dsimp only [H₃, E₁, L₁_clean]
      rw [dslope_mellin_eq_ne0 hρ₁_zero hw0, mul_assoc (∏ p ∈ N₁.primeFactors, _) (riemannZeta _) _,
        ← mul_assoc (∏ p ∈ N₁.primeFactors, _) (riemannZeta _) _, htriv,
        LSeries_selbergH_twist_eq χ₁ χ₁ h₁2 hre1, hL_1 (ρ₁ + w), hL_sq (ρ₁ + w) hbw1]; ring
    rw [hcongr, riesz4_LSeries_perron_eq_vertical_integral hX.le (lt_of_le_of_lt
      (abscissa_selbergH_twist_le_one χ₁ χ₁ h₁2) (by exact_mod_cast (by linarith : (1 : ℝ) < ρ₁.re + 3)))]
  have hA₀_eq : P₃ w₀ = R_self := by
    have hw₀_ne : w₀ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w₀] at this; linarith
    have hbw : ρ₁ + w₀ = 1 := by dsimp only [w₀]; ring
    have hz1 : riemannZeta₁ 1 = 1 := by rw [riemannZeta₁_eq_abel_integral_of_re_pos (by norm_num)]; simp
    have hE_eq : E₁ w₀ = ∏ p ∈ N₁.primeFactors, (1 - (p : ℂ)⁻¹) := by
      dsimp only [E₁]; rw [hbw]; refine Finset.prod_congr rfl fun p _ => ?_; rw [Complex.cpow_neg_one]
    dsimp only [P₃, L₁_clean, R_self]
    rw [hE_eq, dslope_mellin_eq_ne0 hρ₁_zero hw₀_ne, hbw, hz1, mul_one, hG_tw_eq]; dsimp only [w₀]; ring
  rw [hR_perron, hA₀_eq] at hshift
  exact hshift.trans_eq (by ring)

end

end

#print axioms shift2_selbergH_upper_bound
#print axioms shift3_distinct_char_bound
#print axioms shift3_self_repulsion_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine
