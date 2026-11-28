module

public import RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
public import RiemannHypothesis.Research.RieszPerronContourShiftEngine
public import RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine
public import RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronShift1LowerBoundEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators LSeries.notation
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine

@[expose] public section

/-!
# Order-4 Riesz–Perron Shift 1 (`fStar` Lower/Upper Residue Bounds, `GRH57b`)

Proves shared contour-shift building blocks and `shift1_fStar_residue_bound` for `fStar = 1 ⍟ χ₁`
at `s₀ = β₁`, establishing `(1 - 1/Z)^4 ≤ R₁ * Z^(1-β₁) + 200 * N₁^2 * Z^(1/2-β₁)` and
`R₁ ≤ selbergS ⌊Z⌋₊ N₁ χ₁ + 200 * N₁^2 * Z^(1/2-β₁)`.
-/

noncomputable section

public theorem mellin_tail_poly_bd {t : ℝ} (ht : 2 ≤ |t|) :
    (|t| + 1) ^ 2 * 48 ≤ 108 * |t| ^ 3 := by
  have h1 : |t| + 1 ≤ (3 / 2 : ℝ) * |t| := by linarith
  nlinarith [sq_nonneg |t|]

public theorem real_L1_im_zero {N₁ : ℕ} [NeZero N₁] {χ₁ : DirichletCharacter ℂ N₁}
    (hχ₁_ne1 : χ₁ ≠ 1) (hχ₁2 : χ₁ ^ 2 = 1) :
    (DirichletCharacter.LFunction χ₁ 1).im = 0 := by
  have hc := LFunction_conj_of_sq_eq_one hχ₁_ne1 hχ₁2 1; rw [map_one] at hc
  linarith [Complex.conj_im (DirichletCharacter.LFunction χ₁ 1) ▸ congrArg Complex.im hc]

public theorem dslope_LFunction_diff {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (s₀ : ℂ) :
    Differentiable ℂ (fun w : ℂ => dslope (DirichletCharacter.LFunction χ) s₀ (s₀ + w)) := by
  rw [← differentiableOn_univ]
  exact (differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 s₀)).mpr
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn |>.comp
    (differentiable_id.const_add s₀).differentiableOn fun _ _ => Set.mem_univ _

public theorem dslope_mellin_eq_ne0 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {s₀ w : ℂ} (hz : DirichletCharacter.LFunction χ s₀ = 0) (hw : w ≠ 0) :
    dslope (DirichletCharacter.LFunction χ) s₀ (s₀ + w) * riesz4Mellin₀ w =
      DirichletCharacter.LFunction χ (s₀ + w) * riesz4Mellin w := by
  rw [dslope_of_ne _ (by simpa using hw), slope_def_field, hz, sub_zero,
    add_sub_cancel_left, riesz4Mellin_eq_div_self hw]; ring

public theorem riesz4_euler_prod_diff (N₁ : ℕ) (s₀ : ℂ) :
    Differentiable ℂ (fun w : ℂ => ∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-(s₀ + w)))) := by
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Differentiable ℂ (fun w : ℂ =>
      ∏ p ∈ S, (1 - (p : ℂ) ^ (-(s₀ + w)))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [differentiable_const]
    | @insert p S hpS ih =>
      intro hS
      simp only [Finset.prod_insert hpS]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S)).ne_zero
      exact ((differentiable_const 1).sub
        ((differentiable_id.const_add s₀).neg.const_cpow (Or.inl hpC))).mul
        (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
  exact hprod _ fun p hp => Nat.prime_of_mem_primeFactors hp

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
    R₁ ≤ selbergS ⌊Z⌋₊ N₁ χ₁ + 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) := by
  intro R₁ S₁
  set σ_L : ℝ := 1 / 2 - β₁; set w₀ : ℂ := ((1 - β₁ : ℝ) : ℂ)
  have hσ_mem : σ_L ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 3 : ℝ) := by
    dsimp only [σ_L]; exact ⟨by linarith, by linarith⟩
  have hZ_pos : 0 < Z := by linarith
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  let E₁ : ℂ → ℂ := fun w => ∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-((β₁ : ℂ) + w)))
  let L₁_clean : ℂ → ℂ := fun w =>
    dslope (DirichletCharacter.LFunction χ₁) (β₁ : ℂ) ((β₁ : ℂ) + w) * riesz4Mellin₀ w
  let P₁ : ℂ → ℂ := fun w => E₁ w * riemannZeta₁ ((β₁ : ℂ) + w) * L₁_clean w * (Z : ℂ) ^ w
  let H₁ : ℂ → ℂ := fun w => E₁ w * riemannZeta ((β₁ : ℂ) + w) * L₁_clean w * (Z : ℂ) ^ w
  have hP₁_diff : DifferentiableOn ℂ P₁ {w : ℂ | -1 < w.re} := by
    have hL₁_diff : DifferentiableOn ℂ L₁_clean {w : ℂ | -1 < w.re} :=
      (dslope_LFunction_diff hχ₁_ne1 (β₁ : ℂ)).differentiableOn.mul
        ((differentiableOn_const 24).div (by fun_prop) fun _ hw => riesz4Mellin₀_denom_ne_zero hw)
    exact (((riesz4_euler_prod_diff N₁ (β₁ : ℂ)).differentiableOn.mul
      (differentiable_riemannZeta₁.comp (differentiable_id.const_add (β₁ : ℂ))).differentiableOn).mul
      hL₁_diff).mul (differentiable_id.const_cpow (Or.inl hZ0)).differentiableOn
  have h_eq : ∀ w ∈ {w : ℂ | σ_L ≤ w.re ∧ w.re ≤ 3}, w ≠ w₀ → H₁ w = P₁ w / (w - w₀) := fun w _ hne => by
    have hs1 : (β₁ : ℂ) + w ≠ 1 := fun h => hne (by dsimp only [w₀]; push_cast; linear_combination h)
    have hsub : (β₁ : ℂ) + w - 1 = w - w₀ := by dsimp only [w₀]; push_cast; ring
    dsimp only [H₁, P₁]; rw [riemannZeta_eq_inv_sub_mul hs1, hsub]; ring
  have hH₁_tail : ∀ (σ t : ℝ), σ ∈ Set.Icc σ_L 3 → 2 ≤ |t| →
      ‖H₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (12000 * (N₁ : ℝ) ^ 2 * Z ^ 3) / (1 + t ^ 2) := fun σ t hσm ht => by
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
    have hL₁_eq : L₁_clean w = DirichletCharacter.LFunction χ₁ z * riesz4Mellin w :=
      dslope_mellin_eq_ne0 hβ₁_zero hw_ne0
    have hM_bd : ‖riesz4Mellin w‖ ≤ 48 / (|t| ^ 3 * (1 + t ^ 2)) := riesz4Mellin_tail_bound (σ := σ) ht
    have hZ_bd : ‖(Z : ℂ) ^ w‖ ≤ Z ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ_pos]; simpa [w] using Real.rpow_le_rpow_of_exponent_le hZ.le hσm.2
    have hnum_bd := mellin_tail_poly_bd ht
    have hN1_nn : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg N₁
    have ht_pos : 0 < |t| := by linarith
    calc ‖H₁ w‖ = ‖E₁ w‖ * ‖riemannZeta z‖ * (‖DirichletCharacter.LFunction χ₁ z‖ * ‖riesz4Mellin w‖) * ‖(Z : ℂ) ^ w‖ := by
          dsimp only [H₁, z]; rw [norm_mul, norm_mul, norm_mul, hL₁_eq, norm_mul]
      _ ≤ (N₁ : ℝ) * (3 * (4 * (|t| + 1))) *
          ((2 * (N₁ : ℝ) * (4 * (|t| + 1))) * (48 / (|t| ^ 3 * (1 + t ^ 2)))) * Z ^ 3 := by gcongr
      _ = 96 * (N₁ : ℝ) ^ 2 * Z ^ 3 * ((|t| + 1) ^ 2 * 48) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by ring
      _ ≤ 96 * (N₁ : ℝ) ^ 2 * Z ^ 3 * (108 * |t| ^ 3) * (|t| ^ 3 * (1 + t ^ 2))⁻¹ := by gcongr
      _ = (10368 * (N₁ : ℝ) ^ 2 * Z ^ 3) / (1 + t ^ 2) := by field_simp [ht_pos.ne']; ring
      _ ≤ _ := by gcongr; norm_num
  have hH₁_line : ∀ t : ℝ, ‖H₁ ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (4 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁)) * (‖riesz4Mellin ((σ_L : ℂ) + (t : ℂ) * Complex.I)‖ * (|t| + 3) ^ 2) := fun t => by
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
    have hZ_bd : ‖(Z : ℂ) ^ w‖ = Z ^ (1 / 2 - β₁) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ_pos]; simp [w, σ_L]
    have hN1_nn : (0 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_nonneg N₁
    calc ‖H₁ w‖ = ‖E₁ w‖ * ‖riemannZeta ((β₁ : ℂ) + w)‖ * ‖DirichletCharacter.LFunction χ₁ ((β₁ : ℂ) + w)‖ *
          ‖riesz4Mellin w‖ * ‖(Z : ℂ) ^ w‖ := by
          dsimp only [H₁, L₁_clean]; rw [norm_mul, norm_mul, norm_mul, dslope_mellin_eq_ne0 hβ₁_zero hw_ne0, norm_mul]; ring
      _ ≤ (N₁ : ℝ) * (2 * (|t| + 3)) * (2 * (N₁ : ℝ) * (|t| + 3)) * ‖riesz4Mellin w‖ * Z ^ (1 / 2 - β₁) := by
          rw [hZ_bd]; gcongr
      _ = (4 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁)) * (‖riesz4Mellin w‖ * (|t| + 3) ^ 2) := by ring
  have hshift := riesz4_simple_pole_shift_and_bound hσ_mem (by simp [σ_L, w₀]; linarith) (by simp [w₀]; linarith)
    (by norm_num) (by positivity) (by positivity) hP₁_diff h_eq hH₁_tail hH₁_line
  have hR_perron : (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, H₁ (3 + (t : ℂ) * Complex.I) = (S₁ : ℂ) := by
    have hcongr : ∫ t : ℝ, H₁ (3 + (t : ℂ) * Complex.I) =
        ∫ t : ℝ, LSeries (fun n => (fStar N₁ χ₁ n : ℂ)) ((β₁ : ℂ) + (3 + (t : ℂ) * Complex.I)) *
          riesz4Mellin (3 + (t : ℂ) * Complex.I) * (Z : ℂ) ^ (3 + (t : ℂ) * Complex.I) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      set w : ℂ := 3 + (t : ℂ) * Complex.I
      have hw0 : w ≠ 0 := fun h => by have := congrArg Complex.re h; simp [w] at this
      have hbw1 : (β₁ : ℂ) + w ≠ 1 := fun h => by have := congrArg Complex.re h; simp [w] at this; linarith
      have hre1 : 1 < ((β₁ : ℂ) + w).re := by simp [w]; linarith
      have htriv : (∏ p ∈ N₁.primeFactors, (1 - (p : ℂ) ^ (-((β₁ : ℂ) + w)))) * riemannZeta ((β₁ : ℂ) + w) =
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N₁) ((β₁ : ℂ) + w) := by
        simpa [DirichletCharacter.LFunctionTrivChar] using
          (DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N₁) hbw1).symm
      dsimp only [H₁, E₁, L₁_clean]
      rw [dslope_mellin_eq_ne0 hβ₁_zero hw0, mul_assoc (∏ p ∈ N₁.primeFactors, _) (riemannZeta _) _,
        ← mul_assoc (∏ p ∈ N₁.primeFactors, _) (riemannZeta _) _, htriv, LSeries_fStar_eq χ₁ hχ₁2 hre1]; ring
    rw [hcongr, riesz4_LSeries_perron_eq_vertical_integral hZ.le (lt_of_le_of_lt
      (abscissa_fStar_le_one χ₁ hχ₁2) (by exact_mod_cast (by simp; linarith : (1 : ℝ) < (β₁ : ℂ).re + 3)))]
    dsimp only [S₁]; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : (n : ℂ) ^ (-(β₁ : ℂ)) = (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hn]
  have hA₀_eq : P₁ w₀ = ((R₁ * Z ^ (1 - β₁) : ℝ) : ℂ) := by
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
    have hZ_pow : (Z : ℂ) ^ w₀ = ((Z ^ (1 - β₁) : ℝ) : ℂ) := by
      dsimp only [w₀]; exact (Complex.ofReal_cpow hZ_pos.le _).symm
    dsimp only [P₁, L₁_clean]
    rw [hE_eq, dslope_mellin_eq_ne0 hβ₁_zero hw₀_ne, hbw, hz1, mul_one,
      hL_C, hM_C, hZ_pow]
    dsimp only [R₁]; simp only [Complex.ofReal_mul]; ring
  rw [hR_perron, hA₀_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hshift
  have hmain : |S₁ - R₁ * Z ^ (1 - β₁)| ≤ 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) := hshift.trans_eq (by ring)
  have hS₁_lb : (1 - 1 / Z) ^ 4 ≤ S₁ := by
    have h1_mem : 1 ∈ Finset.Icc 1 ⌊Z⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast hZ.le)⟩
    have h1_val : fStar N₁ χ₁ 1 * (1 : ℝ) ^ (-β₁) * riesz4 ((1 : ℝ) / Z) = (1 - 1 / Z) ^ 4 := by
      rw [fStar_one, Real.one_rpow, one_mul, one_mul, riesz4]
      split_ifs with h
      · norm_num
      · exact False.elim (h ⟨div_pos one_pos hZ_pos, (div_lt_one hZ_pos).mpr hZ⟩)
    rw [← h1_val]
    simpa only [Nat.cast_one] using Finset.single_le_sum
      (f := fun n : ℕ => fStar N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / Z))
      (fun n _ => mul_nonneg (mul_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (by unfold riesz4; split_ifs with h <;> [exact pow_nonneg (by linarith [h.2]) 4; exact le_rfl]))
      h1_mem
  have hS₁_ub : S₁ ≤ Z ^ (1 - β₁) * selbergS ⌊Z⌋₊ N₁ χ₁ := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊Z⌋₊, fStar N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / Z) ≤
        Z ^ (1 - β₁) * (fStar N₁ χ₁ n / (n : ℝ)) := fun n hn => by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnZ : (n : ℝ) ≤ Z := (Nat.floor_le hZ_pos.le).trans' (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hr_le : riesz4 ((n : ℝ) / Z) ≤ 1 := by
        unfold riesz4; split_ifs with h
        · exact pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
        · norm_num
      have hnpow : (n : ℝ) ^ (-β₁) ≤ Z ^ (1 - β₁) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos, show (n : ℝ) ^ (-β₁) * (n : ℝ) = (n : ℝ) ^ (1 - β₁) by
          conv_rhs => rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]]
        exact Real.rpow_le_rpow (by linarith) hnZ (by linarith)
      calc fStar N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / Z)
          ≤ fStar N₁ χ₁ n * (n : ℝ) ^ (-β₁) * 1 :=
            mul_le_mul_of_nonneg_left hr_le (mul_nonneg (fStar_nonneg N₁ χ₁ hχ₁2 n) (Real.rpow_nonneg hn_pos.le _))
        _ ≤ fStar N₁ χ₁ n * (Z ^ (1 - β₁) / (n : ℝ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hnpow (fStar_nonneg N₁ χ₁ hχ₁2 n)
        _ = Z ^ (1 - β₁) * (fStar N₁ χ₁ n / (n : ℝ)) := by ring
    calc S₁ ≤ ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, Z ^ (1 - β₁) * (fStar N₁ χ₁ n / (n : ℝ)) := Finset.sum_le_sum hterm
      _ = Z ^ (1 - β₁) * ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, fStar N₁ χ₁ n / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ Z ^ (1 - β₁) * selbergS ⌊Z⌋₊ N₁ χ₁ :=
          mul_le_mul_of_nonneg_left (sum_fStar_div_le_selbergS_all χ₁ hχ₁2) (Real.rpow_nonneg hZ_pos.le _)
  have hR₁_ub : R₁ ≤ selbergS ⌊Z⌋₊ N₁ χ₁ + 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) := by
    have hmul : R₁ * Z ^ (1 - β₁) ≤ Z ^ (1 - β₁) * selbergS ⌊Z⌋₊ N₁ χ₁ + 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) := by
      linarith [(abs_le.mp hmain).1, hS₁_ub]
    have hdiv := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hZ_pos.le (-(1 - β₁)))
    have hZc : Z ^ (1 - β₁) * Z ^ (-(1 - β₁)) = 1 := by rw [← Real.rpow_add hZ_pos, add_neg_cancel, Real.rpow_zero]
    have hZ_term : Z ^ (1 - β₁) * selbergS ⌊Z⌋₊ N₁ χ₁ * Z ^ (-(1 - β₁)) = selbergS ⌊Z⌋₊ N₁ χ₁ := by
      rw [mul_right_comm, hZc, one_mul]
    rw [mul_assoc R₁, hZc, mul_one, add_mul, hZ_term] at hdiv
    have herr_le : 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) * Z ^ (-(1 - β₁)) ≤
        200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) :=
      mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hZ.le (by linarith))
    linarith
  exact ⟨hmain, by linarith [(abs_le.mp hmain).2, hS₁_lb, show σ_L = 1 / 2 - β₁ from rfl], hR₁_ub⟩

end

end

#print axioms mellin_tail_poly_bd
#print axioms dslope_LFunction_diff
#print axioms riesz4_euler_prod_diff
#print axioms shift1_fStar_residue_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronShift1LowerBoundEngine
