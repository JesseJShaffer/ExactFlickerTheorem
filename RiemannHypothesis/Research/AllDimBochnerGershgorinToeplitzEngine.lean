module

public import RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine
public import RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine

@[expose] public section

/-!
# `GRH34` (Lane S3, Part 1): All-Dimension Bochner-Fourier & Gershgorin Toeplitz Engine

Provides dimension-universal (`∀ M : ℕ`) Bochner & Gershgorin spectral foundations:
1. Gabor overlap matrix `gaborOverlapMatrix` (`gaussOverlapMatrix M α_w t = G_M(1/(8α_w), t)`)
   and real-symmetric complex lift `real_symm_complexLift_quadForm_and_positivity`;
2. `allDim_bochner_cosSum_and_cosIntegral_posSemidef`: unconditional `PosSemidef` for finite
   nonnegative cosine sums & nonnegative integrable symbols, strict `PosDef` for strictly positive
   continuous symbols on injective nodes, and the arithmetic-grid Rayleigh floor `c₀ / Δt`;
3. `allDim_gaborOverlap_bochner_posDef_and_rayleigh_floor`: exact Gaussian Fourier inversion,
   all-`M` `PosSemidef`/`PosDef`, and Rayleigh floor `(1/Δt) * √(π/α) * exp(-π^2/(4 α Δt^2))`;
4. `allDim_gershgorin_diagDom_posDef` and `allDim_separatedGrid_gershgorin_and_uniform_schur`:
   all-`M` Gershgorin diagonal dominance (`offdiag_row_sum < diag_min`), `α * Δt^2 > log 3` criterion,
   and uniform all-`M` Schur ceiling `gaborUniformSchurInf`.
-/

/-- Symmetric Gabor Gaussian overlap matrix `G_M(α, t)_{j,k} = exp(-α (t_j - t_k)^2)`. -/
public noncomputable def gaborOverlapMatrix (M : ℕ) (α : ℝ) (t : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j k => Real.exp (-α * (t j - t k) ^ 2)

/-- Positive Bochner Fourier symbol `f_hat(ξ) = √(π/α) * exp(-ξ^2 / (4 α))`. -/
public noncomputable def gaborBochnerSymbol (α ξ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / α) * Real.exp (-(ξ ^ 2) / (4 * α))

/-- All-dimension single-band Bochner Rayleigh floor `(1/Δt) * √(π/α) * exp(-π^2 / (4 α Δt^2))`. -/
public noncomputable def gaborBochnerRayleighFloor (α Δt : ℝ) : ℝ :=
  (1 / Δt) * Real.sqrt (Real.pi / α) * Real.exp (-Real.pi ^ 2 / (4 * α * Δt ^ 2))

/-- Real cosine-sum Toeplitz/Gram matrix `K_{j,k} = ∑_{r ∈ S} w_r cos((t_j - t_k) ξ_r)`. -/
public noncomputable def bochnerCosSumMatrix {ι : Type*} (S : Finset ι) (w ξ : ι → ℝ)
    (M : ℕ) (t : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j k => ∑ r ∈ S, w r * Real.cos ((t j - t k) * ξ r)

/-- Real Bochner cosine-integral matrix `(1 / 2π) ∫ f_hat(ξ) cos((t_j - t_k) ξ) dξ`. -/
public noncomputable def bochnerCosIntegralMatrix (fHat : ℝ → ℝ) (M : ℕ) (t : Fin M → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun j k => (1 / (2 * Real.pi)) * ∫ ξ : ℝ, fHat ξ * Real.cos ((t j - t k) * ξ)

/-- Exact scale match between `gaussOverlapMatrix` and `gaborOverlapMatrix`. -/
public theorem gaussOverlapMatrix_eq_gaborOverlapMatrix (M : ℕ) (α_w : ℝ) (t : Fin M → ℝ) :
    gaussOverlapMatrix M α_w t = gaborOverlapMatrix M (1 / (8 * α_w)) t := by
  ext j k; simp only [gaussOverlapMatrix, gaborOverlapMatrix, Matrix.of_apply]; congr 1; ring

private lemma hermitian_dotProduct_im_zero_loc {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (c : Fin M → ℂ) : (star c ⬝ᵥ A.mulVec c).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  change (starRingEnd ℂ) (∑ j : Fin M, star c j * ∑ k : Fin M, A j k * c k) =
    ∑ j : Fin M, star c j * ∑ k : Fin M, A j k * c k
  simp only [map_sum, map_mul, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hij : starRingEnd ℂ (A k j) = A j k := congrFun (congrFun hA.eq j) k
  have hc : starRingEnd ℂ (star (c k)) = c k := star_star (c k)
  have hj : star (c j) = starRingEnd ℂ (c j) := rfl
  rw [hij, hc, hj]; ring

/-- Lifting a real symmetric matrix `A : Matrix (Fin M) (Fin M) ℝ` to `ℂ` preserves Hermiticity,
    splits the complex quadratic form into real + imaginary parts, and gives `PosSemidef`,
    `PosDef` (`↔`), and Rayleigh lower bounds across all `M`. -/
public theorem real_symm_complexLift_quadForm_and_positivity {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) :
    (A.map Complex.ofReal).IsHermitian ∧
    (∀ c : Fin M → ℂ,
      star c ⬝ᵥ (A.map Complex.ofReal).mulVec c =
        (((fun j => (c j).re) ⬝ᵥ A.mulVec (fun j => (c j).re) +
          (fun j => (c j).im) ⬝ᵥ A.mulVec (fun j => (c j).im) : ℝ) : ℂ)) ∧
    (A.PosSemidef → (A.map Complex.ofReal).PosSemidef) ∧
    ((A.map Complex.ofReal).PosDef ↔ A.PosDef) ∧
    (∀ δ : ℝ, (∀ x : Fin M → ℝ, δ * (∑ j : Fin M, x j ^ 2) ≤ star x ⬝ᵥ A.mulVec x) →
      ∀ c : Fin M → ℂ, δ * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ (A.map Complex.ofReal).mulVec c).re) := by
  have hAC_herm : (A.map Complex.ofReal).IsHermitian := by
    ext j k; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (by simpa using congrFun (congrFun hA.eq j) k)
  have hquad : ∀ c : Fin M → ℂ,
      star c ⬝ᵥ (A.map Complex.ofReal).mulVec c =
        (((fun j => (c j).re) ⬝ᵥ A.mulVec (fun j => (c j).re) +
          (fun j => (c j).im) ⬝ᵥ A.mulVec (fun j => (c j).im) : ℝ) : ℂ) := by
    intro c; apply Complex.ext
    · rw [Complex.ofReal_re]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsc : star (c j) = ((c j).re : ℂ) - ((c j).im : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [hsc]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.ofReal_im]; exact hermitian_dotProduct_im_zero_loc hAC_herm c
  refine ⟨hAC_herm, hquad, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro hpsd; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAC_herm fun c => ?_
    rw [hquad c, Complex.le_def, Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
    exact ⟨add_nonneg (hpsd.dotProduct_mulVec_nonneg _) (hpsd.dotProduct_mulVec_nonneg _), rfl⟩
  · intro hpdC; refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx => ?_
    have hxC : (fun j => (x j : ℂ)) ≠ 0 := fun h0 =>
      hx (funext fun j => Complex.ofReal_eq_zero.mp (congrFun h0 j))
    have hlt := (Complex.lt_def.mp (hpdC.dotProduct_mulVec_pos hxC)).1
    have hq := hquad (fun j => (x j : ℂ))
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hq
    rw [hq, show (fun j : Fin M => (0 : ℝ)) = 0 from rfl, mulVec_zero, dotProduct_zero, add_zero,
      Complex.ofReal_re] at hlt
    simpa [star_trivial] using hlt
  · intro hpd; refine Matrix.PosDef.of_dotProduct_mulVec_pos hAC_herm fun c hc => ?_
    rw [hquad c, Complex.lt_def, Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
    have hxy : (fun j => (c j).re) ≠ 0 ∨ (fun j => (c j).im) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hc (funext fun j => Complex.ext (congrFun hboth.1 j) (congrFun hboth.2 j))
    rcases hxy with hx | hy
    · exact ⟨add_pos_of_pos_of_nonneg (hpd.dotProduct_mulVec_pos hx) (hpd.posSemidef.dotProduct_mulVec_nonneg _), rfl⟩
    · exact ⟨add_pos_of_nonneg_of_pos (hpd.posSemidef.dotProduct_mulVec_nonneg _) (hpd.dotProduct_mulVec_pos hy), rfl⟩
  · intro δ hray c; rw [hquad c, Complex.ofReal_re]
    have hx := hray (fun j => (c j).re); have hy := hray (fun j => (c j).im)
    have hsq : ∀ j : Fin M, ‖c j‖ ^ 2 = (c j).re ^ 2 + (c j).im ^ 2 := fun j => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp_rw [star_trivial] at hx hy; simp_rw [hsq, Finset.sum_add_distrib, mul_add]; linarith

private lemma exp_linear_indep_of_injective :
    ∀ (M : ℕ) (t : Fin M → ℝ) (c : Fin M → ℂ), Function.Injective t →
      (∀ ξ : ℝ, ∑ j : Fin M, c j * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ)) = 0) → c = 0 := by
  intro M; induction M with
  | zero => intro _ _ _ _; exact funext fun j => Fin.elim0 j
  | succ n ih =>
    intro t c ht hsum
    have hshift : ∀ ξ : ℝ,
        c 0 + ∑ j : Fin n, c j.succ * Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ : ℂ)) = 0 := by
      intro ξ
      have h0 := congrArg (· * Complex.exp (-(Complex.I * (t 0 : ℂ) * (ξ : ℂ)))) (hsum ξ)
      rw [zero_mul, Finset.sum_mul, Fin.sum_univ_succ] at h0
      rw [← h0]; congr 1
      · rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun j _ => ?_
        symm; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hderiv_zero : ∀ ξ₀ : ℝ,
        ∑ j : Fin n, (c j.succ * (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ₀ : ℂ)) = 0 := by
      intro ξ₀
      have hterm : ∀ j : Fin n, HasDerivAt
          (fun ξ : ℝ => c j.succ * Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ : ℂ)))
          ((c j.succ * (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ₀ : ℂ))) ξ₀ := fun j => by
        have hlin : HasDerivAt (fun ξ : ℝ => Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ : ℂ))
            (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ)) ξ₀ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ₀)).const_mul
            (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ))
        convert (hlin.cexp).const_mul (c j.succ) using 1; ring
      have hsum_d : HasDerivAt
          (fun ξ : ℝ => c 0 + ∑ j : Fin n, c j.succ * Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ : ℂ)))
          (∑ j : Fin n, (c j.succ * (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ₀ : ℂ))) ξ₀ := by
        simpa using (hasDerivAt_const ξ₀ (c 0)).fun_add (HasDerivAt.fun_sum fun j _ => hterm j)
      have hfun_z : (fun ξ : ℝ => c 0 + ∑ j : Fin n, c j.succ *
          Complex.exp (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) * (ξ : ℂ))) = fun _ => 0 := funext hshift
      rw [hfun_z] at hsum_d
      exact hsum_d.unique (hasDerivAt_const ξ₀ (0 : ℂ))
    have ht' : Function.Injective (fun j : Fin n => t j.succ - t 0) := fun a b hab =>
      Fin.succ_injective _ (ht (by linarith))
    have hc' := ih (fun j : Fin n => t j.succ - t 0)
      (fun j : Fin n => c j.succ * (Complex.I * ((t j.succ - t 0 : ℝ) : ℂ))) ht' hderiv_zero
    have hc_succ : ∀ j : Fin n, c j.succ = 0 := fun j => by
      have hj := congrFun hc' j
      have hfac_ne : Complex.I * ((t j.succ - t 0 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h => Fin.succ_ne_zero j (ht h)))
      exact (mul_eq_zero.mp hj).resolve_right hfac_ne
    have hc0 : c 0 = 0 := by
      have hz := hshift 0; simp only [hc_succ, zero_mul, Finset.sum_const_zero, add_zero] at hz; exact hz
    ext j; exact Fin.cases hc0 hc_succ j

private lemma normSq_exp_sum_eq_cos_sum {M : ℕ} (t : Fin M → ℝ) (x : Fin M → ℝ) (ξ : ℝ) :
    ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2 =
      ∑ j : Fin M, ∑ k : Fin M, (x j * x k) * Real.cos ((t j - t k) * ξ) := by
  have hsplit : ∀ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ)) =
      ((x j * Real.cos (t j * ξ) : ℝ) : ℂ) + ((x j * Real.sin (t j * ξ) : ℝ) : ℂ) * Complex.I := fun j => by
    rw [show Complex.I * (t j : ℂ) * (ξ : ℂ) = ((t j * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    push_cast; ring
  have hre : (∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))).re =
      ∑ j : Fin M, x j * Real.cos (t j * ξ) := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [hsplit j]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have him : (∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))).im =
      ∑ j : Fin M, x j * Real.sin (t j * ξ) := by
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [hsplit j]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, sq, sq,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (t j - t k) * ξ = t j * ξ - t k * ξ by ring, Real.cos_sub]; ring

private lemma integrable_bochner_energy {fHat : ℝ → ℝ} (hf_int : Integrable fHat)
    {M : ℕ} (t : Fin M → ℝ) (x : Fin M → ℝ) :
    Integrable (fun ξ : ℝ =>
      fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2) := by
  have hcongr : (fun ξ : ℝ =>
      fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2) =
      fun ξ : ℝ => ∑ j : Fin M, ∑ k : Fin M, (x j * x k) * (fHat ξ * Real.cos ((t j - t k) * ξ)) :=
    funext fun ξ => by
      rw [normSq_exp_sum_eq_cos_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  rw [hcongr]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
    integrable_finsetSum Finset.univ fun k _ =>
      (hf_int.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)).const_mul _

private lemma intervalIntegral_cos_grid {m : ℤ} {Δt : ℝ} (hΔ : 0 < Δt) :
    ∫ ξ in (-Real.pi / Δt)..(Real.pi / Δt), Real.cos ((m : ℝ) * Δt * ξ) =
      if m = 0 then 2 * Real.pi / Δt else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hc_ne : (m : ℝ) * Δt ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) hΔ.ne'
    have hd : ∀ ξ ∈ Set.uIcc (-Real.pi / Δt) (Real.pi / Δt),
        HasDerivAt (fun u : ℝ => Real.sin ((m : ℝ) * Δt * u) / ((m : ℝ) * Δt))
          (Real.cos ((m : ℝ) * Δt * ξ)) ξ := fun ξ _ => by
      have h1 := ((hasDerivAt_id' ξ).const_mul ((m : ℝ) * Δt)).sin.div_const ((m : ℝ) * Δt)
      convert h1 using 1; field_simp [hc_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hhi : (m : ℝ) * Δt * (Real.pi / Δt) = (m : ℝ) * Real.pi := by field_simp [hΔ.ne']
    have hlo : (m : ℝ) * Δt * (-Real.pi / Δt) = -((m : ℝ) * Real.pi) := by field_simp [hΔ.ne']
    rw [hhi, hlo, Real.sin_neg, Real.sin_int_mul_pi]; simp

private lemma bochnerCosSum_posSemidef {ι : Type*} (S : Finset ι) (w ξ : ι → ℝ)
    (hw : ∀ r ∈ S, 0 ≤ w r) (M : ℕ) (t : Fin M → ℝ) :
    (bochnerCosSumMatrix S w ξ M t).PosSemidef ∧
    ((bochnerCosSumMatrix S w ξ M t).map Complex.ofReal).PosSemidef := by
  have hsymm : (bochnerCosSumMatrix S w ξ M t).IsHermitian := by
    ext j k; simp only [Matrix.conjTranspose_apply, star_trivial, bochnerCosSumMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (t k - t j) * ξ r = -((t j - t k) * ξ r) by ring, Real.cos_neg]
  have hpsd : (bochnerCosSumMatrix S w ξ M t).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x => ?_
    have hquad : star x ⬝ᵥ (bochnerCosSumMatrix S w ξ M t).mulVec x =
        ∑ r ∈ S, w r * ((∑ j : Fin M, x j * Real.cos (t j * ξ r)) ^ 2 +
          (∑ j : Fin M, x j * Real.sin (t j * ξ r)) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, bochnerCosSumMatrix, Matrix.of_apply, Finset.mul_sum]
      calc ∑ j : Fin M, ∑ k : Fin M, x j * ((∑ r ∈ S, w r * Real.cos ((t j - t k) * ξ r)) * x k)
          = ∑ j : Fin M, ∑ k : Fin M, ∑ r ∈ S, x j * (w r * Real.cos ((t j - t k) * ξ r)) * x k :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ j : Fin M, ∑ r ∈ S, ∑ k : Fin M, x j * (w r * Real.cos ((t j - t k) * ξ r)) * x k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ S, ∑ j : Fin M, ∑ k : Fin M, x j * (w r * Real.cos ((t j - t k) * ξ r)) * x k :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by
            rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [show (t j - t k) * ξ r = t j * ξ r - t k * ξ r by ring, Real.cos_sub]; ring
    rw [hquad]; exact Finset.sum_nonneg fun r hr => mul_nonneg (hw r hr) (by positivity)
  exact ⟨hpsd, (real_symm_complexLift_quadForm_and_positivity hsymm).2.2.1 hpsd⟩

private lemma bochnerCosIntegral_symm_quad_psd (fHat : ℝ → ℝ) (hf_int : Integrable fHat)
    (hf_nn : ∀ ξ : ℝ, 0 ≤ fHat ξ) (M : ℕ) (t : Fin M → ℝ) :
    (bochnerCosIntegralMatrix fHat M t).IsHermitian ∧
    (∀ x : Fin M → ℝ, star x ⬝ᵥ (bochnerCosIntegralMatrix fHat M t).mulVec x =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ,
        fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2) ∧
    (bochnerCosIntegralMatrix fHat M t).PosSemidef ∧
    ((bochnerCosIntegralMatrix fHat M t).map Complex.ofReal).PosSemidef := by
  have hsymm : (bochnerCosIntegralMatrix fHat M t).IsHermitian := by
    ext j k; simp only [Matrix.conjTranspose_apply, star_trivial, bochnerCosIntegralMatrix, Matrix.of_apply]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [show (t k - t j) * ξ = -((t j - t k) * ξ) by ring, Real.cos_neg]
  have hint_jk : ∀ j k : Fin M, Integrable (fun ξ : ℝ => fHat ξ * Real.cos ((t j - t k) * ξ)) := fun j k =>
    hf_int.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hquad : ∀ x : Fin M → ℝ, star x ⬝ᵥ (bochnerCosIntegralMatrix fHat M t).mulVec x =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ,
        fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2 := by
    intro x
    have hexp_pt : ∀ ξ : ℝ,
        fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2 =
          ∑ j : Fin M, ∑ k : Fin M, (x j * x k) * (fHat ξ * Real.cos ((t j - t k) * ξ)) := fun ξ => by
      rw [normSq_exp_sum_eq_cos_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp_pt]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => (hint_jk j k).const_mul _, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, star_trivial, bochnerCosIntegralMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ => (hint_jk j k).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [MeasureTheory.integral_const_mul]; ring
  have hpsd : (bochnerCosIntegralMatrix fHat M t).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x => ?_
    rw [hquad x]
    exact mul_nonneg (by positivity [Real.pi_pos])
      (MeasureTheory.integral_nonneg fun ξ => mul_nonneg (hf_nn ξ) (sq_nonneg _))
  exact ⟨hsymm, hquad, hpsd, (real_symm_complexLift_quadForm_and_positivity hsymm).2.2.1 hpsd⟩

/-- **Theorem 1 (`GRH34.1` — All-Dimension Bochner Cosine-Sum & Cosine-Integral Positivity):**
    For EVERY dimension `M : ℕ` and arbitrary nodes `t : Fin M → ℝ`:
    1. Finite nonnegative cosine sums `bochnerCosSumMatrix S w ξ M t` are `PosSemidef` (`ℝ` & `ℂ`);
    2. Nonnegative integrable symbols `fHat` yield `bochnerCosIntegralMatrix fHat M t` `PosSemidef` (`ℝ` & `ℂ`);
    3. Strictly positive continuous integrable `fHat` on injective `t` yields `PosDef` (`ℝ` & `ℂ`);
    4. Uniform arithmetic grids `t j = t₀ + j * Δt` (`Δt > 0`) with `c₀ ≤ fHat` on `[-π/Δt, π/Δt]`
       satisfy the dimension-independent Rayleigh floor `c₀ / Δt` and strict `PosDef`. -/
public theorem allDim_bochner_cosSum_and_cosIntegral_posSemidef :
    (∀ {ι : Type*} (S : Finset ι) (w ξ : ι → ℝ), (∀ r ∈ S, 0 ≤ w r) →
      ∀ (M : ℕ) (t : Fin M → ℝ),
        (bochnerCosSumMatrix S w ξ M t).PosSemidef ∧
        ((bochnerCosSumMatrix S w ξ M t).map Complex.ofReal).PosSemidef) ∧
    (∀ (fHat : ℝ → ℝ), Integrable fHat → (∀ ξ : ℝ, 0 ≤ fHat ξ) →
      ∀ (M : ℕ) (t : Fin M → ℝ),
        (bochnerCosIntegralMatrix fHat M t).IsHermitian ∧
        (∀ x : Fin M → ℝ, star x ⬝ᵥ (bochnerCosIntegralMatrix fHat M t).mulVec x =
          (1 / (2 * Real.pi)) * ∫ ξ : ℝ,
            fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2) ∧
        (bochnerCosIntegralMatrix fHat M t).PosSemidef ∧
        ((bochnerCosIntegralMatrix fHat M t).map Complex.ofReal).PosSemidef) ∧
    (∀ (fHat : ℝ → ℝ), Continuous fHat → Integrable fHat → (∀ ξ : ℝ, 0 < fHat ξ) →
      ∀ (M : ℕ) (t : Fin M → ℝ), Function.Injective t →
        (bochnerCosIntegralMatrix fHat M t).PosDef ∧
        ((bochnerCosIntegralMatrix fHat M t).map Complex.ofReal).PosDef) ∧
    (∀ (fHat : ℝ → ℝ), Continuous fHat → Integrable fHat → (∀ ξ : ℝ, 0 ≤ fHat ξ) →
      ∀ {Δt c₀ : ℝ}, 0 < Δt → 0 < c₀ →
        (∀ ξ ∈ Set.Icc (-Real.pi / Δt) (Real.pi / Δt), c₀ ≤ fHat ξ) →
        ∀ (M : ℕ) (t₀ : ℝ),
          let t : Fin M → ℝ := fun j => t₀ + (j : ℝ) * Δt
          (∀ x : Fin M → ℝ, (c₀ / Δt) * (∑ j : Fin M, x j ^ 2) ≤
            star x ⬝ᵥ (bochnerCosIntegralMatrix fHat M t).mulVec x) ∧
          (∀ c : Fin M → ℂ, (c₀ / Δt) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
            (star c ⬝ᵥ ((bochnerCosIntegralMatrix fHat M t).map Complex.ofReal).mulVec c).re) ∧
          (bochnerCosIntegralMatrix fHat M t).PosDef ∧
          ((bochnerCosIntegralMatrix fHat M t).map Complex.ofReal).PosDef) := by
  refine ⟨fun S w ξ hw M t => bochnerCosSum_posSemidef S w ξ hw M t,
    fun fHat hf_int hf_nn M t => bochnerCosIntegral_symm_quad_psd fHat hf_int hf_nn M t, ?_, ?_⟩
  · intro fHat hf_cont hf_int hf_pos M t ht
    obtain ⟨hsymm, hquad, _, _⟩ := bochnerCosIntegral_symm_quad_psd fHat hf_int (fun ξ => (hf_pos ξ).le) M t
    have hpd : (bochnerCosIntegralMatrix fHat M t).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
      have hnn : 0 ≤ star x ⬝ᵥ (bochnerCosIntegralMatrix fHat M t).mulVec x := by
        rw [hquad x]; exact mul_nonneg (by positivity [Real.pi_pos])
          (MeasureTheory.integral_nonneg fun ξ => mul_nonneg (hf_pos ξ).le (sq_nonneg _))
      refine lt_of_le_of_ne hnn (fun h0 => hx ?_)
      rw [hquad x] at h0
      have hint0 : ∫ ξ : ℝ,
          fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2 = 0 :=
        (mul_eq_zero.mp h0.symm).resolve_left (by positivity [Real.pi_pos])
      have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (fun ξ => mul_nonneg (hf_pos ξ).le (sq_nonneg _)) (integrable_bochner_energy hf_int t x)).mp hint0
      have hcont_E : Continuous (fun ξ : ℝ =>
          fHat ξ * ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2) := by
        fun_prop
      have hpt0 := congrFun ((hcont_E.ae_eq_iff_eq volume continuous_zero).mp hae0)
      have hsum0 : ∀ ξ : ℝ, ∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ)) = 0 :=
        fun ξ => norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hpt0 ξ)).resolve_left (hf_pos ξ).ne'))
      exact funext fun j => Complex.ofReal_eq_zero.mp
        (congrFun (exp_linear_indep_of_injective M t (fun j => (x j : ℂ)) ht hsum0) j)
    exact ⟨hpd, (real_symm_complexLift_quadForm_and_positivity hsymm).2.2.2.1.mpr hpd⟩
  · intro fHat hf_cont hf_int hf_nn Δt c₀ hΔ hc₀ hc_band M t₀
    dsimp only
    set t : Fin M → ℝ := fun j => t₀ + (j : ℝ) * Δt
    obtain ⟨hsymm, hquad, _, _⟩ := bochnerCosIntegral_symm_quad_psd fHat hf_int hf_nn M t
    have hrayR : ∀ x : Fin M → ℝ,
        (c₀ / Δt) * (∑ j : Fin M, x j ^ 2) ≤ star x ⬝ᵥ (bochnerCosIntegralMatrix fHat M t).mulVec x := by
      intro x
      let E : ℝ → ℝ := fun ξ => ‖∑ j : Fin M, (x j : ℂ) * Complex.exp (Complex.I * (t j : ℂ) * (ξ : ℂ))‖ ^ 2
      have hE_cont : Continuous E := by dsimp only [E]; fun_prop
      have hband_le : ∫ ξ in Set.Icc (-Real.pi / Δt) (Real.pi / Δt), c₀ * E ξ ≤
          ∫ ξ in Set.Icc (-Real.pi / Δt) (Real.pi / Δt), fHat ξ * E ξ :=
        MeasureTheory.setIntegral_mono_on (hE_cont.const_mul c₀).continuousOn.integrableOn_Icc
          (hf_cont.mul hE_cont).continuousOn.integrableOn_Icc measurableSet_Icc
          fun ξ hξ => mul_le_mul_of_nonneg_right (hc_band ξ hξ) (sq_nonneg _)
      have hset_le : ∫ ξ in Set.Icc (-Real.pi / Δt) (Real.pi / Δt), fHat ξ * E ξ ≤ ∫ ξ : ℝ, fHat ξ * E ξ :=
        MeasureTheory.setIntegral_le_integral (integrable_bochner_energy hf_int t x)
          (Eventually.of_forall fun ξ => mul_nonneg (hf_nn ξ) (sq_nonneg _))
      have hE_band : ∫ ξ in Set.Icc (-Real.pi / Δt) (Real.pi / Δt), c₀ * E ξ =
          c₀ * ((2 * Real.pi / Δt) * ∑ j : Fin M, x j ^ 2) := by
        have hle_ab : -Real.pi / Δt ≤ Real.pi / Δt := by
          have : 0 ≤ Real.pi / Δt := by positivity [Real.pi_pos]
          linarith [show -Real.pi / Δt = -(Real.pi / Δt) by ring]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hle_ab]
        congr 1
        have hcongr : (fun ξ : ℝ => E ξ) =
            fun ξ : ℝ => ∑ j : Fin M, ∑ k : Fin M, (x j * x k) * Real.cos (((j : ℤ) - (k : ℤ) : ℝ) * Δt * ξ) :=
          funext fun ξ => by
            dsimp only [E]; rw [normSq_exp_sum_eq_cos_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            congr 2; dsimp only [t]; push_cast; ring
        rw [hcongr, intervalIntegral.integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        calc ∑ j : Fin M, ∫ ξ in (-Real.pi / Δt)..(Real.pi / Δt),
                ∑ k : Fin M, (x j * x k) * Real.cos (((j : ℤ) - (k : ℤ) : ℝ) * Δt * ξ)
            = ∑ j : Fin M, ∑ k : Fin M, (x j * x k) *
                ∫ ξ in (-Real.pi / Δt)..(Real.pi / Δt), Real.cos (((j : ℤ) - (k : ℤ) : ℝ) * Δt * ξ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
              exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
          _ = ∑ j : Fin M, ∑ k : Fin M, (x j * x k) *
                (if ((j : ℤ) - (k : ℤ)) = 0 then 2 * Real.pi / Δt else 0) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [show ((j : ℤ) - (k : ℤ) : ℝ) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) by push_cast; rfl,
                intervalIntegral_cos_grid hΔ]
          _ = (2 * Real.pi / Δt) * ∑ j : Fin M, x j ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              have hite : ∀ k : Fin M, (if (j : ℤ) - (k : ℤ) = 0 then 2 * Real.pi / Δt else 0) =
                  if k = j then 2 * Real.pi / Δt else 0 := fun k => by
                congr 1; simp [sub_eq_zero, Fin.ext_iff, eq_comm]
              simp_rw [hite, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [hquad x]
      have hmul := mul_le_mul_of_nonneg_left (hband_le.trans hset_le) (by positivity [Real.pi_pos] : 0 ≤ 1 / (2 * Real.pi))
      rw [hE_band] at hmul; refine hmul.trans_eq' ?_; field_simp [Real.pi_pos.ne', hΔ.ne']
    have hrayC := (real_symm_complexLift_quadForm_and_positivity hsymm).2.2.2.2 (c₀ / Δt) hrayR
    have hpdR : (bochnerCosIntegralMatrix fHat M t).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
      have hx2 : 0 < ∑ j : Fin M, x j ^ 2 := by
        by_contra hle; push Not at hle
        exact hx (funext fun j => sq_eq_zero_iff.mp (le_antisymm (le_trans
          (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle)
          (sq_nonneg _)))
      exact lt_of_lt_of_le (mul_pos (div_pos hc₀ hΔ) hx2) (hrayR x)
    exact ⟨hrayR, hrayC, hpdR, (real_symm_complexLift_quadForm_and_positivity hsymm).2.2.2.1.mpr hpdR⟩

/-- **Theorem 2 (`GRH34.2` — Gabor Gaussian Overlap All-Dimension Bochner Positivity & Rayleigh Floor):**
    For ALL `α > 0`: exact Gaussian Fourier inversion, `gaborOverlapMatrix M α t = bochnerCosIntegralMatrix`,
    all-`M` `PosSemidef`/`PosDef`, and arithmetic-grid `gaborBochnerRayleighFloor α Δt > 0` `PosDef`. -/
public theorem allDim_gaborOverlap_bochner_posDef_and_rayleigh_floor {α : ℝ} (hα : 0 < α) :
    (∀ ξ : ℝ, 0 < gaborBochnerSymbol α ξ) ∧
    Continuous (gaborBochnerSymbol α) ∧
    Integrable (gaborBochnerSymbol α) ∧
    (∀ x : ℝ, Real.exp (-α * x ^ 2) = (1 / (2 * Real.pi)) * ∫ ξ : ℝ, gaborBochnerSymbol α ξ * Real.cos (x * ξ)) ∧
    (∀ (M : ℕ) (t : Fin M → ℝ),
      gaborOverlapMatrix M α t = bochnerCosIntegralMatrix (gaborBochnerSymbol α) M t ∧
      (gaborOverlapMatrix M α t).PosSemidef ∧
      ((gaborOverlapMatrix M α t).map Complex.ofReal).PosSemidef ∧
      (Function.Injective t →
        (gaborOverlapMatrix M α t).PosDef ∧ ((gaborOverlapMatrix M α t).map Complex.ofReal).PosDef)) ∧
    (∀ {Δt : ℝ}, 0 < Δt → ∀ (M : ℕ) (t₀ : ℝ),
      let t : Fin M → ℝ := fun j => t₀ + (j : ℝ) * Δt
      0 < gaborBochnerRayleighFloor α Δt ∧
      (∀ c : Fin M → ℂ, gaborBochnerRayleighFloor α Δt * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ ((gaborOverlapMatrix M α t).map Complex.ofReal).mulVec c).re) ∧
      (gaborOverlapMatrix M α t).PosDef ∧
      ((gaborOverlapMatrix M α t).map Complex.ofReal).PosDef) := by
  have hsym_pos : ∀ ξ : ℝ, 0 < gaborBochnerSymbol α ξ := fun ξ => by unfold gaborBochnerSymbol; positivity [Real.pi_pos]
  have hsym_cont : Continuous (gaborBochnerSymbol α) := by unfold gaborBochnerSymbol; fun_prop
  have hb_pos : 0 < 1 / (4 * α) := by positivity
  have hsym_int : Integrable (gaborBochnerSymbol α) := by
    refine ((integrable_exp_neg_mul_sq hb_pos).const_mul (Real.sqrt (Real.pi / α))).congr
      (Eventually.of_forall fun ξ => ?_)
    dsimp only; unfold gaborBochnerSymbol; rw [show -(1 / (4 * α)) * ξ ^ 2 = -(ξ ^ 2) / (4 * α) by ring]
  have hinv : ∀ x : ℝ, Real.exp (-α * x ^ 2) =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, gaborBochnerSymbol α ξ * Real.cos (x * ξ) := by
    intro x; set b : ℂ := ((1 / (4 * α) : ℝ) : ℂ)
    have hbC : 0 < b.re := by simpa [b] using hb_pos
    have hre_int : Integrable (fun ξ : ℝ => Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        Complex.exp (-b * (ξ : ℂ) ^ 2)) := by
      refine (integrable_cexp_quadratic hbC (Complex.I * (x : ℂ)) 0).congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [← Complex.exp_add]; congr 1; ring
    have hre := congrArg Complex.re (fourierIntegral_gaussian hbC (x : ℂ))
    have hre_pull : (∫ ξ : ℝ, (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * Complex.exp (-b * (ξ : ℂ) ^ 2)).re) =
        (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * Complex.exp (-b * (ξ : ℂ) ^ 2)).re :=
      _root_.integral_re hre_int
    rw [← hre_pull] at hre
    have hpt_re : ∀ ξ : ℝ, (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        Complex.exp (-b * (ξ : ℂ) ^ 2)).re = Real.exp (-(ξ ^ 2) / (4 * α)) * Real.cos (x * ξ) := fun ξ => by
      have hex1 : Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) =
          ((Real.cos (x * ξ) : ℝ) : ℂ) + ((Real.sin (x * ξ) : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I]
      have hex2 : Complex.exp (-b * (ξ : ℂ) ^ 2) = ((Real.exp (-(ξ ^ 2) / (4 * α)) : ℝ) : ℂ) := by
        rw [show -b * (ξ : ℂ) ^ 2 = ((-(ξ ^ 2) / (4 * α) : ℝ) : ℂ) by dsimp only [b]; push_cast; ring,
          ← Complex.ofReal_exp]
      rw [hex1, hex2]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.mul_im]
      ring
    simp_rw [hpt_re] at hre
    have hrhs_re : ((Real.pi / b) ^ (1 / 2 : ℂ) * Complex.exp (-(x : ℂ) ^ 2 / (4 * b))).re =
        Real.sqrt (4 * Real.pi * α) * Real.exp (-α * x ^ 2) := by
      have hdiv : (Real.pi : ℂ) / b = ((4 * Real.pi * α : ℝ) : ℂ) := by dsimp only [b]; push_cast; field_simp [hα.ne']
      have hcpow : ((4 * Real.pi * α : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * Real.pi * α) : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity [Real.pi_pos])]; push_cast; rfl
      have hexp : Complex.exp (-(x : ℂ) ^ 2 / (4 * b)) = ((Real.exp (-α * x ^ 2) : ℝ) : ℂ) := by
        rw [show -(x : ℂ) ^ 2 / (4 * b) = ((-α * x ^ 2 : ℝ) : ℂ) by dsimp only [b]; push_cast; field_simp [hα.ne'],
          ← Complex.ofReal_exp]
      rw [hdiv, hcpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hrhs_re] at hre
    have hsqrt_prod : Real.sqrt (Real.pi / α) * Real.sqrt (4 * Real.pi * α) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (div_pos Real.pi_pos hα).le,
        show (Real.pi / α) * (4 * Real.pi * α) = (2 * Real.pi) ^ 2 by field_simp [hα.ne']; ring,
        Real.sqrt_sq (by positivity [Real.pi_pos])]
    have hpull : (1 / (2 * Real.pi)) * ∫ ξ : ℝ, gaborBochnerSymbol α ξ * Real.cos (x * ξ) =
        (Real.sqrt (Real.pi / α) / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (-(ξ ^ 2) / (4 * α)) * Real.cos (x * ξ) := by
      rw [show (fun ξ : ℝ => gaborBochnerSymbol α ξ * Real.cos (x * ξ)) =
          fun ξ : ℝ => Real.sqrt (Real.pi / α) * (Real.exp (-(ξ ^ 2) / (4 * α)) * Real.cos (x * ξ)) from
          funext fun ξ => by unfold gaborBochnerSymbol; ring, MeasureTheory.integral_const_mul]; ring
    rw [hpull, hre, show (Real.sqrt (Real.pi / α) / (2 * Real.pi)) * (Real.sqrt (4 * Real.pi * α) * Real.exp (-α * x ^ 2)) =
        (Real.sqrt (Real.pi / α) * Real.sqrt (4 * Real.pi * α)) / (2 * Real.pi) * Real.exp (-α * x ^ 2) by ring,
      hsqrt_prod, div_self (by positivity [Real.pi_pos]), one_mul]
  have hmat_eq : ∀ (M : ℕ) (t : Fin M → ℝ),
      gaborOverlapMatrix M α t = bochnerCosIntegralMatrix (gaborBochnerSymbol α) M t := fun M t => by
    ext j k; simp only [gaborOverlapMatrix, bochnerCosIntegralMatrix, Matrix.of_apply, hinv]
  refine ⟨hsym_pos, hsym_cont, hsym_int, hinv, fun M t => ?_, fun {Δt} hΔ M t₀ => ?_⟩
  · rw [hmat_eq M t]
    have hpsd := (allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1 (gaborBochnerSymbol α)
      hsym_int (fun ξ => (hsym_pos ξ).le) M t).2.2
    have hpd := allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.2.1 (gaborBochnerSymbol α)
      hsym_cont hsym_int hsym_pos M t
    exact ⟨rfl, hpsd.1, hpsd.2, hpd⟩
  · dsimp only
    set t : Fin M → ℝ := fun j => t₀ + (j : ℝ) * Δt
    set c₀ : ℝ := Real.sqrt (Real.pi / α) * Real.exp (-Real.pi ^ 2 / (4 * α * Δt ^ 2))
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity [Real.pi_pos]
    have hc_band : ∀ ξ ∈ Set.Icc (-Real.pi / Δt) (Real.pi / Δt), c₀ ≤ gaborBochnerSymbol α ξ := by
      intro ξ hξ
      have hξ_sq : ξ ^ 2 ≤ (Real.pi / Δt) ^ 2 := by
        rw [sq_le_sq, abs_of_pos (div_pos Real.pi_pos hΔ), abs_le]
        exact ⟨by linarith [hξ.1, show -(Real.pi / Δt) = -Real.pi / Δt by ring], hξ.2⟩
      have hexp_arg : -Real.pi ^ 2 / (4 * α * Δt ^ 2) ≤ -(ξ ^ 2) / (4 * α) := by
        have h1 : -((Real.pi / Δt) ^ 2) / (4 * α) ≤ -(ξ ^ 2) / (4 * α) :=
          div_le_div_of_nonneg_right (neg_le_neg hξ_sq) (by linarith)
        refine h1.trans_eq' ?_; field_simp [hα.ne', hΔ.ne']
      unfold gaborBochnerSymbol; dsimp only [c₀]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (Real.sqrt_nonneg _)
    have hres := allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.2.2 (gaborBochnerSymbol α)
      hsym_cont hsym_int (fun ξ => (hsym_pos ξ).le) hΔ hc₀_pos hc_band M t₀
    have hfloor_eq : c₀ / Δt = gaborBochnerRayleighFloor α Δt := by
      dsimp only [c₀]; unfold gaborBochnerRayleighFloor; ring
    rw [hmat_eq M t]
    exact ⟨hfloor_eq ▸ div_pos hc₀_pos hΔ, fun c => (hfloor_eq ▸ hres.2.1 c), hres.2.2.1, hres.2.2.2⟩

/-- Gershgorin diagonal-dominance row margin `(A j j).re - ∑ k ≠ j, ‖A j k‖`. -/
public noncomputable def gershgorinRowMargin {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (j : Fin M) : ℝ :=
  (A j j).re - ∑ k ∈ Finset.univ.erase j, ‖A j k‖

/-- Geometric Gershgorin margin `1 - 2 q / (1 - q)` (`q = exp(-α Δt^2)`). -/
public noncomputable def gaborGeomGershgorinMargin (α Δt : ℝ) : ℝ :=
  1 - 2 * Real.exp (-α * Δt ^ 2) / (1 - Real.exp (-α * Δt ^ 2))

/-- Dimension-independent all-`M` Schur row-sum ceiling `(1 + q) / (1 - q)` (`q = exp(-α Δt^2)`). -/
public noncomputable def gaborUniformSchurInf (α Δt : ℝ) : ℝ :=
  (1 + Real.exp (-α * Δt ^ 2)) / (1 - Real.exp (-α * Δt ^ 2))

/-- **Theorem 3 (`GRH34.3` — All-Dimension Gershgorin Diagonal-Dominance `PosDef`):** -/
public theorem allDim_gershgorin_diagDom_posDef :
    (∀ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ), A.IsHermitian →
      ∀ c : Fin M → ℂ, (∑ j : Fin M, gershgorinRowMargin A j * ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ A.mulVec c).re) ∧
    (∀ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ), A.IsHermitian →
      ∀ {δ : ℝ}, 0 < δ → (∀ j : Fin M, δ ≤ gershgorinRowMargin A j) →
        (∀ c : Fin M → ℂ, δ * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ A.mulVec c).re) ∧ A.PosDef) ∧
    (∀ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ), A.IsHermitian →
      (∀ j : Fin M, ∑ k ∈ Finset.univ.erase j, |A j k| < A j j) → A.PosDef) := by
  have hray : ∀ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ), A.IsHermitian →
      ∀ c : Fin M → ℂ, (∑ j : Fin M, gershgorinRowMargin A j * ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ A.mulVec c).re := by
    intro M A hA c
    have hdiag_im : ∀ j : Fin M, (A j j).im = 0 := fun j =>
      Complex.conj_eq_iff_im.mp (congrFun (congrFun hA.eq j) j)
    have hsymm_norm : ∀ j k : Fin M, ‖A k j‖ = ‖A j k‖ := fun j k => by
      have hkj : starRingEnd ℂ (A k j) = A j k := congrFun (congrFun hA.eq j) k
      rw [← hkj, Complex.norm_conj]
    have hdiag_term : ∀ j : Fin M, (star c j * (A j j * c j)).re = (A j j).re * ‖c j‖ ^ 2 := fun j => by
      have hAjj : A j j = ((A j j).re : ℂ) := Complex.ext rfl (hdiag_im j)
      have hsc : star c j * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        change starRingEnd ℂ (c j) * c j = _; rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
      rw [← mul_assoc, mul_comm (star c j) (A j j), mul_assoc, hsc, hAjj]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hoff_bound : ∀ j : Fin M, ∑ k ∈ Finset.univ.erase j, (star c j * (A j k * c k)).re ≥
        -(∑ k ∈ Finset.univ.erase j, ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) * ‖A j k‖) := fun j => by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hre : -(star c j * (A j k * c k)).re ≤ ‖star c j * (A j k * c k)‖ := by
        have := Complex.re_le_norm (-(star c j * (A j k * c k))); rwa [Complex.neg_re, norm_neg] at this
      have hnorm : ‖star c j * (A j k * c k)‖ = ‖c j‖ * ‖c k‖ * ‖A j k‖ := by
        rw [norm_mul, norm_mul]; change ‖star (c j)‖ * (‖A j k‖ * ‖c k‖) = _; rw [norm_star]; ring
      have ham : ‖c j‖ * ‖c k‖ * ‖A j k‖ ≤ ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) * ‖A j k‖ := by
        nlinarith [sq_nonneg (‖c j‖ - ‖c k‖), norm_nonneg (A j k)]
      linarith
    have hsplit : (star c ⬝ᵥ A.mulVec c).re =
        (∑ j : Fin M, (A j j).re * ‖c j‖ ^ 2) +
        ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, (star c j * (A j k * c k)).re := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hdiag_term j, ← Finset.add_sum_erase Finset.univ (fun k => (star c j * (A j k * c k)).re) (Finset.mem_univ j)]
    have hsum_off : ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) * ‖A j k‖ =
        ∑ j : Fin M, ‖c j‖ ^ 2 * ∑ k ∈ Finset.univ.erase j, ‖A j k‖ := by
      have hsplit2 : ∀ j : Fin M, ∑ k ∈ Finset.univ.erase j, ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) * ‖A j k‖ =
          (∑ k ∈ Finset.univ.erase j, (‖c j‖ ^ 2 / 2) * ‖A j k‖) +
          (∑ k ∈ Finset.univ.erase j, (‖c k‖ ^ 2 / 2) * ‖A j k‖) := fun j => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hsplit2, Finset.sum_add_distrib]
      have hswap : ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, (‖c k‖ ^ 2 / 2) * ‖A j k‖ =
          ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, (‖c j‖ ^ 2 / 2) * ‖A j k‖ := by
        have hif : ∀ f : Fin M → Fin M → ℝ, (∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, f j k) =
            ∑ j : Fin M, ∑ k : Fin M, (if k = j then 0 else f j k) := fun f =>
          Finset.sum_congr rfl fun j _ => by
            rw [← Finset.add_sum_erase Finset.univ (fun k => if k = j then 0 else f j k) (Finset.mem_univ j)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun k hk => ?_
            split_ifs with hkj
            · exact False.elim ((Finset.mem_erase.mp hk).1 hkj)
            · rfl
        rw [hif, hif, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 h1.symm)
        · exact False.elim (h1 h2.symm)
        · rw [hsymm_norm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul_sum : (∑ k ∈ Finset.univ.erase j, ‖c j‖ ^ 2 / 2 * ‖A j k‖) =
          (‖c j‖ ^ 2 / 2) * ∑ k ∈ Finset.univ.erase j, ‖A j k‖ := (Finset.mul_sum _ _ _).symm
      rw [hmul_sum]; ring
    have hge : -(∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, ((‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2) * ‖A j k‖) ≤
        ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, (star c j * (A j k * c k)).re := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ => hoff_bound j
    rw [hsum_off] at hge
    calc ∑ j : Fin M, gershgorinRowMargin A j * ‖c j‖ ^ 2
        = (∑ j : Fin M, (A j j).re * ‖c j‖ ^ 2) - ∑ j : Fin M, ‖c j‖ ^ 2 * ∑ k ∈ Finset.univ.erase j, ‖A j k‖ := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_; unfold gershgorinRowMargin; ring
      _ ≤ (star c ⬝ᵥ A.mulVec c).re := by rw [hsplit]; linarith
  have hpdC : ∀ {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ), A.IsHermitian →
      ∀ {δ : ℝ}, 0 < δ → (∀ j : Fin M, δ ≤ gershgorinRowMargin A j) →
        (∀ c : Fin M → ℂ, δ * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ A.mulVec c).re) ∧ A.PosDef := by
    intro M A hA δ hδ hmarg
    have hray_δ : ∀ c : Fin M → ℂ, δ * (∑ j : Fin M, ‖c j‖ ^ 2) ≤ (star c ⬝ᵥ A.mulVec c).re := fun c => by
      refine (hray A hA c).trans' ?_; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmarg j) (sq_nonneg _)
    refine ⟨hray_δ, Matrix.PosDef.of_dotProduct_mulVec_pos hA fun c hc => ?_⟩
    have hc_pos : 0 < ∑ j : Fin M, ‖c j‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact hc (funext fun j => norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le_trans
        (Finset.single_le_sum (f := fun i => ‖c i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hle)
        (sq_nonneg _))))
    rw [Complex.lt_def]
    exact ⟨lt_of_lt_of_le (mul_pos hδ hc_pos) (hray_δ c), (hermitian_dotProduct_im_zero_loc hA c).symm⟩
  refine ⟨hray, hpdC, fun {M} A hA hrow => ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · exact Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx => False.elim (hx (funext fun j => Fin.elim0 j))
  · have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    let m : Fin M → ℝ := fun j => A j j - ∑ k ∈ Finset.univ.erase j, |A j k|
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ m hne
    have hmarg : ∀ j : Fin M, m j₀ ≤ gershgorinRowMargin (A.map Complex.ofReal) j := fun j =>
      (hj₀ j (Finset.mem_univ j)).trans_eq (by
        unfold gershgorinRowMargin
        simp only [Matrix.map_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, m])
    exact (real_symm_complexLift_quadForm_and_positivity hA).2.2.2.1.mp
      (hpdC (A.map Complex.ofReal) (real_symm_complexLift_quadForm_and_positivity hA).1
        (sub_pos.mpr (hrow j₀)) hmarg).2

private lemma floor_bucket_dist_lt {Δt : ℝ} (hΔ : 0 < Δt) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : Nat.floor (u / Δt) = Nat.floor (v / Δt)) : |u - v| < Δt := by
  set m : ℕ := Nat.floor (u / Δt)
  have ha1 : (m : ℝ) ≤ u / Δt := Nat.floor_le (div_nonneg hu hΔ.le)
  have ha2 : u / Δt < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb1 : (m : ℝ) ≤ v / Δt := hf.symm ▸ Nat.floor_le (div_nonneg hv hΔ.le)
  have hb2 : v / Δt < (m : ℝ) + 1 := hf.symm ▸ Nat.lt_floor_add_one _
  have h12 : |(u - v) / Δt| < 1 := by
    rw [show (u - v) / Δt = u / Δt - v / Δt by ring]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rwa [abs_div, abs_of_pos hΔ, div_lt_one hΔ] at h12

private lemma separated_offdiag_row_sum_le {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) {M : ℕ}
    (t : Fin M → ℝ) (hsep : ∀ j k : Fin M, j ≠ k → Δt ≤ |t j - t k|) (j : Fin M) :
    ∑ k ∈ Finset.univ.erase j, Real.exp (-α * (t j - t k) ^ 2) ≤
      2 * Real.exp (-α * Δt ^ 2) / (1 - Real.exp (-α * Δt ^ 2)) := by
  set q : ℝ := Real.exp (-α * Δt ^ 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hα, sq_pos_of_pos hΔ])
  let bucket : Fin M → Bool × ℕ := fun k =>
    if t j ≤ t k then (true, Nat.floor ((t k - t j) / Δt)) else (false, Nat.floor ((t j - t k) / Δt))
  have hinj : Function.Injective bucket := by
    intro k₁ k₂ hk; by_contra hne; have hdiff := hsep k₁ k₂ hne; dsimp only [bucket] at hk
    split_ifs at hk with h1 h2 h2
    · have hlt := floor_bucket_dist_lt hΔ (sub_nonneg.mpr h1) (sub_nonneg.mpr h2) (Prod.ext_iff.mp hk).2
      rw [show (t k₁ - t j) - (t k₂ - t j) = t k₁ - t k₂ by ring] at hlt; linarith
    · exact Bool.noConfusion (Prod.ext_iff.mp hk).1
    · exact Bool.noConfusion (Prod.ext_iff.mp hk).1
    · have hlt := floor_bucket_dist_lt hΔ (sub_nonneg.mpr (not_le.mp h1).le)
        (sub_nonneg.mpr (not_le.mp h2).le) (Prod.ext_iff.mp hk).2
      rw [show (t j - t k₁) - (t j - t k₂) = -(t k₁ - t k₂) by ring, abs_neg] at hlt; linarith
  have hm_ge1 : ∀ k ∈ Finset.univ.erase j, 1 ≤ (bucket k).2 := fun k hk => by
    have hdk := hsep k j (Finset.mem_erase.mp hk).1; dsimp only [bucket]; split_ifs with hjk
    · exact Nat.floor_pos.mpr ((one_le_div hΔ).mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hjk)] at hdk; exact hdk))
    · exact Nat.floor_pos.mpr ((one_le_div hΔ).mpr (by
        rw [abs_of_neg (sub_neg.mpr (not_le.mp hjk)), neg_sub] at hdk; exact hdk))
  have hterm_le : ∀ k ∈ Finset.univ.erase j, Real.exp (-α * (t j - t k) ^ 2) ≤ q ^ (bucket k).2 := fun k hk => by
    have hm_dist : ((bucket k).2 : ℝ) * Δt ≤ |t j - t k| := by
      dsimp only [bucket]; split_ifs with hjk
      · rw [abs_of_nonpos (sub_nonpos.mpr hjk), neg_sub]
        exact (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hjk) hΔ.le))
      · rw [abs_of_pos (sub_pos.mpr (not_le.mp hjk))]
        exact (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (not_le.mp hjk).le) hΔ.le))
    have hm_sq : ((bucket k).2 : ℝ) ≤ ((bucket k).2 : ℝ) ^ 2 := by
      have hm1R : (1 : ℝ) ≤ ((bucket k).2 : ℝ) := by exact_mod_cast hm_ge1 k hk
      nlinarith
    have hdist_sq : ((bucket k).2 : ℝ) * Δt ^ 2 ≤ (t j - t k) ^ 2 := by
      have h1 : (((bucket k).2 : ℝ) * Δt) ^ 2 ≤ |t j - t k| ^ 2 := pow_le_pow_left₀ (by positivity) hm_dist 2
      rw [sq_abs] at h1
      calc ((bucket k).2 : ℝ) * Δt ^ 2 ≤ ((bucket k).2 : ℝ) ^ 2 * Δt ^ 2 := mul_le_mul_of_nonneg_right hm_sq (sq_nonneg Δt)
        _ = (((bucket k).2 : ℝ) * Δt) ^ 2 := by ring
        _ ≤ (t j - t k) ^ 2 := h1
    rw [show q ^ (bucket k).2 = Real.exp (((bucket k).2 : ℝ) * (-α * Δt ^ 2)) by dsimp only [q]; rw [← Real.exp_natCast_mul]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  set N_max : ℕ := (Finset.univ.erase j).sup (fun k => (bucket k).2) + 1
  have hsum_q : ∑ k ∈ Finset.univ.erase j, Real.exp (-α * (t j - t k) ^ 2) ≤
      ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.Ico 1 N_max, q ^ p.2 := by
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.sum_image (f := fun p : Bool × ℕ => q ^ p.2) (fun a _ b _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => pow_nonneg hq_pos.le _)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hm_ge1 k hk,
      Nat.lt_succ_of_le (Finset.le_sup (f := fun x => (bucket x).2) hk)⟩⟩
  have hprod_sum : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.Ico 1 N_max, q ^ p.2 =
      2 * ∑ m ∈ Finset.Ico 1 N_max, q ^ m := by rw [Finset.sum_product, Fintype.sum_bool, two_mul]
  have hico_le : ∑ m ∈ Finset.Ico 1 N_max, q ^ m ≤ q / (1 - q) := by
    have hshift : ∑ m ∈ Finset.Ico 1 N_max, q ^ m = ∑ m ∈ Finset.range (N_max - 1), q * q ^ m :=
      Finset.sum_nbij (fun m => m - 1)
        (fun m hm => by rw [Finset.mem_Ico] at hm; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)))
        (fun a ha b hb h => by rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; lia)
        (fun r hr => by rw [Finset.mem_coe, Finset.mem_range] at hr; exact ⟨r + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by lia, by lia⟩), by lia⟩)
        (fun m hm => by rw [Finset.mem_Ico] at hm; rw [← pow_succ', show m - 1 + 1 = m by lia])
    rw [hshift, ← Finset.mul_sum]
    have hsum_f := (summable_geometric_of_lt_one hq_pos.le hq_lt1).sum_le_tsum
      (Finset.range (N_max - 1)) (fun _ _ => pow_nonneg hq_pos.le _)
    rw [tsum_geometric_of_lt_one hq_pos.le hq_lt1] at hsum_f
    calc q * ∑ i ∈ Finset.range (N_max - 1), q ^ i ≤ q * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hsum_f hq_pos.le
      _ = q / (1 - q) := (div_eq_mul_inv q (1 - q)).symm
  calc ∑ k ∈ Finset.univ.erase j, Real.exp (-α * (t j - t k) ^ 2)
      ≤ 2 * ∑ m ∈ Finset.Ico 1 N_max, q ^ m := hsum_q.trans_eq hprod_sum
    _ ≤ 2 * (q / (1 - q)) := mul_le_mul_of_nonneg_left hico_le (by norm_num)
    _ = 2 * q / (1 - q) := by ring

/-- **Theorem 4 (`GRH34.4` — All-Dimension Separated-Grid Gershgorin `PosDef` & Uniform Schur Bound):** -/
public theorem allDim_separatedGrid_gershgorin_and_uniform_schur
    {α Δt : ℝ} (hα : 0 < α) (hΔ : 0 < Δt) {M : ℕ} (t : Fin M → ℝ)
    (hsep : ∀ j k : Fin M, j ≠ k → Δt ≤ |t j - t k|) :
    (∀ j : Fin M, ∑ k ∈ Finset.univ.erase j, Real.exp (-α * (t j - t k) ^ 2) ≤
      2 * Real.exp (-α * Δt ^ 2) / (1 - Real.exp (-α * Δt ^ 2))) ∧
    (∀ j : Fin M, gaborGeomGershgorinMargin α Δt ≤
      gershgorinRowMargin ((gaborOverlapMatrix M α t).map Complex.ofReal) j) ∧
    (Real.log 3 < α * Δt ^ 2 →
      0 < gaborGeomGershgorinMargin α Δt ∧
      (∀ c : Fin M → ℂ, gaborGeomGershgorinMargin α Δt * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ ((gaborOverlapMatrix M α t).map Complex.ofReal).mulVec c).re) ∧
      (gaborOverlapMatrix M α t).PosDef ∧
      ((gaborOverlapMatrix M α t).map Complex.ofReal).PosDef) ∧
    (∀ {α_w : ℝ}, 0 < α_w → schurRowBound α_w t ≤ gaborUniformSchurInf (1 / (8 * α_w)) Δt) := by
  have hsymm : (gaborOverlapMatrix M α t).IsHermitian := by
    ext j k; simp only [Matrix.conjTranspose_apply, star_trivial, gaborOverlapMatrix, Matrix.of_apply]; congr 2; ring
  have hAC_herm := (real_symm_complexLift_quadForm_and_positivity hsymm).1
  have hoff := fun j => separated_offdiag_row_sum_le hα hΔ t hsep j
  have hmarg : ∀ j : Fin M, gaborGeomGershgorinMargin α Δt ≤
      gershgorinRowMargin ((gaborOverlapMatrix M α t).map Complex.ofReal) j := fun j => by
    unfold gaborGeomGershgorinMargin gershgorinRowMargin gaborOverlapMatrix
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
    have hnn : ∀ k : Fin M, |Real.exp (-α * (t j - t k) ^ 2)| = Real.exp (-α * (t j - t k) ^ 2) :=
      fun k => abs_of_pos (Real.exp_pos _)
    simp_rw [hnn]; linarith [hoff j]
  have hln3 : Real.log 3 < α * Δt ^ 2 →
      0 < gaborGeomGershgorinMargin α Δt ∧
      (∀ c : Fin M → ℂ, gaborGeomGershgorinMargin α Δt * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ ((gaborOverlapMatrix M α t).map Complex.ofReal).mulVec c).re) ∧
      (gaborOverlapMatrix M α t).PosDef ∧ ((gaborOverlapMatrix M α t).map Complex.ofReal).PosDef := by
    intro hlog; set q : ℝ := Real.exp (-α * Δt ^ 2)
    have hq_lt_third : q < 1 / 3 := by
      rw [show q = (Real.exp (α * Δt ^ 2))⁻¹ by dsimp only [q]; rw [show -α * Δt ^ 2 = -(α * Δt ^ 2) by ring, Real.exp_neg],
        show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr
        (by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]; exact Real.exp_lt_exp.mpr hlog)
    have hm_pos : 0 < gaborGeomGershgorinMargin α Δt := by
      unfold gaborGeomGershgorinMargin; rw [sub_pos, div_lt_one (by linarith)]; change 2 * q < 1 - q; linarith
    have hres := allDim_gershgorin_diagDom_posDef.2.1 _ hAC_herm hm_pos hmarg
    exact ⟨hm_pos, hres.1, (real_symm_complexLift_quadForm_and_positivity hsymm).2.2.2.1.mp hres.2, hres.2⟩
  refine ⟨hoff, hmarg, hln3, fun {α_w} hαw => ?_⟩
  have ha'_pos : 0 < 1 / (8 * α_w) := by positivity
  unfold schurRowBound; split_ifs with hne
  · refine Finset.sup'_le hne _ fun j _ => ?_; unfold schurRowSum
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sub_self,
      show -(0 : ℝ) ^ 2 / (8 * α_w) = 0 by ring, Real.exp_zero]
    have hoff_w := separated_offdiag_row_sum_le ha'_pos hΔ t hsep j
    rw [show ∑ k ∈ Finset.univ.erase j, Real.exp (-((t j - t k) ^ 2) / (8 * α_w)) =
        ∑ k ∈ Finset.univ.erase j, Real.exp (-(1 / (8 * α_w)) * (t j - t k) ^ 2) from
        Finset.sum_congr rfl fun k _ => by congr 1; ring]
    set qw : ℝ := Real.exp (-(1 / (8 * α_w)) * Δt ^ 2)
    have hqw_lt1 : qw < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [ha'_pos, sq_pos_of_pos hΔ])
    have hunif : 1 + 2 * qw / (1 - qw) = gaborUniformSchurInf (1 / (8 * α_w)) Δt := by
      unfold gaborUniformSchurInf; change 1 + 2 * qw / (1 - qw) = (1 + qw) / (1 - qw)
      field_simp [sub_ne_zero.mpr hqw_lt1.ne']; ring
    linarith
  · unfold gaborUniformSchurInf
    have hqw_lt1 : Real.exp (-(1 / (8 * α_w)) * Δt ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [ha'_pos, sq_pos_of_pos hΔ])
    exact div_nonneg (by linarith [Real.exp_pos (-(1 / (8 * α_w)) * Δt ^ 2)]) (by linarith)

end

#print axioms gaussOverlapMatrix_eq_gaborOverlapMatrix
#print axioms real_symm_complexLift_quadForm_and_positivity
#print axioms allDim_bochner_cosSum_and_cosIntegral_posSemidef
#print axioms allDim_gaborOverlap_bochner_posDef_and_rayleigh_floor
#print axioms allDim_gershgorin_diagDom_posDef
#print axioms allDim_separatedGrid_gershgorin_and_uniform_schur

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
