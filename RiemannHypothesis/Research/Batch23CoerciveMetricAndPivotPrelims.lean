module

public import RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
public import RiemannHypothesis.Research.WalshMatchedFactorsAndCoerciveWeilGlobalBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricAndPivotPrelims

open Complex Real MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilOperatorBisectionEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicBSplineSignedTailAndWhitenedWeilEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TwoSidedCoscaledGramAndWhitenedBoundaryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.WalshMatchedFactorsAndCoerciveWeilGlobalBridge

@[expose] public section

/-!
# `GRH60d` Preliminaries — Coercive `D/w` Metric, Back-Substitution, Cayley & Lag Nesting Helpers
-/

/-- Generalized Rayleigh quotient `Re(cᴴ W c) / Re(cᴴ B c)`. -/
noncomputable def genRayleigh {M : ℕ} (W B : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) : ℝ :=
  (star c ⬝ᵥ W.mulVec c).re / (star c ⬝ᵥ B.mulVec c).re

/-- Normalized circle zero-mode `(1 / 2π) ∫_{-π}^π f(θ) dθ`. -/
noncomputable def fourierZeroMode (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ

/-- Co-scaled Gram diagonal `g₀ = w * b_φ * (2 + 4 * cosh(w / 2)^2)`. -/
noncomputable def gramDiagZero (w b_phi : ℝ) : ℝ :=
  w * b_phi * (2 + 4 * Real.cosh (w / 2) ^ 2)

/-- Normalized inverse-Sobolev metric `D = (g₀ / f̂_s(0)) • T_M(f_s)` at `ρ = 1/4`. -/
noncomputable def coerciveWeilMetric (w b_phi : ℝ) (s M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  ((gramDiagZero w b_phi / fourierZeroMode (invSobolevSymbol (1 / 4 : ℝ) s) : ℝ) : ℂ) •
    toeplitzMatrix (invSobolevSymbol (1 / 4 : ℝ) s) M

lemma invSobolevSymbol_quarter_eq_norm_inv (s : ℕ) (θ : ℝ) :
    invSobolevSymbol (1 / 4 : ℝ) s θ =
      (‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) / 4‖ ^ 2)⁻¹ ^ s := by
  unfold invSobolevSymbol
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  have hnorm : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) / 4‖ ^ 2 =
      1 - 2 * (1 / 4 : ℝ) * Real.cos θ + (1 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hexp, h4]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
      Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [hnorm]

private lemma fourierZeroMode_eq_toeplitz00 (f : ℝ → ℝ) :
    fourierZeroMode f = (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ
      (toeplitzMatrix f 1).mulVec (fun _ : Fin 1 => (1 : ℂ))).re := by
  unfold fourierZeroMode toeplitzMatrix
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.val_zero, CharP.cast_eq_zero,
    sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Pi.star_apply,
    star_one, one_mul, Matrix.of_apply]
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma invSobolev_quarter_zeroMode_bounds (s : ℕ) :
    (4 / 5 : ℝ) ^ (2 * s) ≤ fourierZeroMode (invSobolevSymbol (1 / 4 : ℝ) s) ∧
    fourierZeroMode (invSobolevSymbol (1 / 4 : ℝ) s) ≤ (4 / 3 : ℝ) ^ (2 * s) := by
  have h := boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone.1
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) s 1 (fun _ => 1)
  rw [← fourierZeroMode_eq_toeplitz00] at h
  rw [Fin.sum_univ_one] at h
  simp only [norm_one, one_pow, mul_one] at h
  have hlo : ((1 + (1 / 4 : ℝ)) ^ 2)⁻¹ ^ s = (4 / 5 : ℝ) ^ (2 * s) := by
    rw [show ((1 + (1 / 4 : ℝ)) ^ 2)⁻¹ = (4 / 5 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hhi : ((1 - (1 / 4 : ℝ)) ^ 2)⁻¹ ^ s = (4 / 3 : ℝ) ^ (2 * s) := by
    rw [show ((1 - (1 / 4 : ℝ)) ^ 2)⁻¹ = (4 / 3 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [hlo, hhi] at h
  exact h

lemma gramDiagZero_ge_six (w b_phi : ℝ) (hw : 0 < w) (hb : 0 ≤ b_phi) :
    6 * b_phi * w ≤ gramDiagZero w b_phi := by
  unfold gramDiagZero
  have hc := Real.one_le_cosh (w / 2)
  have hsq : 1 ≤ Real.cosh (w / 2) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hw.le hb]

private lemma coscaledPoleSymbol_bounds_simple {w b_phi : ℝ} (hw : 0 < w) (hw1 : w ≤ 2)
    (hb : 0 ≤ b_phi) (θ : ℝ) :
    coscaledPoleSymbol w b_phi θ ≤ 36 * b_phi * w := by
  unfold coscaledPoleSymbol
  have hc1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hc_le2 : Real.cosh (w / 2) ≤ 2 := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) Real.continuous_cosh.continuousOn
      (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(Real.hasDerivAt_cosh x).deriv]
        exact Real.sinh_nonneg_iff.mpr (by rw [interior_Icc] at hx; exact hx.1.le))
    exact (hmono ⟨by positivity, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)).trans hc1
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hch : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh (w / 2)
  have h0 : 0 ≤ 2 * Real.cosh (w / 2) - 2 * Real.cos θ := by linarith
  have h6 : 2 * Real.cosh (w / 2) - 2 * Real.cos θ ≤ 6 := by linarith
  have hsq : (2 * Real.cosh (w / 2) - 2 * Real.cos θ) ^ 2 ≤ 36 := by nlinarith
  nlinarith [mul_nonneg hw.le hb]

lemma toeplitzSymMatrix_coscaled_upper {M : ℕ} (hM : 3 ≤ M) {w b_phi : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 2) (hb : 0 ≤ b_phi) (c : Fin M → ℂ) :
    (star c ⬝ᵥ (toeplitzSymMatrix M (coscaledToeplitzCoeffs w b_phi)).mulVec c).re ≤
      (36 * b_phi * w) * ∑ j : Fin M, ‖c j‖ ^ 2 := by
  have hquad := toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure.1
    M (coscaledToeplitzCoeffs w b_phi) c
  have hpar := toeplitz_symbol_discreteCircle_lipschitz_and_cayley085_enclosure.2.1 M c
  have hsym := coscaled_poleFiltered_gram_symbol_and_M_neg5_conditioning.1 hM w b_phi
  rw [hquad, ← hpar]
  have hS_cont : Continuous (toeplitzSymbol M (coscaledToeplitzCoeffs w b_phi)) := by
    have heq : toeplitzSymbol M (coscaledToeplitzCoeffs w b_phi) = coscaledPoleSymbol w b_phi :=
      funext hsym
    rw [heq]; unfold coscaledPoleSymbol; fun_prop
  have hnorm_cont : Continuous (fun θ : ℝ =>
      ‖∑ j : Fin M, c j * Complex.exp (Complex.I * ((j : ℕ) : ℝ) * θ)‖ ^ 2) := by fun_prop
  rw [← mul_assoc, mul_comm (36 * b_phi * w) (1 / (2 * Real.pi)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by positivity [Real.pi_pos])
    ((hS_cont.mul hnorm_cont).intervalIntegrable _ _)
    ((continuous_const.mul hnorm_cont).intervalIntegrable _ _) fun θ _ => ?_
  rw [hsym θ]
  exact mul_le_mul_of_nonneg_right (coscaledPoleSymbol_bounds_simple hw hw1 hb θ) (sq_nonneg _)

lemma natAbs_sub_of_le {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with h1 | h1 <;> lia

lemma natAbs_sub_of_lt {a b : ℕ} (h : a < b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by
  rcases Int.natAbs_eq ((a : ℤ) - (b : ℤ)) with h1 | h1 <;> lia

/-- Compressed triangular error `e_i = max_{j < i} |(A * C)_{ij}|` (`0` at `i = 0`). -/
noncomputable def triRowErr {M : ℕ} (A C : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) : ℝ :=
  if h : (Finset.univ.filter (fun j : Fin M => j < i)).Nonempty then
    (Finset.univ.filter (fun j : Fin M => j < i)).sup' h (fun j => |(A * C) i j|)
  else 0

/-- Row `L^1` norm `s_i = ∑_j |A_{ij}|`. -/
noncomputable def triRowL1 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin M, |A i j|

lemma triRowErr_ge {M : ℕ} (A C : Matrix (Fin M) (Fin M) ℝ) {i j : Fin M} (hji : j < i) :
    |(A * C) i j| ≤ triRowErr A C i := by
  unfold triRowErr
  have hmem : j ∈ Finset.univ.filter (fun k : Fin M => k < i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩
  have hne : (Finset.univ.filter (fun k : Fin M => k < i)).Nonempty := ⟨j, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k => |(A * C) i k|) hmem

lemma backSubst_lowerTri {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) {b : ℝ} (hb : 0 < b)
    (htri : ∀ i j : Fin M, i < j → A i j = 0) (hdiag : ∀ i : Fin M, A i i = b)
    (i : Fin M) (v : Fin M → ℝ) (hv_hi : ∀ j : Fin M, i < j → v j = 0) :
    ∃ x : Fin M → ℝ, (∀ j : Fin M, i < j → x j = 0) ∧ x i = v i / b ∧ Aᵀ.mulVec x = v := by
  have hstep : ∀ k : ℕ, ∃ x : Fin M → ℝ,
      (∀ j : Fin M, M - k ≤ j.1 → (Aᵀ.mulVec x) j = v j) ∧
      (∀ j : Fin M, i < j → x j = 0) ∧
      (M - k ≤ i.1 → x i = v i / b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun j hj => by have := j.2; lia, fun j _ => rfl, fun hi => by have := i.2; lia⟩
    | succ k ih =>
      obtain ⟨x, hx_eq, hx_hi, hx_i⟩ := ih
      by_cases hk : M ≤ k
      · refine ⟨x, fun j hj => hx_eq j (by lia), hx_hi, fun hi => hx_i (by lia)⟩
      · have hkM : k < M := Nat.lt_of_not_ge hk
        let p : Fin M := ⟨M - 1 - k, by lia⟩
        let x' : Fin M → ℝ := fun j =>
          if j = p then (v p - ∑ r ∈ Finset.univ.filter (fun r : Fin M => p < r), A r p * x r) / b
          else x j
        have hxp_eq : x' p = (v p - ∑ r ∈ Finset.univ.filter (fun r : Fin M => p < r), A r p * x r) / b := by
          simp [x']
        have hx'_hi : ∀ j : Fin M, i < j → x' j = 0 := fun j hj => by
          dsimp only [x']
          split_ifs with hjp
          · have hvp0 : v p = 0 := hv_hi p (hjp ▸ hj)
            have hsum0 : ∑ r ∈ Finset.univ.filter (fun r : Fin M => p < r), A r p * x r = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              have hpr : p < r := (Finset.mem_filter.mp hr).2
              rw [hx_hi r (lt_trans (hjp ▸ hj) hpr), mul_zero]
            rw [hvp0, hsum0, sub_zero, zero_div]
          · exact hx_hi j hj
        have hx'_i : M - (k + 1) ≤ i.1 → x' i = v i / b := fun hi => by
          by_cases hip : i = p
          · have hsum0 : ∑ r ∈ Finset.univ.filter (fun r : Fin M => p < r), A r p * x r = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              have hpr : p < r := (Finset.mem_filter.mp hr).2
              rw [hx_hi r (hip ▸ hpr), mul_zero]
            rw [hip, hxp_eq, hsum0, sub_zero]
          · have hi_ge : M - k ≤ i.1 := by have : p.1 = M - 1 - k := rfl; lia
            simp only [x', hip, ↓reduceIte]; exact hx_i hi_ge
        have hx'_mul : ∀ j : Fin M, M - (k + 1) ≤ j.1 → (Aᵀ.mulVec x') j = v j := fun j hj => by
          by_cases hjp : j = p
          · rw [hjp]
            simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
            rw [← Finset.add_sum_erase Finset.univ (fun r => A r p * x' r) (Finset.mem_univ p)]
            have hrest : ∑ r ∈ Finset.univ.erase p, A r p * x' r =
                ∑ r ∈ Finset.univ.filter (fun r : Fin M => p < r), A r p * x r := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase p) (fun r => p < r)]
              have hlo : ∑ r ∈ (Finset.univ.erase p).filter (fun r => ¬ p < r), A r p * x' r = 0 := by
                refine Finset.sum_eq_zero fun r hr => ?_
                have h1 := Finset.mem_filter.mp hr
                have hne : r ≠ p := (Finset.mem_erase.mp h1.1).1
                have hrp : r < p := lt_of_le_of_ne (not_lt.mp h1.2) hne
                rw [htri r p hrp, zero_mul]
              have hfilt : (Finset.univ.erase p).filter (fun r : Fin M => p < r) =
                  Finset.univ.filter (fun r : Fin M => p < r) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
                exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
              rw [hlo, add_zero, hfilt]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hne : r ≠ p := ne_of_gt (Finset.mem_filter.mp hr).2
              simp only [x', hne, ↓reduceIte]
            rw [hrest, hdiag p, hxp_eq]
            field_simp [hb.ne']; ring
          · have hj_ge : M - k ≤ j.1 := by have : p.1 = M - 1 - k := rfl; lia
            have hsame : (Aᵀ.mulVec x') j = (Aᵀ.mulVec x) j := by
              simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp only [x']
              split_ifs with hrp
              · have hpj : p < j := by have : p.1 = M - 1 - k := rfl; lia
                rw [hrp, htri p j hpj, zero_mul, zero_mul]
              · rfl
            rw [hsame, hx_eq j hj_ge]
        exact ⟨x', hx'_mul, hx'_hi, hx'_i⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := hstep M
  exact ⟨x, hx2, hx3 (by simp), funext fun j => hx1 j (by simp)⟩

/-- Cumulative off-diagonal Toeplitz error radius `cum_k = ∑_{r=1}^k er_r` (`cum_0 = 0`). -/
def intervalToeplitzCum (er : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 (k + 1), er r

lemma toeplitzRowErr_sum {n : ℕ} (er : ℕ → ℝ) (i : Fin n) :
    ∑ j : Fin n, er (Int.natAbs ((i : ℤ) - (j : ℤ))) =
      er 0 + intervalToeplitzCum er i.1 + intervalToeplitzCum er (n - 1 - i.1) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n => er (Int.natAbs ((i : ℤ) - (j : ℤ))))
    (Finset.mem_univ i), sub_self, Int.natAbs_zero,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j => j < i)]
  have hlt_filt : (Finset.univ.erase i).filter (fun j : Fin n => j < i) =
      Finset.univ.filter (fun j : Fin n => j < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  have hgt_filt : (Finset.univ.erase i).filter (fun j : Fin n => ¬ j < i) =
      Finset.univ.filter (fun j : Fin n => i < j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1.symm, fun h => ⟨ne_of_gt h, not_lt.mpr h.le⟩⟩
  rw [hlt_filt, hgt_filt]
  have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
        er (Int.natAbs ((i : ℤ) - (j : ℤ))) = intervalToeplitzCum er i.1 := by
    unfold intervalToeplitzCum
    refine Finset.sum_bij (fun j _ => i.1 - j.1) ?_ ?_ ?_ ?_
    · intro j hj; have hj' : j.1 < i.1 := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_Ico]; lia
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.1 < i.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂.1 < i.1 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by lia)
    · intro r hr; simp only [Finset.mem_Ico] at hr
      refine ⟨⟨i.1 - r, by lia⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 - r < i.1; lia⟩, ?_⟩
      dsimp; lia
    · intro j hj; rw [natAbs_sub_of_le (Finset.mem_filter.mp hj).2.le]
  have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        er (Int.natAbs ((i : ℤ) - (j : ℤ))) = intervalToeplitzCum er (n - 1 - i.1) := by
    unfold intervalToeplitzCum
    refine Finset.sum_bij (fun j _ => j.1 - i.1) ?_ ?_ ?_ ?_
    · intro j hj; have hj' : i.1 < j.1 := (Finset.mem_filter.mp hj).2; have := j.2
      simp only [Finset.mem_Ico]; lia
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : i.1 < j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : i.1 < j₂.1 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by lia)
    · intro r hr; simp only [Finset.mem_Ico] at hr
      refine ⟨⟨i.1 + r, by lia⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 < i.1 + r; lia⟩, ?_⟩
      dsimp; lia
    · intro j hj; rw [natAbs_sub_of_lt (Finset.mem_filter.mp hj).2]
  rw [hleft, hright]; ring

/-- `#085` rational Cayley circle coordinates `x = (1 - t²)/(1 + t²), y = 2t/(1 + t²)`. -/
noncomputable def cayleyX (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def cayleyY (t : ℝ) : ℝ := (2 * t) / (1 + t ^ 2)

/-- `#085` unit-circle Cayley point `x + i y = (1 + i t)/(1 - i t)`. -/
noncomputable def cayleyUnit (t : ℝ) : ℂ := (cayleyX t : ℂ) + Complex.I * (cayleyY t : ℂ)

/-- Directional unit-circle power vector `c_j = (x + i y)^j`. -/
noncomputable def cayleyDirVec (M : ℕ) (t : ℝ) : Fin M → ℂ := fun j => cayleyUnit t ^ j.1

lemma toeplitz_double_sum_lag (M : ℕ) (g : ℕ → ℝ) :
    ∑ i : Fin M, ∑ k : Fin M, g (Int.natAbs ((i : ℤ) - (k : ℤ))) =
      (M : ℝ) * g 0 + 2 * ∑ d ∈ Finset.Ico 1 M, ((M - d : ℕ) : ℝ) * g d := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    have hdiag : Int.natAbs (((Fin.last M : Fin (M + 1)) : ℤ) - ((Fin.last M : Fin (M + 1)) : ℤ)) = 0 := by
      simp
    have hcast_ij : ∀ i k : Fin M,
        Int.natAbs (((i.castSucc : Fin (M + 1)) : ℤ) - ((k.castSucc : Fin (M + 1)) : ℤ)) =
          Int.natAbs ((i : ℤ) - (k : ℤ)) := fun _ _ => rfl
    have hcol : ∑ i : Fin M,
        g (Int.natAbs (((i.castSucc : Fin (M + 1)) : ℤ) - ((Fin.last M : Fin (M + 1)) : ℤ))) =
        ∑ d ∈ Finset.Ico 1 (M + 1), g d := by
      refine Finset.sum_bij (fun i _ => M - i.1) ?_ ?_ ?_ ?_
      · intro i _; simp only [Finset.mem_Ico]; have := i.2; lia
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by have := i₁.2; have := i₂.2; lia)
      · intro d hd; simp only [Finset.mem_Ico] at hd
        refine ⟨⟨M - d, by lia⟩, Finset.mem_univ _, by dsimp; lia⟩
      · intro i _; change g (Int.natAbs ((i.1 : ℤ) - (M : ℤ))) = g (M - i.1); rw [natAbs_sub_of_lt i.2]
    have hrow : ∑ k : Fin M,
        g (Int.natAbs (((Fin.last M : Fin (M + 1)) : ℤ) - ((k.castSucc : Fin (M + 1)) : ℤ))) =
        ∑ d ∈ Finset.Ico 1 (M + 1), g d := by
      refine Finset.sum_bij (fun k _ => M - k.1) ?_ ?_ ?_ ?_
      · intro k _; simp only [Finset.mem_Ico]; have := k.2; lia
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := k₁.2; have := k₂.2; lia)
      · intro d hd; simp only [Finset.mem_Ico] at hd
        refine ⟨⟨M - d, by lia⟩, Finset.mem_univ _, by dsimp; lia⟩
      · intro k _; change g (Int.natAbs ((M : ℤ) - (k.1 : ℤ))) = g (M - k.1); rw [natAbs_sub_of_le k.2.le]
    have hsplit_rhs : ∑ d ∈ Finset.Ico 1 (M + 1), ((M + 1 - d : ℕ) : ℝ) * g d =
        ∑ d ∈ Finset.Ico 1 M, ((M - d : ℕ) : ℝ) * g d + ∑ d ∈ Finset.Ico 1 (M + 1), g d := by
      have h1 : ∑ d ∈ Finset.Ico 1 (M + 1), ((M + 1 - d : ℕ) : ℝ) * g d =
          ∑ d ∈ Finset.Ico 1 (M + 1), (((M - d : ℕ) : ℝ) * g d + g d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdM : d ≤ M := by simp only [Finset.mem_Ico] at hd; lia
        have hcast : ((M + 1 - d : ℕ) : ℝ) = ((M - d : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by lia : M + 1 - d = (M - d) + 1)
        rw [hcast]; ring
      have h2 : ∑ d ∈ Finset.Ico 1 (M + 1), ((M - d : ℕ) : ℝ) * g d =
          ∑ d ∈ Finset.Ico 1 M, ((M - d : ℕ) : ℝ) * g d := by
        symm
        refine Finset.sum_subset (Finset.Ico_subset_Ico_right (Nat.le_succ M)) fun d hd hnot => ?_
        simp only [Finset.mem_Ico] at hd hnot
        have hdM : d = M := by lia
        subst hdM; simp
      rw [h1, Finset.sum_add_distrib, h2]
    simp_rw [hcast_ij]
    rw [ih, hdiag, hcol, hrow, hsplit_rhs]
    push_cast; ring

/-- Lag-`j` evenized compact Weil kernel `u ↦ ((R(u - j w) + R(u + j w)) / 2 : ℂ)`. -/
noncomputable def lagWeilKernel (w : ℝ) (R : ℝ → ℝ) (j : ℕ) : ℝ → ℂ :=
  fun u => Complex.ofReal ((R (u - (j : ℝ) * w) + R (u + (j : ℝ) * w)) / 2)

/-- Full constant-`w` compact Weil matrix `W_M`. -/
noncomputable def constantWidthWeilMatrix (w : ℝ) (R : ℝ → ℝ) (χZ : ℕ → ℂ) (M : ℕ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun j k => primePowerWeilSum χZ (lagWeilKernel w R (Int.natAbs ((j : ℤ) - (k : ℤ))))

/-- Truncated constant-`w` compact Weil matrix up to horizon `H`. -/
noncomputable def constantWidthWeilTruncMatrix (H : ℕ) (w : ℝ) (R : ℝ → ℝ) (χZ : ℕ → ℂ) (M : ℕ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun j k =>
    ∑ n ∈ Finset.range (H + 1),
      primePowerWeilTerm χZ (lagWeilKernel w R (Int.natAbs ((j : ℤ) - (k : ℤ)))) n

/-- Zero-extension of `c : Fin M → ℂ` to `Fin N → ℂ` (`M ≤ N`). -/
def zeroExtendVec {M N : ℕ} (_hMN : M ≤ N) (c : Fin M → ℂ) : Fin N → ℂ :=
  fun i => if h : i.1 < M then c ⟨i.1, h⟩ else 0

lemma lagWeilKernel_vanishes_above_w_j3 {w : ℝ} (hw : 0 < w) {R : ℝ → ℝ}
    (hR : ∀ u : ℝ, 3 * w ≤ |u| → R u = 0) (j : ℕ) {n : ℕ}
    (hn : Real.exp (w * ((j + 3 : ℕ) : ℝ)) ≤ (n : ℝ)) :
    lagWeilKernel w R j (Real.log (n : ℝ)) = 0 ∧
    lagWeilKernel w R j (-Real.log (n : ℝ)) = 0 := by
  have hexp_pos : 0 < Real.exp (w * ((j + 3 : ℕ) : ℝ)) := Real.exp_pos _
  have hlog_ge : w * ((j + 3 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (w * ((j + 3 : ℕ) : ℝ))]
    exact Real.log_le_log hexp_pos hn
  have hjw_nn : 0 ≤ (j : ℝ) * w := by positivity
  have h3w_1 : 3 * w ≤ |Real.log (n : ℝ) - (j : ℝ) * w| := by
    have h1 : 3 * w ≤ Real.log (n : ℝ) - (j : ℝ) * w := by push_cast at hlog_ge; linarith
    exact h1.trans (le_abs_self _)
  have h3w_2 : 3 * w ≤ |Real.log (n : ℝ) + (j : ℝ) * w| := by
    have h1 : 3 * w ≤ Real.log (n : ℝ) + (j : ℝ) * w := by push_cast at hlog_ge; linarith
    exact h1.trans (le_abs_self _)
  have h3w_3 : 3 * w ≤ |-Real.log (n : ℝ) - (j : ℝ) * w| := by
    have h1 : 3 * w ≤ Real.log (n : ℝ) + (j : ℝ) * w := by push_cast at hlog_ge; linarith
    calc 3 * w ≤ Real.log (n : ℝ) + (j : ℝ) * w := h1
      _ = |-Real.log (n : ℝ) - (j : ℝ) * w| := by
          rw [show -Real.log (n : ℝ) - (j : ℝ) * w = -(Real.log (n : ℝ) + (j : ℝ) * w) by ring,
            abs_neg, abs_of_nonneg (by linarith)]
  have h3w_4 : 3 * w ≤ |-Real.log (n : ℝ) + (j : ℝ) * w| := by
    have h1 : 3 * w ≤ Real.log (n : ℝ) - (j : ℝ) * w := by push_cast at hlog_ge; linarith
    calc 3 * w ≤ Real.log (n : ℝ) - (j : ℝ) * w := h1
      _ = |-Real.log (n : ℝ) + (j : ℝ) * w| := by
          rw [show -Real.log (n : ℝ) + (j : ℝ) * w = -(Real.log (n : ℝ) - (j : ℝ) * w) by ring,
            abs_neg, abs_of_nonneg (by linarith)]
  unfold lagWeilKernel
  rw [hR _ h3w_1, hR _ h3w_2, hR _ h3w_3, hR _ h3w_4]
  simp

lemma zeroExtendVec_quad {M N : ℕ} (hMN : M ≤ N) (c : Fin M → ℂ)
    (X_N : Matrix (Fin N) (Fin N) ℂ) (X_M : Matrix (Fin M) (Fin M) ℂ)
    (hnest : ∀ j k : Fin M, X_N (Fin.castLE hMN j) (Fin.castLE hMN k) = X_M j k) :
    star (zeroExtendVec hMN c) ⬝ᵥ X_N.mulVec (zeroExtendVec hMN c) = star c ⬝ᵥ X_M.mulVec c := by
  have hsplit : ∀ (g : (i : Fin N) → i.1 < M → ℂ),
      ∑ i : Fin N, (if h : i.1 < M then g i h else 0) = ∑ j : Fin M, g (Fin.castLE hMN j) j.2 := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.1 < M)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.1 < M),
        (if h : i.1 < M then g i h else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hni : ¬ i.1 < M := (Finset.mem_filter.mp hi).2
      simp only [hni, ↓reduceDIte]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) heq)
    · intro j _; exact ⟨Fin.castLE hMN j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    · intro i hi
      have hi' : i.1 < M := (Finset.mem_filter.mp hi).2
      simp only [hi', ↓reduceDIte]
      rfl
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  have houter : ∑ i : Fin N, star (zeroExtendVec hMN c i) *
        ∑ k : Fin N, X_N i k * zeroExtendVec hMN c k =
      ∑ i : Fin N, if h : i.1 < M then
        star (c ⟨i.1, h⟩) * ∑ k : Fin N, X_N i k * zeroExtendVec hMN c k else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold zeroExtendVec
    split_ifs with hi
    · rfl
    · simp
  rw [houter, hsplit (fun i hi => star (c ⟨i.1, hi⟩) * ∑ k : Fin N, X_N i k * zeroExtendVec hMN c k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∑ k : Fin N, X_N (Fin.castLE hMN j) k * zeroExtendVec hMN c k =
      ∑ k : Fin N, if h : k.1 < M then X_N (Fin.castLE hMN j) k * c ⟨k.1, h⟩ else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold zeroExtendVec
    split_ifs with hk
    · rfl
    · simp
  rw [hinner, hsplit (fun k hk => X_N (Fin.castLE hMN j) k * c ⟨k.1, hk⟩)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hnest j k]
  exact congrArg (fun x : Fin M => X_M j k * c x) (Fin.ext rfl)

lemma toeplitz_supp_shift_quad {N m : ℕ} (hmN : m ≤ N) (W : Matrix (Fin N) (Fin N) ℂ)
    (hToep : ∀ i₁ j₁ i₂ j₂ : Fin N, (i₁ : ℤ) - (j₁ : ℤ) = (i₂ : ℤ) - (j₂ : ℤ) → W i₁ j₁ = W i₂ j₂)
    (v : Fin N → ℂ) (i₀ : ℕ) (hsupp : ∀ j : Fin N, v j ≠ 0 → i₀ ≤ j.1 ∧ j.1 < i₀ + m) :
    let c : Fin m → ℂ := fun k => if hk : i₀ + k.1 < N then v ⟨i₀ + k.1, hk⟩ else 0
    star v ⬝ᵥ W.mulVec v =
      star c ⬝ᵥ (Matrix.of fun i j : Fin m => W (Fin.castLE hmN i) (Fin.castLE hmN j)).mulVec c := by
  intro c
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => i₀ ≤ j.1 ∧ j.1 < i₀ + m)
  let T : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => i₀ + k.1 < N)
  have hv_zero : ∀ j : Fin N, j ∉ S → v j = 0 := fun j hj => by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsupp j hne⟩)
  have hsub_v : star v ⬝ᵥ W.mulVec v = ∑ i ∈ S, ∑ j ∈ S, star (v i) * (W i j * v j) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hv_zero i hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hv_zero j hj]
  have hsub_c : star c ⬝ᵥ (Matrix.of fun i j : Fin m =>
        W (Fin.castLE hmN i) (Fin.castLE hmN j)).mulVec c =
      ∑ i ∈ T, ∑ j ∈ T, star (c i) * (W (Fin.castLE hmN i) (Fin.castLE hmN j) * c j) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by
      have hni : ¬ i₀ + i.1 < N := by simpa [T] using hi
      have hci : c i = 0 := by simp only [c, hni, ↓reduceDIte]
      simp [hci])]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => by
      have hnj : ¬ i₀ + j.1 < N := by simpa [T] using hj
      have hcj : c j = 0 := by simp only [c, hnj, ↓reduceDIte]
      simp [hcj]
  rw [hsub_v, hsub_c]
  refine Finset.sum_bij (fun i hi => ⟨i.1 - i₀, by
    have h := (Finset.mem_filter.mp hi).2; lia⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.2; lia⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; lia)
  · intro k hk
    have hlt := (Finset.mem_filter.mp hk).2
    refine ⟨⟨i₀ + k.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; lia, by dsimp; lia⟩,
      Fin.ext (by dsimp; lia)⟩
  · intro i hi
    have hi_mem := (Finset.mem_filter.mp hi).2
    have hi_lt : i₀ + (i.1 - i₀) < N := by have := i.2; lia
    refine Finset.sum_bij (fun j hj => ⟨j.1 - i₀, by
      have h := (Finset.mem_filter.mp hj).2; lia⟩) ?_ ?_ ?_ ?_
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.2; lia⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; lia)
    · intro k hk
      have hlt := (Finset.mem_filter.mp hk).2
      refine ⟨⟨i₀ + k.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; lia, by dsimp; lia⟩,
        Fin.ext (by dsimp; lia)⟩
    · intro j hj
      have hj_mem := (Finset.mem_filter.mp hj).2
      have hj_lt : i₀ + (j.1 - i₀) < N := by have := j.2; lia
      have hci : c ⟨i.1 - i₀, by lia⟩ = v i := by
        simp only [c, hi_lt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; lia)
      have hcj : c ⟨j.1 - i₀, by lia⟩ = v j := by
        simp only [c, hj_lt, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; lia)
      have hWij : W i j = W (Fin.castLE hmN ⟨i.1 - i₀, by lia⟩)
          (Fin.castLE hmN ⟨j.1 - i₀, by lia⟩) := by
        apply hToep
        change (i.1 : ℤ) - (j.1 : ℤ) = ((i.1 - i₀ : ℕ) : ℤ) - ((j.1 - i₀ : ℕ) : ℤ)
        lia
      rw [hci, hcj, hWij]

lemma intervalToeplitz_debit_le {n : ℕ} (c er : ℕ → ℝ) (D_cap : ℝ)
    (her : ∀ r : ℕ, 0 ≤ er r)
    (hcap : ∀ i : Fin n, intervalToeplitzCum er i.1 + intervalToeplitzCum er (n - 1 - i.1) ≤ D_cap)
    (T_true : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j : Fin n, ‖T_true i j - toeplitzSymMatrix n c i j‖ ≤ er (Int.natAbs ((i : ℤ) - (j : ℤ))))
    (v : Fin n → ℂ) :
    (star v ⬝ᵥ (toeplitzSymMatrix n (fun r => if r = 0 then c 0 - (er 0 + D_cap) else c r)).mulVec v).re ≤
      (star v ⬝ᵥ T_true.mulVec v).re := by
  let Δ := T_true - toeplitzSymMatrix n c
  have hsplit : T_true = toeplitzSymMatrix n c + Δ := by ext i j; simp [Δ]
  have hdeb_eq : toeplitzSymMatrix n (fun r => if r = 0 then c 0 - (er 0 + D_cap) else c r) =
      toeplitzSymMatrix n c - ((er 0 + D_cap : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp only [toeplitzSymMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_sub]
    · have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 :=
        Int.natAbs_ne_zero.mpr (fun h0 => hij (Fin.ext (by lia)))
      simp [hij, hne]
  have hΔ_bd : -(er 0 + D_cap) * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ Δ.mulVec v).re := by
    have hre_ge : -‖star v ⬝ᵥ Δ.mulVec v‖ ≤ (star v ⬝ᵥ Δ.mulVec v).re := by
      have := Complex.re_le_norm (-(star v ⬝ᵥ Δ.mulVec v))
      rw [Complex.neg_re, norm_neg] at this; linarith
    have hnorm_ub : ‖star v ⬝ᵥ Δ.mulVec v‖ ≤ (er 0 + D_cap) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      calc ‖star v ⬝ᵥ Δ.mulVec v‖
          = ‖∑ i : Fin n, star (v i) * ∑ j : Fin n, Δ i j * v j‖ := rfl
        _ ≤ ∑ i : Fin n, ‖star (v i) * ∑ j : Fin n, Δ i j * v j‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, ‖v i‖ * ‖∑ j : Fin n, Δ i j * v j‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [norm_mul, norm_star]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖v i‖ * (er (Int.natAbs ((i : ℤ) - (j : ℤ))) * ‖v j‖) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
              (norm_nonneg _)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hT i j) (norm_nonneg _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              er (Int.natAbs ((i : ℤ) - (j : ℤ))) * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h2 : ‖v i‖ * ‖v j‖ ≤ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
            have hm := mul_le_mul_of_nonneg_left h2 (her (Int.natAbs ((i : ℤ) - (j : ℤ))))
            linarith
        _ = ∑ i : Fin n, (∑ j : Fin n, er (Int.natAbs ((i : ℤ) - (j : ℤ)))) * ‖v i‖ ^ 2 := by
            have hsplit_s : ∑ i : Fin n, ∑ j : Fin n,
                  er (Int.natAbs ((i : ℤ) - (j : ℤ))) * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) =
                (∑ i : Fin n, ∑ j : Fin n, er (Int.natAbs ((i : ℤ) - (j : ℤ))) * (‖v i‖ ^ 2 / 2)) +
                (∑ i : Fin n, ∑ j : Fin n, er (Int.natAbs ((i : ℤ) - (j : ℤ))) * (‖v j‖ ^ 2 / 2)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
            have hswap : ∑ i : Fin n, ∑ j : Fin n, er (Int.natAbs ((i : ℤ) - (j : ℤ))) * (‖v j‖ ^ 2 / 2) =
                ∑ i : Fin n, ∑ j : Fin n, er (Int.natAbs ((i : ℤ) - (j : ℤ))) * (‖v i‖ ^ 2 / 2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Int.natAbs_neg, neg_sub]
            rw [hsplit_s, hswap, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : Fin n, (er 0 + D_cap) * ‖v i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [toeplitzRowErr_sum]; linarith [hcap i]
        _ = (er 0 + D_cap) * ∑ i : Fin n, ‖v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    linarith
  have hdot_norm : (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  rw [hdeb_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hdot_norm]
  have hT_eq : (star v ⬝ᵥ T_true.mulVec v).re =
      (star v ⬝ᵥ (toeplitzSymMatrix n c).mulVec v).re + (star v ⬝ᵥ Δ.mulVec v).re := by
    rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  linarith

lemma cayley_unit_circle_identities (t : ℝ) :
    cayleyX t ^ 2 + cayleyY t ^ 2 = 1 ∧
    ‖cayleyUnit t‖ = 1 ∧
    cayleyUnit t = (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hxy : cayleyX t ^ 2 + cayleyY t ^ 2 = 1 := by unfold cayleyX cayleyY; field_simp [hden]; ring
  have hnorm : ‖cayleyUnit t‖ = 1 := by
    have hsq : ‖cayleyUnit t‖ ^ 2 = 1 := by
      unfold cayleyUnit
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      nlinarith [hxy]
    nlinarith [norm_nonneg (cayleyUnit t)]
  have hfrac : cayleyUnit t = (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) := by
    have hdenC : (1 - Complex.I * (t : ℂ)) ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
      linarith
    rw [eq_div_iff hdenC]
    apply Complex.ext
    · unfold cayleyUnit cayleyX cayleyY
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [hden]; ring
    · unfold cayleyUnit cayleyX cayleyY
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp [hden]; ring
  exact ⟨hxy, hnorm, hfrac⟩

lemma cayley_toeplitz_lag_form (M : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (star (cayleyDirVec M t) ⬝ᵥ (toeplitzSymMatrix M c).mulVec (cayleyDirVec M t)).re =
      (M : ℝ) * c 0 + 2 * ∑ j ∈ Finset.Ico 1 M, ((M - j : ℕ) : ℝ) * ((cayleyUnit t) ^ j).re * c j := by
  have hunit : ‖cayleyUnit t‖ = 1 := (cayley_unit_circle_identities t).2.1
  have hmul_inv : star (cayleyUnit t) * cayleyUnit t = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit, one_pow,
      Complex.ofReal_one]
  have hterm : ∀ j k : Fin M,
      (star (cayleyDirVec M t j) * (toeplitzSymMatrix M c j k) * cayleyDirVec M t k).re =
        c (Int.natAbs ((j : ℤ) - (k : ℤ))) * ((cayleyUnit t) ^ Int.natAbs ((j : ℤ) - (k : ℤ))).re := by
    intro j k
    dsimp only [cayleyDirVec, toeplitzSymMatrix, Matrix.of_apply]
    have hstar_pow : ∀ n : ℕ, star (cayleyUnit t ^ n) = (star (cayleyUnit t)) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ihn => rw [pow_succ, pow_succ, star_mul, ihn, mul_comm]
    have hpow : star (cayleyUnit t ^ j.1) * cayleyUnit t ^ k.1 =
        if j.1 ≤ k.1 then cayleyUnit t ^ (k.1 - j.1) else star (cayleyUnit t ^ (j.1 - k.1)) := by
      rw [hstar_pow]
      split_ifs with hjk
      · nth_rw 1 [show k.1 = j.1 + (k.1 - j.1) by lia]
        rw [pow_add, ← mul_assoc,
          show star (cayleyUnit t) ^ j.1 * cayleyUnit t ^ j.1 = 1 by rw [← mul_pow, hmul_inv, one_pow],
          one_mul]
      · have hkj : k.1 ≤ j.1 := by lia
        nth_rw 1 [show j.1 = k.1 + (j.1 - k.1) by lia]
        rw [add_comm k.1 (j.1 - k.1), pow_add, mul_assoc,
          show star (cayleyUnit t) ^ k.1 * cayleyUnit t ^ k.1 = 1 by rw [← mul_pow, hmul_inv, one_pow],
          mul_one, hstar_pow]
    have hre_pow : (star (cayleyUnit t ^ j.1) * cayleyUnit t ^ k.1).re =
        ((cayleyUnit t) ^ Int.natAbs ((j : ℤ) - (k : ℤ))).re := by
      rw [hpow]
      split_ifs with hjk
      · by_cases heq : j.1 = k.1
        · simp [heq]
        · rw [natAbs_sub_of_lt (lt_of_le_of_ne hjk heq)]
      · have hkj : k.1 ≤ j.1 := by lia
        rw [natAbs_sub_of_le hkj, Complex.star_def, Complex.conj_re]
    calc (star (cayleyUnit t ^ j.1) * (c (Int.natAbs ((j : ℤ) - (k : ℤ))) : ℂ) * cayleyDirVec M t k).re
        = (star (cayleyUnit t ^ j.1) * (c (Int.natAbs ((j : ℤ) - (k : ℤ))) : ℂ) * cayleyUnit t ^ k.1).re := rfl
      _ = ((c (Int.natAbs ((j : ℤ) - (k : ℤ))) : ℂ) * (star (cayleyUnit t ^ j.1) * cayleyUnit t ^ k.1)).re := by
            congr 1; ring
      _ = c (Int.natAbs ((j : ℤ) - (k : ℤ))) * (star (cayleyUnit t ^ j.1) * cayleyUnit t ^ k.1).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = _ := by rw [hre_pow]
  have hquad : (star (cayleyDirVec M t) ⬝ᵥ (toeplitzSymMatrix M c).mulVec (cayleyDirVec M t)).re =
      ∑ j : Fin M, ∑ k : Fin M,
        c (Int.natAbs ((j : ℤ) - (k : ℤ))) * ((cayleyUnit t) ^ Int.natAbs ((j : ℤ) - (k : ℤ))).re := by
    simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hterm j k]
  rw [hquad, toeplitz_double_sum_lag M (fun d => c d * ((cayleyUnit t) ^ d).re)]
  simp only [pow_zero, Complex.one_re, mul_one]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Batch23CoerciveMetricAndPivotPrelims
