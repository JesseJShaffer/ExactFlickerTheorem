module

public import RiemannHypothesis.Research.SquierLDLMetricTransportAndNewtonBridge
public import RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SquierComplexLDLAndFiveUPClockHardeningBridge

open Complex Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierLDLMetricTransportAndNewtonBridge

@[expose] public section

/-! # Squier Complex `LDLᴴ` Metric Transport, Spectral Unit-Circle Lock & `ColumnLatticeClock` Trichotomy

1. **Complex Lift (`gaussRatToComplex`):** conjugation-preserving ring hom `GaussRat →+* ℂ` and lifted
   `squierH3C`, `squierL3C`, `squierD3C`, `squierH3InvC`, `burauMat3C` with exact `LDLᴴ` factorization.
2. **Strict Cone Positivity & Constructive `ℂ` Rescaling:** `0 < d₁, d₂, d₃` inside
   `6 u^2 v^2 < u^4 + v^4` (`0 < v < u`), constructively discharging Run 6 `1C`'s diagonal scaling `S`
   over `ℂ` (`S_{ii} = √(d_i(s₂) / d_i(s₁))`) to prove `T₁₂ᴴ H₂⁻¹ T₁₂ = H₁⁻¹`.
3. **Positive Definiteness, Moving-Prime Norm Preservation & Spectral Lock:** `(squierH3InvC s).PosDef`,
   Hermitian norm preservation `‖W_N v‖_{H₁⁻¹}² = ‖v‖_{H₁⁻¹}²` for any finite cone-admissible prime
   loop, unit-circle eigenvalue lock `‖λ‖ = 1`, and telescoping determinant `(-1)^N ∏ ψ₁(π_r)`.
4. **`ColumnLatticeClock` Trichotomy Link (`ℤ[i]` & `ℤ[ω]`):** `row_step = 1` iff `p` splits or ramifies
   vs. `row_step = p` iff `p` is inert, with `period = p` across all three cases. -/

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, Fin.forall_iff_succ.mpr ⟨h1, Fin.forall_iff_succ.mpr ⟨h2, fun i => i.elim0⟩⟩⟩

-- ============================================================================
-- SECTION 1: COMPLEX LIFT `gaussRatToComplex` & LIFTED `LDLᴴ`
-- ============================================================================

/-- Ring homomorphism lifting pure-discrete `GaussRat` into `ℂ`. -/
noncomputable def gaussRatToComplex : GaussRat →+* ℂ where
  toFun z := (z.re : ℂ) + Complex.I * (z.im : ℂ)
  map_one' := by simp
  map_mul' a b := by
    simp only [gaussRat_mul_re, gaussRat_mul_im]; push_cast
    have hmul : ((a.re : ℂ) + Complex.I * (a.im : ℂ)) * ((b.re : ℂ) + Complex.I * (b.im : ℂ)) =
        ((a.re : ℂ) * (b.re : ℂ) + Complex.I ^ 2 * ((a.im : ℂ) * (b.im : ℂ))) +
          Complex.I * ((a.re : ℂ) * (b.im : ℂ) + (a.im : ℂ) * (b.re : ℂ)) := by ring
    rw [hmul, Complex.I_sq]; ring
  map_zero' := by simp
  map_add' a b := by simp only [gaussRat_add_re, gaussRat_add_im]; push_cast; ring

theorem gaussRatToComplex_re_im (z : GaussRat) :
    (gaussRatToComplex z).re = (z.re : ℝ) ∧ (gaussRatToComplex z).im = (z.im : ℝ) := by
  have h : gaussRatToComplex z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    change (z.re : ℂ) + Complex.I * (z.im : ℂ) = _; push_cast; ring
  rw [h]; simp

@[simp] theorem gaussRatToComplex_conj (z : GaussRat) :
    gaussRatToComplex (gaussRatConj z) = starRingEnd ℂ (gaussRatToComplex z) := by
  have h : gaussRatToComplex z = ((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
    change (z.re : ℂ) + Complex.I * (z.im : ℂ) = _; push_cast; ring
  have hc : gaussRatToComplex (gaussRatConj z) = ((z.re : ℝ) : ℂ) - Complex.I * ((z.im : ℝ) : ℂ) := by
    change (z.re : ℂ) + Complex.I * ((-z.im : ℚ) : ℂ) = _; push_cast; ring
  rw [hc, h, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring

@[simp] theorem gaussRatToComplex_rat (q : ℚ) : gaussRatToComplex ⟨q, 0⟩ = (q : ℂ) := by
  change (q : ℂ) + Complex.I * ((0 : ℚ) : ℂ) = (q : ℂ); simp

theorem gaussRatToComplex_normSq (z : GaussRat) : Complex.normSq (gaussRatToComplex z) = (gaussRatNormSq z : ℝ) := by
  rw [Complex.normSq_apply, (gaussRatToComplex_re_im z).1, (gaussRatToComplex_re_im z).2]; unfold gaussRatNormSq; push_cast; ring

/-- Entrywise `Matrix` lift `GaussRat →+* ℂ`. -/
noncomputable def gaussMatToC {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussRat) : Matrix (Fin m) (Fin n) ℂ := A.map gaussRatToComplex

theorem gaussMatToC_one (n : ℕ) : gaussMatToC (1 : Matrix (Fin n) (Fin n) GaussRat) = 1 := by
  apply Matrix.ext; intro i j; by_cases hij : i = j <;> simp [gaussMatToC, Matrix.one_apply, hij]

theorem gaussMatToC_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) GaussRat) (B : Matrix (Fin k) (Fin n) GaussRat) :
    gaussMatToC (A * B) = gaussMatToC A * gaussMatToC B := by
  apply Matrix.ext; intro i j; simp only [gaussMatToC, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem gaussMatToC_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussRat) :
    gaussMatToC (gaussMatDag A) = (gaussMatToC A)ᴴ := by
  apply Matrix.ext; intro i j; simp only [gaussMatToC, gaussMatDag, Matrix.map_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_def, gaussRatToComplex_conj]

theorem gaussMatToC_det3 (A : Matrix (Fin 3) (Fin 3) GaussRat) : (gaussMatToC A).det = gaussRatToComplex A.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp only [gaussMatToC, Matrix.map_apply, map_add, map_sub, map_mul]

noncomputable def squierH3C (s : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (squierH3 s)
noncomputable def squierL3C (s : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (squierL3 s)
noncomputable def squierL3InvC (s : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (squierL3Inv s)
noncomputable def squierD3C (a : ℚ) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (squierD3 a)
noncomputable def squierD3InvC (a : ℚ) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (squierD3Inv a)
noncomputable def squierH3InvC (s : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (squierH3Inv s)
noncomputable def burauMat3C (j : Fin 3) (t : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ := gaussMatToC (burauMat 3 j t)

theorem squierH3C_eq_LDL {s : GaussRat} (hs : gaussRatNormSq s = 1) (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) :
    squierH3C s = squierL3C s * squierD3C (2 * s.re) * Matrix.conjTranspose (squierL3C s) := by
  have h := congrArg gaussMatToC (squierH3_eq_LDL hs ha0 ha1); rwa [gaussMatToC_mul, gaussMatToC_mul, gaussMatToC_conjTranspose] at h

theorem squierH3InvC_eq_LDL (s : GaussRat) : squierH3InvC s = Matrix.conjTranspose (squierL3InvC s) * squierD3InvC (2 * s.re) * squierL3InvC s := by
  unfold squierH3InvC squierH3Inv; rw [gaussMatToC_mul, gaussMatToC_mul, gaussMatToC_conjTranspose]; rfl

theorem squierL3C_mul_inv (s : GaussRat) : squierL3C s * squierL3InvC s = 1 := by unfold squierL3C squierL3InvC; rw [← gaussMatToC_mul, squierL3_mul_inv, gaussMatToC_one]
theorem squierL3InvC_mul (s : GaussRat) : squierL3InvC s * squierL3C s = 1 := by unfold squierL3C squierL3InvC; rw [← gaussMatToC_mul, squierL3Inv_mul, gaussMatToC_one]
theorem squierH3C_isHermitian (s : GaussRat) : (squierH3C s).IsHermitian := by show (squierH3C s)ᴴ = squierH3C s; unfold squierH3C; rw [← gaussMatToC_conjTranspose, squierH3_hermitian]
theorem squierH3InvC_isHermitian (s : GaussRat) : (squierH3InvC s).IsHermitian := by
  show (squierH3InvC s)ᴴ = squierH3InvC s; unfold squierH3InvC squierH3Inv
  rw [← gaussMatToC_conjTranspose, gaussMatDag_mul, gaussMatDag_mul, gaussMatDag_dag, squierD3Inv_hermitian]; simp only [Matrix.mul_assoc]
theorem squierH3InvC_burau_unitary {s : GaussRat} (hs : gaussRatNormSq s = 1) (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) (ha2 : (2 * s.re) ^ 2 - 2 ≠ 0) (j : Fin 3) :
    (burauMat3C j (s ^ 2))ᴴ * squierH3InvC s * burauMat3C j (s ^ 2) = squierH3InvC s := by
  have h := congrArg gaussMatToC (squierH3Inv_burau_unitary hs ha0 ha1 ha2 j); rwa [gaussMatToC_mul, gaussMatToC_mul, gaussMatToC_conjTranspose] at h
theorem squierL3C_det (s : GaussRat) : (squierL3C s).det = 1 := by rw [squierL3C, gaussMatToC_det3, Matrix.det_fin_three]; simp [squierL3]
theorem squierL3InvC_det (s : GaussRat) : (squierL3InvC s).det = 1 := by rw [squierL3InvC, gaussMatToC_det3, Matrix.det_fin_three]; simp [squierL3Inv]
theorem burauMat3C_det (j : Fin 3) (t : GaussRat) : (burauMat3C j t).det = -gaussRatToComplex t := by rw [burauMat3C, gaussMatToC_det3, burauMat_det, map_neg]

-- ============================================================================
-- SECTION 2: STRICT CONE POSITIVITY & CONSTRUCTIVE `ℂ` DIAGONAL RESCALING
-- ============================================================================

/-- Strict `d = 3` Squier unit-circle cone (`0 < v < u`, `6 u^2 v^2 < u^4 + v^4`). -/
def InSquierCone3 (d : GaussInt) : Prop :=
  0 < d.im ∧ d.im < d.re ∧ 6 * d.re ^ 2 * d.im ^ 2 < d.re ^ 4 + d.im ^ 4

noncomputable def squierD1 (s : GaussRat) : ℝ := 2 * (s.re : ℝ)
noncomputable def squierD2 (s : GaussRat) : ℝ := ((2 * (s.re : ℝ)) ^ 2 - 1) / (2 * (s.re : ℝ))
noncomputable def squierD3Real (s : GaussRat) : ℝ := (2 * (s.re : ℝ)) * ((2 * (s.re : ℝ)) ^ 2 - 2) / ((2 * (s.re : ℝ)) ^ 2 - 1)

noncomputable def squierDiagPivot (s : GaussRat) : Fin 3 → ℝ
  | 0 => squierD1 s
  | 1 => squierD2 s
  | 2 => squierD3Real s

/-- Rational Squier cone admissibility (`‖s‖^2 = 1` and all three `LDLᴴ` pivots strictly positive). -/
def IsSquierCone3Rat (s : GaussRat) : Prop :=
  gaussRatNormSq s = 1 ∧ 0 < squierD1 s ∧ 0 < squierD2 s ∧ 0 < squierD3Real s

/-- Strict positivity `0 < d₁, d₂, d₃` inside `6 u^2 v^2 < u^4 + v^4` (`0 < v < u`). -/
theorem squierCone3_diag_pos {d : GaussInt} (hd : InSquierCone3 d) : IsSquierCone3Rat (squierSplitS d) := by
  set s := squierSplitS d; have hd_ne : d ≠ 0 := fun h0 => by rw [h0] at hd; exact lt_irrefl 0 hd.1
  have hns : gaussRatNormSq s = 1 := (squierSplitS_cone_and_17_witness.1 d hd.1 hd.2.1).1
  have him_q : (0 : ℚ) < (d.im : ℚ) := by exact_mod_cast hd.1
  have hlt_q : (d.im : ℚ) < (d.re : ℚ) := by exact_mod_cast hd.2.1
  obtain ⟨ha_pos, h2_pos, h3_pos⟩ := (squierCone_equiv hd_ne).1.mpr ⟨by nlinarith, by exact_mod_cast hd.2.2⟩
  have ha0_q : 0 < 2 * s.re := by rwa [gaussRat_add_conj] at ha_pos
  have ha1_q : 0 < (2 * s.re) ^ 2 - 1 := by rw [squierH2_det hns] at h2_pos; linarith
  have ha2_q : 0 < (2 * s.re) * ((2 * s.re) ^ 2 - 2) := by
    have hns_re : s.re ^ 2 + s.im ^ 2 = 1 := by rw [sq, sq]; exact hns
    rw [squierH3_det hns] at h3_pos
    have hid : 4 * s.re * (s.re ^ 2 - s.im ^ 2) = (2 * s.re) * ((2 * s.re) ^ 2 - 2) := by
      calc 4 * s.re * (s.re ^ 2 - s.im ^ 2) = 2 * s.re * (4 * s.re ^ 2 - 2 * (s.re ^ 2 + s.im ^ 2)) := by ring
        _ = (2 * s.re) * ((2 * s.re) ^ 2 - 2) := by rw [hns_re]; ring
    linarith
  have ha0 : 0 < 2 * (s.re : ℝ) := by exact_mod_cast ha0_q
  have ha1 : 0 < (2 * (s.re : ℝ)) ^ 2 - 1 := by exact_mod_cast ha1_q
  have ha2 : 0 < (2 * (s.re : ℝ)) * ((2 * (s.re : ℝ)) ^ 2 - 2) := by exact_mod_cast ha2_q
  exact ⟨hns, ha0, div_pos ha1 ha0, div_pos ha2 ha1⟩

lemma squierCone3Rat_denoms {s : GaussRat} (hs : IsSquierCone3Rat s) :
    2 * s.re ≠ 0 ∧ (2 * s.re) ^ 2 - 1 ≠ 0 ∧ (2 * s.re) ^ 2 - 2 ≠ 0 := by
  rcases hs with ⟨_, hd1, hd2, hd3⟩; have ha0 : 0 < 2 * (s.re : ℝ) := hd1
  have ha1 : 0 < (2 * (s.re : ℝ)) ^ 2 - 1 := by unfold squierD2 at hd2; rwa [lt_div_iff₀ ha0, zero_mul] at hd2
  have ha2 : 0 < (2 * (s.re : ℝ)) ^ 2 - 2 := by unfold squierD3Real at hd3; rw [lt_div_iff₀ ha1, zero_mul] at hd3; nlinarith
  exact ⟨by exact_mod_cast (show ((2 * s.re : ℚ) : ℝ) ≠ 0 by push_cast; exact ha0.ne'),
    by exact_mod_cast (show (((2 * s.re) ^ 2 - 1 : ℚ) : ℝ) ≠ 0 by push_cast; exact ha1.ne'),
    by exact_mod_cast (show (((2 * s.re) ^ 2 - 2 : ℚ) : ℝ) ≠ 0 by push_cast; exact ha2.ne')⟩

lemma squierCone3Rat_pivots_pos {s : GaussRat} (hs : IsSquierCone3Rat s) (i : Fin 3) : 0 < squierDiagPivot s i := by
  revert i; refine forall_fin3 hs.2.1 hs.2.2.1 hs.2.2.2

private lemma squierD3InvC_eq_diagonal (s : GaussRat) :
    squierD3InvC (2 * s.re) = Matrix.diagonal fun i => (((squierDiagPivot s i)⁻¹ : ℝ) : ℂ) := by
  unfold squierD3InvC squierD3Inv gaussMatToC
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [Matrix.diagonal, squierDiagPivot, squierD1, squierD2, squierD3Real]

/-- Constructive `ℂ` diagonal rescaling `S_{ii} = √(d_i(s₂) / d_i(s₁)) = √(d_i⁻¹(s₁) / d_i⁻¹(s₂))`. -/
noncomputable def squierComplexScale (s₁ s₂ : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => ((Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i) : ℝ) : ℂ)

/-- Constructive `ℂ` moving-prime metric transport `T₁₂ = L_3(s₂) * S(s₁, s₂) * L_3(s₁)⁻¹`. -/
noncomputable def squierComplexTransport (s₁ s₂ : GaussRat) : Matrix (Fin 3) (Fin 3) ℂ :=
  squierL3C s₂ * squierComplexScale s₁ s₂ * squierL3InvC s₁

private lemma matrix_diagonal_conjTranspose (d : Fin 3 → ℂ) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal fun i => star (d i) := by
  apply Matrix.ext; intro i j; by_cases hij : i = j
  · subst hij; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]

private lemma matrix_diagonal_det3 (d : Fin 3 → ℂ) : (Matrix.diagonal d).det = d 0 * d 1 * d 2 := by
  rw [Matrix.det_fin_three]; simp [Matrix.diagonal]

/-- Constructive `ℂ` diagonal rescaling intertwines `D_3(s₂)⁻¹` and `D_3(s₁)⁻¹`. -/
theorem squierComplexScale_intertwines {s₁ s₂ : GaussRat} (hs₁ : IsSquierCone3Rat s₁) (hs₂ : IsSquierCone3Rat s₂) :
    (squierComplexScale s₁ s₂)ᴴ * squierD3InvC (2 * s₂.re) * squierComplexScale s₁ s₂ = squierD3InvC (2 * s₁.re) := by
  rw [squierComplexScale, matrix_diagonal_conjTranspose, squierD3InvC_eq_diagonal, squierD3InvC_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; have hp₁ := squierCone3Rat_pivots_pos hs₁ i; have hp₂ := squierCone3Rat_pivots_pos hs₂ i
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hreal : Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i) * (squierDiagPivot s₂ i)⁻¹ *
        Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i) = (squierDiagPivot s₁ i)⁻¹ := by
    calc Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i) * (squierDiagPivot s₂ i)⁻¹ *
          Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i)
        = (Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i) *
            Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i)) * (squierDiagPivot s₂ i)⁻¹ := by ring
      _ = (squierDiagPivot s₂ i / squierDiagPivot s₁ i) * (squierDiagPivot s₂ i)⁻¹ := by rw [Real.mul_self_sqrt (div_pos hp₂ hp₁).le]
      _ = (squierDiagPivot s₁ i)⁻¹ := by field_simp [hp₁.ne', hp₂.ne']
  simpa only [← Complex.ofReal_mul] using congrArg Complex.ofReal hreal

/-- **Unconditional `ℂ` Moving-Prime Metric Transport (`T₁₂ᴴ * H₂⁻¹ * T₁₂ = H₁⁻¹`):** -/
theorem squierComplexTransport_metric_eq {s₁ s₂ : GaussRat} (hs₁ : IsSquierCone3Rat s₁) (hs₂ : IsSquierCone3Rat s₂) :
    (squierComplexTransport s₁ s₂)ᴴ * squierH3InvC s₂ * squierComplexTransport s₁ s₂ = squierH3InvC s₁ := by
  have hL₂ : squierL3InvC s₂ * squierL3C s₂ = 1 := squierL3InvC_mul s₂
  have hdagL₂ : (squierL3C s₂)ᴴ * (squierL3InvC s₂)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hL₂, Matrix.conjTranspose_one]
  unfold squierComplexTransport; rw [squierH3InvC_eq_LDL s₂, squierH3InvC_eq_LDL s₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc ((squierL3InvC s₁)ᴴ * ((squierComplexScale s₁ s₂)ᴴ * (squierL3C s₂)ᴴ)) *
        ((squierL3InvC s₂)ᴴ * squierD3InvC (2 * s₂.re) * squierL3InvC s₂) *
        (squierL3C s₂ * squierComplexScale s₁ s₂ * squierL3InvC s₁)
      = (squierL3InvC s₁)ᴴ * ((squierComplexScale s₁ s₂)ᴴ * ((squierL3C s₂)ᴴ * (squierL3InvC s₂)ᴴ) *
          squierD3InvC (2 * s₂.re) * (squierL3InvC s₂ * squierL3C s₂) * squierComplexScale s₁ s₂) *
          squierL3InvC s₁ := by simp only [Matrix.mul_assoc]
    _ = (squierL3InvC s₁)ᴴ * squierD3InvC (2 * s₁.re) * squierL3InvC s₁ := by
          rw [hdagL₂, Matrix.mul_one, hL₂, Matrix.mul_one, squierComplexScale_intertwines hs₁ hs₂]

theorem squierComplexTransport_det (s₁ s₂ : GaussRat) :
    (squierComplexTransport s₁ s₂).det =
      ∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s₂ i / squierDiagPivot s₁ i) : ℝ) : ℂ) := by
  unfold squierComplexTransport squierComplexScale
  rw [Matrix.det_mul, Matrix.det_mul, squierL3C_det, squierL3InvC_det, one_mul, mul_one, matrix_diagonal_det3, Fin.prod_univ_three]

-- ============================================================================
-- SECTION 3: POSITIVE DEFINITENESS, NORM PRESERVATION & UNIT-CIRCLE LOCK
-- ============================================================================

private lemma quadForm_conjTranspose_mul (A H : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    star v ⬝ᵥ ((Aᴴ * H * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (H *ᵥ (A *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private lemma mulVec_diagonal_apply (d w : Fin 3 → ℂ) (i : Fin 3) : (Matrix.diagonal d *ᵥ w) i = d i * w i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [Matrix.diagonal_apply_ne, hji.symm]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp

private lemma one_mulVec_local (v : Fin 3 → ℂ) : (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v = v := by
  funext i; simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji.symm]) (fun hi => absurd (Finset.mem_univ i) hi)]; simp

private lemma squierH3InvC_quadForm_eq (s : GaussRat) (v : Fin 3 → ℂ) :
    let w := squierL3InvC s *ᵥ v
    star v ⬝ᵥ (squierH3InvC s *ᵥ v) = ∑ i : Fin 3, (((squierDiagPivot s i)⁻¹ * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  intro w; rw [squierH3InvC_eq_LDL, quadForm_conjTranspose_mul, squierD3InvC_eq_diagonal]
  simp only [dotProduct, mulVec_diagonal_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcw : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    change starRingEnd ℂ (w i) * w i = _; rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  calc star (w i) * ((((squierDiagPivot s i)⁻¹ : ℝ) : ℂ) * w i)
      = (((squierDiagPivot s i)⁻¹ : ℝ) : ℂ) * (star (w i) * w i) := by ring
    _ = (((squierDiagPivot s i)⁻¹ * ‖w i‖ ^ 2 : ℝ) : ℂ) := by rw [hcw]; push_cast; ring

/-- **Positive Definiteness of `H_3(s)⁻¹` on the Cone:** `0 < (star v ⬝ᵥ (H₁⁻¹ *ᵥ v)).re` for `v ≠ 0`. -/
theorem squierH3InvC_posDef {s : GaussRat} (hs : IsSquierCone3Rat s) :
    (squierH3InvC s).PosDef ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re := by
  have hre_pos : ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re := fun v hv => by
    have hqf := squierH3InvC_quadForm_eq s v; set w := squierL3InvC s *ᵥ v
    have hw_ne : w ≠ 0 := fun hw0 => hv (by
      calc v = (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v := (one_mulVec_local v).symm
        _ = (squierL3C s * squierL3InvC s) *ᵥ v := by rw [squierL3C_mul_inv]
        _ = squierL3C s *ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero])
    rcases Function.ne_iff.mp hw_ne with ⟨i₀, hi₀⟩
    have hterm : 0 < (squierDiagPivot s i₀)⁻¹ * ‖w i₀‖ ^ 2 :=
      mul_pos (inv_pos.mpr (squierCone3Rat_pivots_pos hs i₀)) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
    have hre_eq : (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re = ∑ i : Fin 3, (squierDiagPivot s i)⁻¹ * ‖w i‖ ^ 2 := by
      rw [hqf, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [hre_eq]; exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => mul_nonneg
      (inv_nonneg.mpr (squierCone3Rat_pivots_pos hs i).le) (sq_nonneg ‖w i‖)) (Finset.mem_univ i₀))
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (squierH3InvC_isHermitian s) fun v hv => ?_, hre_pos⟩
  have him0 : (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).im = 0 := by
    rw [squierH3InvC_quadForm_eq, Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => Complex.ofReal_im _
  exact Complex.lt_def.mpr ⟨hre_pos v hv, him0.symm⟩

/-- General metric-preserving matrix implies Hermitian norm preservation & `‖λ‖ = 1` eigenvalue lock. -/
theorem hermitian_metric_norm_and_eigen_lock {s : GaussRat} (hs : IsSquierCone3Rat s)
    (W : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * squierH3InvC s * W = squierH3InvC s) :
    (∀ v : Fin 3 → ℂ, (star (W *ᵥ v) ⬝ᵥ (squierH3InvC s *ᵥ (W *ᵥ v))).re = (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re) ∧
    (∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → W *ᵥ v = lam • v → ‖lam‖ = 1) := by
  have hnorm : ∀ v : Fin 3 → ℂ, (star (W *ᵥ v) ⬝ᵥ (squierH3InvC s *ᵥ (W *ᵥ v))).re =
      (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re := fun v => by rw [← quadForm_conjTranspose_mul, hW]
  refine ⟨hnorm, fun lam v hv heig => ?_⟩
  have hqf_eq := hnorm v; rw [heig] at hqf_eq
  have hsmul : star (lam • v) ⬝ᵥ (squierH3InvC s *ᵥ (lam • v)) =
      ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (squierH3InvC s *ᵥ v)) := by
    have hlam : starRingEnd ℂ lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
    have hterm : ∀ i j : Fin 3, star (lam * v i) * (squierH3InvC s i j * (lam * v j)) =
        ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star (v i) * (squierH3InvC s i j * v j)) := fun i j => by
      change starRingEnd ℂ (lam * v i) * (squierH3InvC s i j * (lam * v j)) = _
      rw [map_mul]
      calc (starRingEnd ℂ lam * starRingEnd ℂ (v i)) * (squierH3InvC s i j * (lam * v j))
          = (starRingEnd ℂ lam * lam) * (starRingEnd ℂ (v i) * (squierH3InvC s i j * v j)) := by ring
        _ = ((‖lam‖ ^ 2 : ℝ) : ℂ) * (star (v i) * (squierH3InvC s i j * v j)) := by rw [hlam]; rfl
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, hterm]
  rw [hsmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hqf_eq
  have hpos := (squierH3InvC_posDef hs).2 v hv; have hsq1 : ‖lam‖ ^ 2 = 1 := by nlinarith
  nlinarith [norm_nonneg lam]

/-- Closed-loop `List (GaussInt × Fin 3)` transported Burau chain ending at seed `s_end`. -/
noncomputable def closedPrimeChainC (s_end : GaussRat) : List (GaussInt × Fin 3) → Matrix (Fin 3) (Fin 3) ℂ
  | [] => 1
  | [(π, j)] => let s := squierSplitS π; squierComplexTransport s s_end * burauMat3C j (s ^ 2)
  | (π₁, j₁) :: (π₂, j₂) :: rest =>
    let s₁ := squierSplitS π₁; let s₂ := squierSplitS π₂
    closedPrimeChainC s_end ((π₂, j₂) :: rest) * (squierComplexTransport s₁ s₂ * burauMat3C j₁ (s₁ ^ 2))

private lemma closedPrimeChainC_metric_aux (s_end : GaussRat) (hs_end : IsSquierCone3Rat s_end)
    (p₀ : GaussInt × Fin 3) (rest : List (GaussInt × Fin 3)) (hl : ∀ p ∈ p₀ :: rest, InSquierCone3 p.1) :
    (closedPrimeChainC s_end (p₀ :: rest))ᴴ * squierH3InvC s_end * closedPrimeChainC s_end (p₀ :: rest) =
      squierH3InvC (squierSplitS p₀.1) := by
  induction rest generalizing p₀ with
  | nil =>
    rcases p₀ with ⟨π, j⟩; have hs := squierCone3_diag_pos (hl (π, j) List.mem_cons_self)
    obtain ⟨ha0, ha1, ha2⟩ := squierCone3Rat_denoms hs; dsimp only [closedPrimeChainC]; rw [Matrix.conjTranspose_mul]
    calc ((burauMat3C j (squierSplitS π ^ 2))ᴴ * (squierComplexTransport (squierSplitS π) s_end)ᴴ) * squierH3InvC s_end *
          (squierComplexTransport (squierSplitS π) s_end * burauMat3C j (squierSplitS π ^ 2))
        = (burauMat3C j (squierSplitS π ^ 2))ᴴ * ((squierComplexTransport (squierSplitS π) s_end)ᴴ * squierH3InvC s_end *
            squierComplexTransport (squierSplitS π) s_end) * burauMat3C j (squierSplitS π ^ 2) := by simp only [Matrix.mul_assoc]
      _ = squierH3InvC (squierSplitS π) := by rw [squierComplexTransport_metric_eq hs hs_end, squierH3InvC_burau_unitary hs.1 ha0 ha1 ha2 j]
  | cons p₂ rest' ih =>
    rcases p₀ with ⟨π₁, j₁⟩; rcases p₂ with ⟨π₂, j₂⟩
    have hs₁ := squierCone3_diag_pos (hl (π₁, j₁) List.mem_cons_self)
    have hs₂ := squierCone3_diag_pos (hl (π₂, j₂) (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨ha0, ha1, ha2⟩ := squierCone3Rat_denoms hs₁
    have iht := ih (π₂, j₂) fun q hq => hl q (List.mem_cons_of_mem _ hq)
    dsimp only [closedPrimeChainC]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (((burauMat3C j₁ (squierSplitS π₁ ^ 2))ᴴ * (squierComplexTransport (squierSplitS π₁) (squierSplitS π₂))ᴴ) *
            (closedPrimeChainC s_end ((π₂, j₂) :: rest'))ᴴ) * squierH3InvC s_end *
          (closedPrimeChainC s_end ((π₂, j₂) :: rest') * (squierComplexTransport (squierSplitS π₁) (squierSplitS π₂) * burauMat3C j₁ (squierSplitS π₁ ^ 2)))
        = (burauMat3C j₁ (squierSplitS π₁ ^ 2))ᴴ * ((squierComplexTransport (squierSplitS π₁) (squierSplitS π₂))ᴴ *
              ((closedPrimeChainC s_end ((π₂, j₂) :: rest'))ᴴ * squierH3InvC s_end * closedPrimeChainC s_end ((π₂, j₂) :: rest')) *
              squierComplexTransport (squierSplitS π₁) (squierSplitS π₂)) * burauMat3C j₁ (squierSplitS π₁ ^ 2) := by simp only [Matrix.mul_assoc]
      _ = squierH3InvC (squierSplitS π₁) := by rw [iht, squierComplexTransport_metric_eq hs₁ hs₂, squierH3InvC_burau_unitary hs₁.1 ha0 ha1 ha2 j₁]

private lemma closedPrimeChainC_det_aux (s_end : GaussRat) (hs_end : IsSquierCone3Rat s_end)
    (p₀ : GaussInt × Fin 3) (rest : List (GaussInt × Fin 3)) (hl : ∀ p ∈ p₀ :: rest, InSquierCone3 p.1) :
    (closedPrimeChainC s_end (p₀ :: rest)).det =
      (∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS p₀.1) i) : ℝ) : ℂ)) *
        (-1 : ℂ) ^ (p₀ :: rest).length * ((p₀ :: rest).map fun p => gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt p.1))).prod := by
  induction rest generalizing p₀ with
  | nil =>
    rcases p₀ with ⟨π, j⟩; have hd := hl (π, j) List.mem_cons_self
    have hψ := (squierSplitS_cone_and_17_witness.1 π hd.1 hd.2.1).2.1
    dsimp only [closedPrimeChainC]; rw [Matrix.det_mul, squierComplexTransport_det, burauMat3C_det, hψ]
    have hprod : ∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s_end i / squierDiagPivot (squierSplitS π) i) : ℝ) : ℂ) =
        ∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS π) i) : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun i _ => by rw [Real.sqrt_div (squierCone3Rat_pivots_pos hs_end i).le]
    rw [hprod]; simp [pow_one]
  | cons p₂ rest' ih =>
    rcases p₀ with ⟨π₁, j₁⟩; rcases p₂ with ⟨π₂, j₂⟩
    have hd₁ := hl (π₁, j₁) List.mem_cons_self
    have hs₂ := squierCone3_diag_pos (hl (π₂, j₂) (List.mem_cons_of_mem _ List.mem_cons_self))
    have hψ₁ := (squierSplitS_cone_and_17_witness.1 π₁ hd₁.1 hd₁.2.1).2.1
    have iht := ih (π₂, j₂) fun q hq => hl q (List.mem_cons_of_mem _ hq)
    dsimp only [closedPrimeChainC]; rw [Matrix.det_mul, Matrix.det_mul, iht, squierComplexTransport_det, burauMat3C_det, hψ₁]
    have hprod : (∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS π₂) i) : ℝ) : ℂ)) *
          (∏ i : Fin 3, ((Real.sqrt (squierDiagPivot (squierSplitS π₂) i / squierDiagPivot (squierSplitS π₁) i) : ℝ) : ℂ)) =
        ∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS π₁) i) : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
      have hreal : (Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS π₂) i)) *
            Real.sqrt (squierDiagPivot (squierSplitS π₂) i / squierDiagPivot (squierSplitS π₁) i) =
          Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS π₁) i) := by
        rw [Real.sqrt_div (squierCone3Rat_pivots_pos hs₂ i).le]
        field_simp [(Real.sqrt_pos.mpr (squierCone3Rat_pivots_pos hs₂ i)).ne']
      simpa only [Complex.ofReal_mul, Complex.ofReal_div] using congrArg Complex.ofReal hreal
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    set A := ∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s_end i) / Real.sqrt (squierDiagPivot (squierSplitS π₂) i) : ℝ) : ℂ)
    set B := ∏ i : Fin 3, ((Real.sqrt (squierDiagPivot (squierSplitS π₂) i / squierDiagPivot (squierSplitS π₁) i) : ℝ) : ℂ)
    set P := (rest'.map fun p => gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt p.1))).prod
    calc (A * (-1 : ℂ) ^ (rest'.length + 1) * (gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt π₂)) * P)) *
          (B * -gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt π₁)))
        = (A * B) * ((-1 : ℂ) ^ (rest'.length + 1) * -1) * (gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt π₁)) *
            (gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt π₂)) * P)) := by ring
      _ = _ := by rw [hprod]; ring

/-- **Closed Prime-Loop Norm Preservation, Unit-Circle Eigenvalue Lock & `ψ₁` Determinant:** -/
theorem closedPrimeLoop_norm_eigen_det (p₀ : GaussInt × Fin 3) (rest : List (GaussInt × Fin 3))
    (hl : ∀ p ∈ p₀ :: rest, InSquierCone3 p.1) :
    let s₁ := squierSplitS p₀.1; let W := closedPrimeChainC s₁ (p₀ :: rest)
    (Wᴴ * squierH3InvC s₁ * W = squierH3InvC s₁) ∧
    (∀ v : Fin 3 → ℂ, (star (W *ᵥ v) ⬝ᵥ (squierH3InvC s₁ *ᵥ (W *ᵥ v))).re = (star v ⬝ᵥ (squierH3InvC s₁ *ᵥ v)).re) ∧
    (∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → W *ᵥ v = lam • v → ‖lam‖ = 1) ∧
    W.det = (-1 : ℂ) ^ (p₀ :: rest).length *
      ((p₀ :: rest).map fun p => gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt p.1))).prod := by
  intro s₁ W; have hs₁ := squierCone3_diag_pos (hl p₀ List.mem_cons_self)
  have hW := closedPrimeChainC_metric_aux s₁ hs₁ p₀ rest hl
  have hspec := hermitian_metric_norm_and_eigen_lock hs₁ W hW
  have hdet := closedPrimeChainC_det_aux s₁ hs₁ p₀ rest hl
  have h1 : (∏ i : Fin 3, ((Real.sqrt (squierDiagPivot s₁ i) / Real.sqrt (squierDiagPivot s₁ i) : ℝ) : ℂ)) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [div_self (Real.sqrt_pos.mpr (squierCone3Rat_pivots_pos hs₁ i)).ne', Complex.ofReal_one]
  rw [h1, one_mul] at hdet; exact ⟨hW, hspec.1, hspec.2, hdet⟩

-- ============================================================================
-- SECTION 4: `ColumnLatticeClock` TRICHOTOMY FOR `ℤ[i]` & `ℤ[ω]`
-- ============================================================================

private lemma nat_prime_dvd_sq_cases {p n : ℕ} (hp : Nat.Prime p) (hn2 : 2 ≤ n) (hdvd : n ∣ p * p) : n = p ∨ n = p * p := by
  have hq := Nat.minFac_prime (by linarith : n ≠ 1)
  have hq_eq : n.minFac = p := (hp.eq_one_or_self_of_dvd n.minFac ((hq.dvd_mul.mp (dvd_trans (Nat.minFac_dvd n) hdvd)).elim id id)).resolve_left hq.ne_one
  rcases hq_eq ▸ Nat.minFac_dvd n with ⟨k, hk⟩
  rcases hp.eq_one_or_self_of_dvd k ((Nat.mul_dvd_mul_iff_left hp.pos).mp (hk ▸ hdvd)) with rfl | rfl
  · left; simpa using hk
  · right; exact hk

private lemma nat_gcd_sq_dvd_prime_eq_one {p g : ℕ} (hp : Nat.Prime p) (hgg : g * g ∣ p) : g = 1 := by
  by_contra hne; rcases eq_or_lt_of_le (Nat.zero_le g) with rfl | hgpos
  · rw [zero_mul, zero_dvd_iff] at hgg; linarith [hp.pos]
  · have hg2 : 2 ≤ g := (eq_or_lt_of_le hgpos).elim (fun h => absurd h.symm hne) id
    have hq := Nat.minFac_prime (by linarith : g ≠ 1)
    have hq_eq : g.minFac = p := (hp.eq_one_or_self_of_dvd _ (dvd_trans (Nat.minFac_dvd g) (dvd_trans (dvd_mul_right g g) hgg))).resolve_left hq.ne_one
    have hpp_le : p * p ≤ p := Nat.le_of_dvd hp.pos (hq_eq ▸ mul_dvd_mul (Nat.minFac_dvd g) (Nat.minFac_dvd g) |>.trans hgg)
    nlinarith [hp.two_le]

/-- **Gaussian `ℤ[i]` `ColumnLatticeClock` Trichotomy Iff (`ofGaussFPSKClock`):** -/
theorem gauss_columnLatticeClock_rowStep_iff {p : ℕ} (hp : Nat.Prime p)
    {π : GaussInt} (hπ : isGaussPrimaryPrime π) (hdvd : π ∣ ⟨(p : ℤ), 0⟩) :
    let clk := ofGaussFPSKClock (mkFPSKRowClock π)
    clk.period = p ∧ (clk.row_step = 1 ↔ p = 2 ∨ p % 4 = 1) ∧ (clk.row_step = p ↔ p % 4 = 3) := by
  intro clk; have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1])
  have hspec := ofGaussFPSKClock_spec hπ_ne 0 0
  have hn_cast : ((gaussNormSq π).toNat : ℤ) = gaussNormSq π := Int.toNat_of_nonneg (by linarith [hπ.2.1])
  have hn2 : 2 ≤ (gaussNormSq π).toNat := by exact_mod_cast (by rw [hn_cast]; exact hπ.2.1 : 2 ≤ ((gaussNormSq π).toNat : ℤ))
  have hdvd_nat : (gaussNormSq π).toNat ∣ p * p := by
    rcases hdvd with ⟨γ, hγ⟩; have hm := congrArg gaussNormSq hγ; rw [gaussNormSq_mul] at hm
    exact Int.ofNat_dvd.mp ⟨gaussNormSq γ, by rw [hn_cast, Nat.cast_mul]; simpa [gaussNormSq] using hm⟩
  have hg_eq : clk.row_step = Int.gcd π.re π.im := by dsimp only [clk, ofGaussFPSKClock, mkFPSKRowClock]; rw [ite_eq_right hπ_ne]
  have hp4_cases : p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hp.eq_two_or_odd' with h2 | hodd; · exact Or.inl h2
    · right; have hlt4 := Nat.mod_lt p (by norm_num : 0 < 4)
      have h12 : p % 2 = (p % 4) % 2 := by
        conv_lhs => rw [← Nat.div_add_mod p 4, show 4 * (p / 4) + p % 4 = p % 4 + 2 * (2 * (p / 4)) by ring, Nat.add_mul_mod_self_left]
      rw [Nat.odd_iff.mp hodd] at h12
      match hm : p % 4 with
      | 0 => rw [hm] at h12; norm_num at h12 | 1 => exact Or.inl rfl | 2 => rw [hm] at h12; norm_num at h12
      | 3 => exact Or.inr rfl | k + 4 => rw [hm] at hlt4; linarith
  rcases nat_prime_dvd_sq_cases hp hn2 hdvd_nat with hnp | hnpp
  · have hns_p : gaussNormSq π = (p : ℤ) := by rw [← hn_cast, hnp]
    have hg1 : clk.row_step = 1 := nat_gcd_sq_dvd_prime_eq_one hp (by
      rcases hg_eq ▸ Int.gcd_dvd_left π.re π.im with ⟨a, ha⟩; rcases hg_eq ▸ Int.gcd_dvd_right π.re π.im with ⟨b, hb⟩
      exact Int.ofNat_dvd.mp ⟨a * a + b * b, by rw [Nat.cast_mul, ← hns_p]; unfold gaussNormSq; rw [ha, hb]; ring⟩)
    have hper : clk.period = p := by
      have hpr := hspec.2.2.2.1; change clk.period * clk.row_step = (gaussNormSq π).toNat at hpr
      rw [hg1, mul_one, hnp] at hpr; exact hpr
    have hnot3 : p % 4 ≠ 3 := fun hp3 => by
      have hsq4 : ∀ x : ℤ, (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := fun x => by
        have hx := Int.mul_ediv_add_emod x 2; have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0); have h2 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
        by_cases hr : x % 2 = 0
        · left; have hx0 : x = 2 * (x / 2) := by linarith
          rw [show x * x = 4 * ((x / 2) * (x / 2)) from calc
            x * x = (2 * (x / 2)) * (2 * (x / 2)) := by rw [← hx0]
            _ = 4 * ((x / 2) * (x / 2)) := by ring, Int.mul_emod_right]
        · right; have hr1 : x % 2 = 1 := le_antisymm (by linarith) (Int.add_one_le_of_lt (lt_of_le_of_ne h0 (Ne.symm hr)))
          have hx1 : x = 2 * (x / 2) + 1 := by linarith
          rw [show x * x = 4 * ((x / 2) * (x / 2) + (x / 2)) + 1 from calc
            x * x = (2 * (x / 2) + 1) * (2 * (x / 2) + 1) := by rw [← hx1]
            _ = 4 * ((x / 2) * (x / 2) + (x / 2)) + 1 := by ring, add_comm, Int.add_mul_emod_self_left]; norm_num
      have hmod : (π.re * π.re + π.im * π.im) % 4 = 3 := by change gaussNormSq π % 4 = 3; rw [hns_p]; exact_mod_cast hp3
      rcases hsq4 π.re with ha | ha <;> rcases hsq4 π.im with hb | hb <;> rw [Int.add_emod, ha, hb] at hmod <;> norm_num at hmod
    exact ⟨hper, ⟨fun _ => hp4_cases.elim Or.inl (fun h => h.elim Or.inr (fun h3 => absurd h3 hnot3)), fun _ => hg1⟩,
      ⟨fun hp1 => absurd hp1 (by linarith [hp.two_le]), fun h3 => absurd h3 hnot3⟩⟩
  · have hns_pp : gaussNormSq π = (p : ℤ) * (p : ℤ) := by rw [← hn_cast, hnpp, Nat.cast_mul]
    rcases hdvd with ⟨γ, hγ⟩
    have hm' : (p : ℤ) * (p : ℤ) * 1 = (p : ℤ) * (p : ℤ) * gaussNormSq γ := by
      have hm := congrArg gaussNormSq hγ; rw [gaussNormSq_mul, hns_pp] at hm; rw [mul_one]; simpa [gaussNormSq] using hm
    have hγ_ns : gaussNormSq γ = 1 := (mul_left_cancel₀ (by exact_mod_cast (mul_pos hp.pos hp.pos).ne' : (p : ℤ) * (p : ℤ) ≠ 0) hm').symm
    have hpQ : gaussInPrimaryQ1 ⟨(p : ℤ), 0⟩ := ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩
    have hγ_cases : γ = 1 ∨ γ = -1 ∨ γ = gaussI ∨ γ = -gaussI := by
      rcases γ with ⟨a, b⟩; have hsq : a * a + b * b = 1 := hγ_ns
      have htri : ∀ x : ℤ, -1 ≤ x → x ≤ 1 → x = -1 ∨ x = 0 ∨ x = 1 := fun x hx0 hx1 =>
        (eq_or_lt_of_le hx0).elim (fun h => Or.inl h.symm) fun hlt0 =>
          (eq_or_lt_of_le (Int.add_one_le_of_lt hlt0)).elim (fun h => Or.inr (Or.inl (by linarith))) fun hlt1 =>
            Or.inr (Or.inr (le_antisymm hx1 (Int.add_one_le_of_lt hlt1)))
      have ha3 := htri a (by nlinarith) (by nlinarith)
      have hb3 := htri b (by nlinarith) (by nlinarith)
      rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | (exfalso; norm_num at hsq)
    have hγ_eq1 : γ = 1 := by
      rcases hγ_cases with rfl | rfl | rfl | rfl
      · rfl
      all_goals (exfalso; have h1 := hpQ.1; have h2 := hpQ.2; rw [hγ] at h1 h2; simp [gaussI] at h1 h2; linarith [hπ.1.1, hπ.1.2])
    have hπ_eq : π = ⟨(p : ℤ), 0⟩ := by rw [hγ, hγ_eq1, mul_one]
    have hgp : clk.row_step = p := by rw [hg_eq, hπ_eq, Int.gcd_zero_right, Int.natAbs_natCast]
    have hper : clk.period = p := Nat.eq_of_mul_eq_mul_right hp.pos (by
      have hpr := hspec.2.2.2.1; change clk.period * clk.row_step = (gaussNormSq π).toNat at hpr; rwa [hgp, hnpp] at hpr)
    have hp3 : p % 4 = 3 := by
      rcases hp4_cases with rfl | hp1 | hp3
      · exfalso; have h11 := ((gauss_prime_trichotomy hp).1 rfl).2.1
        have hr := congrArg GaussInt.re (hπ.2.2 ⟨1, 1⟩ h11.1 h11.2.1 ⟨⟨1, -1⟩, by rw [hπ_eq]; ext <;> simp⟩)
        rw [hπ_eq] at hr; norm_num at hr
      · exfalso; obtain ⟨d, hd, _, _, hns_d, hdvd_d, _⟩ := (gauss_prime_trichotomy hp).2.1 hp1
        have heq := hπ.2.2 d hd.1 hd.2.1 ⟨gaussConj d, by rw [hπ_eq, hdvd_d]⟩
        rw [heq, hns_pp] at hns_d; nlinarith [hp.two_le]
      · exact hp3
    exact ⟨hper, ⟨fun h1p => absurd h1p (by linarith [hp.two_le]),
      fun h => h.elim (fun h2 => by rw [h2] at hp3; norm_num at hp3) (fun h1 => by linarith)⟩,
      ⟨fun _ => hp3, fun _ => hgp⟩⟩

/-- **Eisenstein `ℤ[ω]` `ColumnLatticeClock` Trichotomy (`mkEisenColumnLatticeClock`):** -/
theorem eisen_columnLatticeClock_rowStep_iff {p : ℕ} (hp : Nat.Prime p)
    {π : EisenInt} (hπ : isEisenPrimaryPrime π) (hdvd : π ∣ ⟨(p : ℤ), 0⟩) :
    let clk := mkEisenColumnLatticeClock π
    clk.period = p ∧ (clk.row_step = 1 ↔ p = 3 ∨ p % 3 = 1) ∧ (clk.row_step = p ↔ p % 3 = 2) := by
  intro clk; have hπ_ne : π ≠ 0 := (eisenNormSq_pos_iff π).mp (by linarith [hπ.2.1])
  have hspec := mkEisenColumnLatticeClock_spec hπ_ne 0 0
  have hn_cast : ((eisenNormSq π).toNat : ℤ) = eisenNormSq π := Int.toNat_of_nonneg (by linarith [hπ.2.1])
  have hn2 : 2 ≤ (eisenNormSq π).toNat := by exact_mod_cast (by rw [hn_cast]; exact hπ.2.1 : 2 ≤ ((eisenNormSq π).toNat : ℤ))
  have hdvd_nat : (eisenNormSq π).toNat ∣ p * p := by
    rcases hdvd with ⟨γ, hγ⟩; have hm := congrArg eisenNormSq hγ; rw [eisenNormSq_mul] at hm
    exact Int.ofNat_dvd.mp ⟨eisenNormSq γ, by rw [hn_cast, Nat.cast_mul]; simpa [eisenNormSq] using hm⟩
  have hg_eq : clk.row_step = Int.gcd π.re π.om := by dsimp only [clk, mkEisenColumnLatticeClock]; rw [ite_eq_right hπ_ne]
  have hp3_cases : p = 3 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt3 := Nat.mod_lt p (by norm_num : 0 < 3)
    match hm : p % 3 with
    | 0 => exact Or.inl ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm)).resolve_left (by norm_num)).symm
    | 1 => exact Or.inr (Or.inl rfl) | 2 => exact Or.inr (Or.inr rfl) | k + 3 => rw [hm] at hlt3; linarith
  rcases nat_prime_dvd_sq_cases hp hn2 hdvd_nat with hnp | hnpp
  · have hns_p : eisenNormSq π = (p : ℤ) := by rw [← hn_cast, hnp]
    have hg1 : clk.row_step = 1 := nat_gcd_sq_dvd_prime_eq_one hp (by
      rcases hg_eq ▸ Int.gcd_dvd_left π.re π.om with ⟨a, ha⟩; rcases hg_eq ▸ Int.gcd_dvd_right π.re π.om with ⟨b, hb⟩
      exact Int.ofNat_dvd.mp ⟨a * a - a * b + b * b, by rw [Nat.cast_mul, ← hns_p]; unfold eisenNormSq; rw [ha, hb]; ring⟩)
    have hper : clk.period = p := by have hpr := hspec.2.2.2.1; rw [hg1, mul_one, hnp] at hpr; exact hpr
    have hnot2 : p % 3 ≠ 2 := fun hp2 => by
      have h4 : (2 * π.re - π.om) ^ 2 + 3 * π.om ^ 2 = 4 * (p : ℤ) := by rw [← hns_p]; unfold eisenNormSq; ring
      have hmod : ((2 * π.re - π.om) ^ 2) % 3 = 2 := by
        rw [show (2 * π.re - π.om) ^ 2 = 4 * (p : ℤ) + (-(π.om ^ 2)) * 3 by linarith,
          Int.add_mul_emod_self_right, Int.mul_emod, show ((p : ℤ) % 3) = 2 by exact_mod_cast hp2]; norm_num
      set r := (2 * π.re - π.om) % 3; have hsq_mod : (r * r) % 3 = 2 := by dsimp only [r]; rw [← Int.mul_emod, ← pow_two]; exact hmod
      have hr_bd : 0 ≤ r ∧ r < 3 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      rcases eq_or_lt_of_le hr_bd.1 with h0 | hpos; · rw [← h0] at hsq_mod; norm_num at hsq_mod
      · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hpos) with h1 | hgt1; · rw [← h1] at hsq_mod; norm_num at hsq_mod
        · rw [show r = 2 by linarith [Int.add_one_le_of_lt hgt1]] at hsq_mod; norm_num at hsq_mod
    exact ⟨hper, ⟨fun _ => hp3_cases.elim Or.inl (fun h => h.elim Or.inr (fun h2 => absurd h2 hnot2)), fun _ => hg1⟩,
      ⟨fun hp1 => absurd hp1 (by linarith [hp.two_le]), fun h2 => absurd h2 hnot2⟩⟩
  · have hns_pp : eisenNormSq π = (p : ℤ) * (p : ℤ) := by rw [← hn_cast, hnpp, Nat.cast_mul]
    rcases hdvd with ⟨γ, hγ⟩
    have hm' : (p : ℤ) * (p : ℤ) * 1 = (p : ℤ) * (p : ℤ) * eisenNormSq γ := by
      have hm := congrArg eisenNormSq hγ; rw [eisenNormSq_mul, hns_pp] at hm; rw [mul_one]; simpa [eisenNormSq] using hm
    have hγ_ns : eisenNormSq γ = 1 := (mul_left_cancel₀ (by exact_mod_cast (mul_pos hp.pos hp.pos).ne' : (p : ℤ) * (p : ℤ) ≠ 0) hm').symm
    have hpS : eisenInPrimaryS6 ⟨(p : ℤ), 0⟩ := ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩
    have hγ_eq1 : γ = 1 := by
      rcases (eisenNormSq_eq_one_iff γ).mp hγ_ns with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      all_goals (exfalso; have h1 := hpS.1; have h2 := hpS.2; rw [hγ] at h1 h2; simp [eisenZeta6] at h1 h2; linarith [hπ.1.1, hπ.1.2])
    have hπ_eq : π = ⟨(p : ℤ), 0⟩ := by rw [hγ, hγ_eq1, mul_one]
    have hgp : clk.row_step = p := by rw [hg_eq, hπ_eq, Int.gcd_zero_right, Int.natAbs_natCast]
    have hper : clk.period = p := Nat.eq_of_mul_eq_mul_right hp.pos (by
      have hpr := hspec.2.2.2.1; change clk.period * clk.row_step = (eisenNormSq π).toNat at hpr; rwa [hgp, hnpp] at hpr)
    have hp2 : p % 3 = 2 := by
      rcases hp3_cases with rfl | hp1 | hp2
      · exfalso; have h21 : isEisenPrimaryPrime ⟨2, 1⟩ :=
          (eisenPrime_iff_squareCutoff ⟨by norm_num, by norm_num⟩ (by norm_num [eisenNormSq])).mpr
            fun δ _ hδ2 hsq _ => by unfold eisenNormSq at hδ2 hsq; nlinarith
        have ho := congrArg EisenInt.om (hπ.2.2 ⟨2, 1⟩ h21.1 h21.2.1 ⟨⟨1, -1⟩, by rw [hπ_eq]; ext <;> simp⟩)
        rw [hπ_eq] at ho; norm_num at ho
      · exfalso; have hnd3 : ¬ (3 ∣ p) := fun hd3 => by rw [Nat.dvd_iff_mod_eq_zero.mp hd3] at hp1; norm_num at hp1
        have hlock := eisenRotor_realAxis_chi3_lock p hp.pos hnd3
        have hre : (-1 : ℤ) ^ eisenBigOmega ⟨(p : ℤ), 0⟩ = chi3Int (p : ℤ) := congrArg EisenInt.re (hlock.1.symm.trans hlock.2)
        rw [← hπ_eq, eisenBigOmega_prime hπ, pow_one] at hre
        have hc3 : chi3Int (p : ℤ) = 1 := by
          unfold chi3Int; rw [ite_eq_right (by exact_mod_cast (by linarith : p % 3 ≠ 0)), ite_eq_left (by exact_mod_cast hp1)]
        linarith
      · exact hp2
    exact ⟨hper, ⟨fun h1p => absurd h1p (by linarith [hp.two_le]),
      fun h => h.elim (fun h3 => by rw [h3] at hp2; norm_num at hp2) (fun h1 => by linarith)⟩,
      ⟨fun _ => hp2, fun _ => hgp⟩⟩

/-- **Master Summary Theorem for `SquierComplexLDLAndFiveUPClockHardeningBridge`:** -/
theorem squier_complex_ldl_and_fiveup_clock_hardening_summary :
    (∀ z : GaussRat, gaussRatToComplex (gaussRatConj z) = starRingEnd ℂ (gaussRatToComplex z)) ∧
    (∀ {s : GaussRat}, gaussRatNormSq s = 1 → 2 * s.re ≠ 0 → (2 * s.re) ^ 2 - 1 ≠ 0 →
      squierH3C s = squierL3C s * squierD3C (2 * s.re) * Matrix.conjTranspose (squierL3C s)) ∧
    (∀ {d : GaussInt}, InSquierCone3 d → IsSquierCone3Rat (squierSplitS d)) ∧
    (∀ {s₁ s₂ : GaussRat}, IsSquierCone3Rat s₁ → IsSquierCone3Rat s₂ →
      (squierComplexTransport s₁ s₂)ᴴ * squierH3InvC s₂ * squierComplexTransport s₁ s₂ = squierH3InvC s₁) ∧
    (∀ {s : GaussRat}, IsSquierCone3Rat s →
      (squierH3InvC s).PosDef ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re) ∧
    (∀ (p₀ : GaussInt × Fin 3) (rest : List (GaussInt × Fin 3)), (∀ p ∈ p₀ :: rest, InSquierCone3 p.1) →
      let s₁ := squierSplitS p₀.1; let W := closedPrimeChainC s₁ (p₀ :: rest)
      (∀ v : Fin 3 → ℂ, (star (W *ᵥ v) ⬝ᵥ (squierH3InvC s₁ *ᵥ (W *ᵥ v))).re = (star v ⬝ᵥ (squierH3InvC s₁ *ᵥ v)).re) ∧
      (∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → W *ᵥ v = lam • v → ‖lam‖ = 1) ∧
      W.det = (-1 : ℂ) ^ (p₀ :: rest).length *
        ((p₀ :: rest).map fun p => gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt p.1))).prod) ∧
    (∀ {p : ℕ}, Nat.Prime p →
      (∀ {π : GaussInt}, isGaussPrimaryPrime π → π ∣ ⟨(p : ℤ), 0⟩ →
        (ofGaussFPSKClock (mkFPSKRowClock π)).period = p ∧
        ((ofGaussFPSKClock (mkFPSKRowClock π)).row_step = 1 ↔ p = 2 ∨ p % 4 = 1) ∧
        ((ofGaussFPSKClock (mkFPSKRowClock π)).row_step = p ↔ p % 4 = 3)) ∧
      (∀ {π : EisenInt}, isEisenPrimaryPrime π → π ∣ ⟨(p : ℤ), 0⟩ →
        (mkEisenColumnLatticeClock π).period = p ∧
        ((mkEisenColumnLatticeClock π).row_step = 1 ↔ p = 3 ∨ p % 3 = 1) ∧
        ((mkEisenColumnLatticeClock π).row_step = p ↔ p % 3 = 2))) :=
  ⟨gaussRatToComplex_conj, fun hs ha0 ha1 => squierH3C_eq_LDL hs ha0 ha1,
   fun hd => squierCone3_diag_pos hd, fun hs₁ hs₂ => squierComplexTransport_metric_eq hs₁ hs₂,
   fun hs => squierH3InvC_posDef hs,
   fun p₀ rest hl => ⟨(closedPrimeLoop_norm_eigen_det p₀ rest hl).2.1,
     (closedPrimeLoop_norm_eigen_det p₀ rest hl).2.2.1, (closedPrimeLoop_norm_eigen_det p₀ rest hl).2.2.2⟩,
   fun hp => ⟨fun hπ hdvd => gauss_columnLatticeClock_rowStep_iff hp hπ hdvd,
     fun hπ hdvd => eisen_columnLatticeClock_rowStep_iff hp hπ hdvd⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SquierComplexLDLAndFiveUPClockHardeningBridge
