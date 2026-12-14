module

public import RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
public import RiemannHypothesis.Research.PolyaChebyshevMomentEngine
public import RiemannHypothesis.Research.DirichletCharTuranBoxEngine
public import RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranTailAndMono
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranBoxEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine

/-! # Low-Weight Hecke `θ_{4k}` Preliminaries: Modular Inversion, Positivity & Radial Turán Engine -/

-- SECTION 1: HARMONIC COEFFICIENTS (`n = 1..7`) & MODULAR INVERSION

private lemma g2c_apply (z : GaussInt) : gaussIntToComplex z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := rfl
private lemma g2c_normSq (z : GaussInt) : Complex.normSq (gaussIntToComplex z) = (gaussNormSq z : ℝ) := by
  rw [g2c_apply]; simp [Complex.normSq_apply, gaussNormSq]

private lemma q1NormFinset_eq_filter_le7 {n : ℕ} (hn : n ≤ 7) :
    q1NormFinset n = ({⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩} : Finset GaussInt).filter (fun α => gaussNormSq α = (n : ℤ)) := by
  ext α; rw [Finset.mem_filter, mem_q1NormFinset_iff]; constructor
  · rintro ⟨hQ, hns⟩; refine ⟨?_, hns⟩
    have hre1 : 1 ≤ α.re := Int.add_one_le_of_lt hQ.1
    have hre2 : α.re ≤ 2 := by unfold gaussNormSq at hns; nlinarith [hQ.2]
    have him2 : α.im ≤ 2 := by unfold gaussNormSq at hns; nlinarith [hQ.1]
    have h12 : α.re = 1 ∨ α.re = 2 := by rcases eq_or_lt_of_le hre1 with h | h; exact Or.inl h.symm; exact Or.inr (by linarith)
    have h012 : α.im = 0 ∨ α.im = 1 ∨ α.im = 2 := by
      rcases eq_or_lt_of_le hQ.2 with h | h; exact Or.inl h.symm
      rcases eq_or_lt_of_le (Int.add_one_le_of_lt h) with h1 | h1; exact Or.inr (Or.inl h1.symm); exact Or.inr (Or.inr (by linarith))
    rcases h12 with h | h <;> rcases h012 with h' | h' | h' <;> simp [GaussInt.ext_iff, h, h']
  · rintro ⟨hmem, hns⟩; refine ⟨?_, hns⟩
    rcases by simpa using hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem heckeHarmonicCoeff_eval_le7 (k : ℕ) :
    heckeHarmonicCoeff k 1 = 1 ∧ heckeHarmonicCoeff k 2 = (-4 : ℝ) ^ k ∧ heckeHarmonicCoeff k 3 = 0 ∧
    heckeHarmonicCoeff k 4 = (16 : ℝ) ^ k ∧
    heckeHarmonicCoeff k 5 = (((-7 - 24 * Complex.I : ℂ) ^ k).re + ((-7 + 24 * Complex.I : ℂ) ^ k).re) ∧
    heckeHarmonicCoeff k 6 = 0 ∧ heckeHarmonicCoeff k 7 = 0 := by
  have h11 : (gaussIntToComplex ⟨1, 1⟩) ^ 4 = (-4 : ℂ) := by
    rw [g2c_apply]; dsimp only; push_cast; rw [mul_one]
    have hs : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs]; linear_combination 4 * Complex.I_sq
  have h12 : (gaussIntToComplex ⟨1, 2⟩) ^ 4 = -7 - 24 * Complex.I := by
    rw [g2c_apply]; dsimp only; push_cast
    have hs : ((1 : ℂ) + Complex.I * 2) ^ 2 = -3 + 4 * Complex.I := by linear_combination 4 * Complex.I_sq
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs]; linear_combination 16 * Complex.I_sq
  have h21 : (gaussIntToComplex ⟨2, 1⟩) ^ 4 = -7 + 24 * Complex.I := by
    rw [g2c_apply]; dsimp only; push_cast; rw [mul_one]
    have hs : ((2 : ℂ) + Complex.I) ^ 2 = 3 + 4 * Complex.I := by linear_combination Complex.I_sq
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs]; linear_combination 16 * Complex.I_sq
  have h10 : ((gaussIntToComplex ⟨1, 0⟩) ^ (4 * k)).re = 1 := by rw [g2c_apply]; simp
  have h20 : ((gaussIntToComplex ⟨2, 0⟩) ^ (4 * k)).re = (16 : ℝ) ^ k := by
    rw [g2c_apply]; dsimp only; rw [show (((2 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) ^ (4 * k) = (((16 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rw [mul_zero, add_zero, pow_mul]; norm_num, Complex.ofReal_re]
  have h2v : ((gaussIntToComplex ⟨1, 1⟩) ^ (4 * k)).re = (-4 : ℝ) ^ k := by
    rw [pow_mul, h11, show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_pow, Complex.ofReal_re]
  have s_eq : ∀ n : ℕ, n ≤ 7 → heckeHarmonicCoeff k n =
      (if gaussNormSq ⟨1, 0⟩ = (n : ℤ) then ((gaussIntToComplex ⟨1, 0⟩) ^ (4 * k)).re else 0) +
      ((if gaussNormSq ⟨1, 1⟩ = (n : ℤ) then ((gaussIntToComplex ⟨1, 1⟩) ^ (4 * k)).re else 0) +
      ((if gaussNormSq ⟨1, 2⟩ = (n : ℤ) then ((gaussIntToComplex ⟨1, 2⟩) ^ (4 * k)).re else 0) +
      ((if gaussNormSq ⟨2, 0⟩ = (n : ℤ) then ((gaussIntToComplex ⟨2, 0⟩) ^ (4 * k)).re else 0) +
      ((if gaussNormSq ⟨2, 1⟩ = (n : ℤ) then ((gaussIntToComplex ⟨2, 1⟩) ^ (4 * k)).re else 0) +
      (if gaussNormSq ⟨2, 2⟩ = (n : ℤ) then ((gaussIntToComplex ⟨2, 2⟩) ^ (4 * k)).re else 0))))) := fun n hn => by
    unfold heckeHarmonicCoeff; rw [q1NormFinset_eq_filter_le7 hn, Finset.sum_filter, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  exact ⟨by rw [s_eq 1 (by norm_num)]; norm_num [gaussNormSq, h10], by rw [s_eq 2 (by norm_num)]; norm_num [gaussNormSq, h2v],
    by rw [s_eq 3 (by norm_num)]; norm_num [gaussNormSq], by rw [s_eq 4 (by norm_num)]; norm_num [gaussNormSq, h20],
    by rw [s_eq 5 (by norm_num)]; norm_num [gaussNormSq, pow_mul, h12, h21], by rw [s_eq 6 (by norm_num)]; norm_num [gaussNormSq],
    by rw [s_eq 7 (by norm_num)]; norm_num [gaussNormSq]⟩

theorem heckeHarmonicCoeff_k123_values :
    (heckeHarmonicCoeff 1 2 = -4 ∧ heckeHarmonicCoeff 1 4 = 16 ∧ heckeHarmonicCoeff 1 5 = -14) ∧
    (heckeHarmonicCoeff 2 2 = 16 ∧ heckeHarmonicCoeff 2 4 = 256 ∧ heckeHarmonicCoeff 2 5 = -1054) ∧
    (heckeHarmonicCoeff 3 2 = -64 ∧ heckeHarmonicCoeff 3 4 = 4096 ∧ heckeHarmonicCoeff 3 5 = 23506) := by
  have h1 := heckeHarmonicCoeff_eval_le7 1; have h2 := heckeHarmonicCoeff_eval_le7 2; have h3 := heckeHarmonicCoeff_eval_le7 3
  have ha2 : (-7 - 24 * Complex.I : ℂ) ^ 2 = -527 + 336 * Complex.I := by linear_combination 576 * Complex.I_sq
  have hb2 : (-7 + 24 * Complex.I : ℂ) ^ 2 = -527 - 336 * Complex.I := by linear_combination 576 * Complex.I_sq
  have ha3 : (-7 - 24 * Complex.I : ℂ) ^ 3 = 11753 + 10296 * Complex.I := by rw [pow_succ, ha2]; linear_combination -8064 * Complex.I_sq
  have hb3 : (-7 + 24 * Complex.I : ℂ) ^ 3 = 11753 - 10296 * Complex.I := by rw [pow_succ, hb2]; linear_combination -8064 * Complex.I_sq
  exact ⟨⟨by rw [h1.2.1]; norm_num, by rw [h1.2.2.2.1]; norm_num, by rw [h1.2.2.2.2.1]; norm_num⟩,
    ⟨by rw [h2.2.1]; norm_num, by rw [h2.2.2.2.1]; norm_num, by rw [h2.2.2.2.2.1, ha2, hb2]; norm_num⟩,
    ⟨by rw [h3.2.1]; norm_num, by rw [h3.2.2.2.1]; norm_num, by rw [h3.2.2.2.2.1, ha3, hb3]; norm_num⟩⟩

theorem heckeHarmonicCoeff_abs_le (k n : ℕ) : |heckeHarmonicCoeff k n| ≤ (n : ℝ) ^ (2 * k + 1) := by
  have hcard : (q1NormFinset n).card ≤ n := by
    have hinj : Set.InjOn (fun α : GaussInt => α.re.toNat) (q1NormFinset n) := fun α hα β hβ heq => by
      dsimp only at heq
      obtain ⟨hQα, hnsα⟩ := (mem_q1NormFinset_iff n α).mp hα; obtain ⟨hQβ, hnsβ⟩ := (mem_q1NormFinset_iff n β).mp hβ
      have hre : α.re = β.re := by rw [← Int.toNat_of_nonneg hQα.1.le, ← Int.toNat_of_nonneg hQβ.1.le, heq]
      have him_sq : α.im * α.im = β.im * β.im := by unfold gaussNormSq at hnsα hnsβ; rw [hre] at hnsα; linarith
      exact GaussInt.ext hre ((sq_eq_sq₀ hQα.2 hQβ.2).mp (by linear_combination him_sq))
    refine (Finset.card_le_card_of_injOn (fun α : GaussInt => α.re.toNat) (t := Finset.Icc 1 n) (fun α hα => ?_) hinj).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    obtain ⟨hQ, hns⟩ := (mem_q1NormFinset_iff n α).mp hα; have hre1 : (1 : ℤ) ≤ α.re := Int.add_one_le_of_lt hQ.1
    have hsq : α.re * α.re ≤ (n : ℤ) := by unfold gaussNormSq at hns; nlinarith [hQ.2]
    exact Finset.mem_Icc.mpr ⟨by rw [← Int.ofNat_le, Int.toNat_of_nonneg hQ.1.le]; exact hre1, by rw [← Int.ofNat_le, Int.toNat_of_nonneg hQ.1.le]; nlinarith⟩
  unfold heckeHarmonicCoeff
  calc |∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).re| ≤ ∑ α ∈ q1NormFinset n, |((gaussIntToComplex α) ^ (4 * k)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((q1NormFinset n).card : ℝ) * (n : ℝ) ^ (2 * k) := (Finset.sum_le_sum fun α hα => show |((gaussIntToComplex α) ^ (4 * k)).re| ≤ (n : ℝ) ^ (2 * k) from by
        have hns : (gaussNormSq α : ℝ) = (n : ℝ) := by exact_mod_cast ((mem_q1NormFinset_iff n α).mp hα).2
        have hsq : ‖gaussIntToComplex α‖ ^ 2 = (n : ℝ) := by rw [← Complex.normSq_eq_norm_sq, g2c_normSq, hns]
        exact (Complex.abs_re_le_norm _).trans (by rw [norm_pow, show 4 * k = 2 * (2 * k) by ring, pow_mul, hsq])).trans_eq (by simp)
    _ ≤ (n : ℝ) * (n : ℝ) ^ (2 * k) := by gcongr
    _ = (n : ℝ) ^ (2 * k + 1) := by rw [pow_succ']

private noncomputable def heckeG (t : ℝ) (z : ℂ) : ℂ := jacobiTheta₂ z (Complex.I * (t : ℂ)) * jacobiTheta₂ (Complex.I * z) (Complex.I * (t : ℂ))

private lemma jacobiTheta₂_term_iteratedDeriv (j : ℕ) (n : ℤ) (σ z : ℂ) :
    iteratedDeriv j (fun w => jacobiTheta₂_term n w σ) z = (2 * Real.pi * Complex.I * (n : ℂ)) ^ j * jacobiTheta₂_term n z σ := by
  have hf : (fun w => jacobiTheta₂_term n w σ) = fun w => cexp (Real.pi * Complex.I * (n : ℂ) ^ 2 * σ) * cexp ((2 * Real.pi * Complex.I * (n : ℂ)) * w) := by
    funext w; unfold jacobiTheta₂_term; rw [← Complex.exp_add]; congr 1; ring
  have hex : cexp (Real.pi * Complex.I * (n : ℂ) ^ 2 * σ) * cexp ((2 * Real.pi * Complex.I * (n : ℂ)) * z) = jacobiTheta₂_term n z σ := by
    unfold jacobiTheta₂_term; rw [← Complex.exp_add]; congr 1; ring
  rw [hf, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]; dsimp only; rw [mul_left_comm, hex]

private lemma jacobiTheta₂_iteratedDeriv_zero (m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m (fun z => jacobiTheta₂ z (Complex.I * (t : ℂ))) 0 =
      (2 * Real.pi * Complex.I) ^ m * ∑' n : ℤ, (n : ℂ) ^ m * cexp (-Real.pi * (t : ℂ) * (n : ℂ) ^ 2) := by
  set σ : ℂ := Complex.I * (t : ℂ); have hσ : 0 < σ.im := by simp [σ, ht]
  let U : Set ℂ := Metric.ball 0 1; have hU : IsOpen U := Metric.isOpen_ball; have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self zero_lt_one
  have hwd : ∀ (j : ℕ) (n : ℤ) {w : ℂ}, w ∈ U → iteratedDerivWithin j (fun z => jacobiTheta₂_term n z σ) U w = (2 * Real.pi * Complex.I * (n : ℂ)) ^ j * jacobiTheta₂_term n w σ :=
    fun j n {w} hw => by rw [iteratedDerivWithin_of_isOpen hU hw, jacobiTheta₂_term_iteratedDeriv]
  have hunif : ∀ j : ℕ, 1 ≤ j → j ≤ m → SummableLocallyUniformlyOn (fun n : ℤ => iteratedDerivWithin j (fun z => jacobiTheta₂_term n z σ) U) U := fun j _ _ =>
    SummableLocallyUniformlyOn_of_locally_bounded hU fun K hK _ => ⟨fun n => (2 * Real.pi) ^ j * ((|n| ^ j : ℝ) * Real.exp (-Real.pi * (σ.im * n ^ 2 - 2 * 1 * |n|))),
      (summable_pow_mul_jacobiTheta₂_term_bound 1 hσ j).mul_left _, fun n z hz => by
        rw [hwd j n (hK hz), norm_mul, norm_pow]
        have hn : ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
          simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
        rw [hn, mul_pow, mul_assoc, ← Int.cast_abs]; dsimp only; gcongr
        exact norm_jacobiTheta₂_term_le hσ ((Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.mp (hK hz)).le) le_rfl n⟩
  have hdiff : ∀ (n : ℤ) (j : ℕ) (r : ℂ), j ≤ m → r ∈ U → DifferentiableAt ℂ (iteratedDerivWithin j (fun z => jacobiTheta₂_term n z σ) U) r := fun n j r _ hr => by
    have hd : DifferentiableAt ℂ (fun w => (2 * Real.pi * Complex.I * (n : ℂ)) ^ j * jacobiTheta₂_term n w σ) r := by
      unfold jacobiTheta₂_term; exact (((differentiableAt_id.const_mul _).add_const _).cexp).const_mul _
    exact hd.congr_of_eventuallyEq (by filter_upwards [hU.mem_nhds hr] with w hw; exact hwd j n hw)
  have hsum_pt : ∀ w ∈ U, Summable (fun n : ℤ => jacobiTheta₂_term n w σ) := fun w _ => (summable_jacobiTheta₂_term_iff w σ).mpr hσ
  have hts := iteratedDerivWithin_tsum (f := fun n z => jacobiTheta₂_term n z σ) m hU h0U hsum_pt hunif hdiff
  rw [← iteratedDerivWithin_of_isOpen hU h0U]; change iteratedDerivWithin m (fun z => ∑' n : ℤ, jacobiTheta₂_term n z σ) U 0 = _; rw [hts]
  have hs : ∀ n : ℤ, iteratedDerivWithin m (fun z => jacobiTheta₂_term n z σ) U 0 = (2 * Real.pi * Complex.I) ^ m * ((n : ℂ) ^ m * cexp (-Real.pi * (t : ℂ) * (n : ℂ) ^ 2)) := fun n => by
    rw [hwd m n h0U, mul_pow, mul_assoc]; congr 1; unfold jacobiTheta₂_term; simp only [σ, mul_zero, zero_add]; congr 2
    rw [show Real.pi * Complex.I * (n : ℂ) ^ 2 * (Complex.I * (t : ℂ)) = Real.pi * (Complex.I * Complex.I) * (t : ℂ) * (n : ℂ) ^ 2 by ring, Complex.I_mul_I]; ring
  simp_rw [hs, tsum_mul_left]

private lemma heckeG_iteratedDeriv (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv (4 * k) (heckeG t) 0 = (2 * Real.pi : ℂ) ^ (4 * k) * ((heckeTheta4k k t : ℝ) : ℂ) := by
  set σ : ℂ := Complex.I * (t : ℂ); have hσ : 0 < σ.im := by simp [σ, ht]
  have htheta_d : ∀ m : ℕ, iteratedDeriv m (fun z => jacobiTheta₂ z σ) 0 = (2 * Real.pi * Complex.I) ^ m * ∑' n : ℤ, (n : ℂ) ^ m * cexp (-Real.pi * (t : ℂ) * (n : ℂ) ^ 2) :=
    fun m => jacobiTheta₂_iteratedDeriv_zero m ht
  have hf1_diff : Differentiable ℂ (fun z => jacobiTheta₂ z σ) := fun z => differentiableAt_jacobiTheta₂_fst z hσ
  let A : ℕ → ℤ → ℂ := fun j m => (m : ℂ) ^ j * cexp (-Real.pi * (t : ℂ) * (m : ℂ) ^ 2)
  have hA_norm : ∀ j : ℕ, Summable (fun m : ℤ => ‖A j m‖) := fun j => (summable_pow_mul_jacobiTheta₂_term_bound 0 hσ j).congr fun m => by
    dsimp only [A]
    have hre : (-Real.pi * (t : ℂ) * (m : ℂ) ^ 2).re = -Real.pi * t * (m : ℝ) ^ 2 := by
      rw [show -Real.pi * (t : ℂ) * (m : ℂ) ^ 2 = (((-Real.pi * t * (m : ℝ) ^ 2 : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]
    have hσim : σ.im = t := by simp [σ]
    rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_exp, hre, hσim, ← Int.cast_abs]; ring_nf
  let F : ℤ × ℤ → ℂ := fun p => ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ^ (4 * k) * cexp (-Real.pi * (t : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))
  have hF_bin : ∀ p : ℤ × ℤ, F p = ∑ j ∈ Finset.range (4 * k + 1), ((4 * k).choose j : ℂ) * Complex.I ^ (4 * k - j) * (A j p.1 * A (4 * k - j) p.2) := fun p => by
    dsimp only [F, A]; rw [add_pow (p.1 : ℂ) (Complex.I * (p.2 : ℂ)) (4 * k), Finset.sum_mul]
    have hexp : cexp (-Real.pi * (t : ℂ) * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) =
        cexp (-Real.pi * (t : ℂ) * (p.1 : ℂ) ^ 2) * cexp (-Real.pi * (t : ℂ) * (p.2 : ℂ) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, hexp]; ring
  have hF_sum : Summable F := (summable_sum fun j _ => (summable_mul_of_summable_norm (hA_norm j) (hA_norm (4 * k - j))).mul_left _).congr fun p => (hF_bin p).symm
  have hI4k : (Complex.I : ℂ) ^ (4 * k) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
  have hf2_diff : Differentiable ℂ (fun z => jacobiTheta₂ (Complex.I * z) σ) := fun z =>
    (hf1_diff (Complex.I * z)).comp z ((hasDerivAt_id z).const_mul Complex.I).differentiableAt
  have hG_prod : iteratedDeriv (4 * k) (heckeG t) 0 = (2 * Real.pi : ℂ) ^ (4 * k) * ∑' p : ℤ × ℤ, F p := by
    have hmul_eq : heckeG t = fun z => jacobiTheta₂ z σ * jacobiTheta₂ (Complex.I * z) σ := rfl
    rw [hmul_eq, iteratedDeriv_fun_mul hf1_diff.contDiff.contDiffAt hf2_diff.contDiff.contDiffAt]
    have hterm : ∀ j ∈ Finset.range (4 * k + 1), ((4 * k).choose j : ℂ) * iteratedDeriv j (fun z => jacobiTheta₂ z σ) 0 * iteratedDeriv (4 * k - j) (fun z => jacobiTheta₂ (Complex.I * z) σ) 0 =
        (2 * Real.pi : ℂ) ^ (4 * k) * ∑' p : ℤ × ℤ, ((4 * k).choose j : ℂ) * Complex.I ^ (4 * k - j) * (A j p.1 * A (4 * k - j) p.2) := fun j hj => by
      have hf2_d : iteratedDeriv (4 * k - j) (fun z => jacobiTheta₂ (Complex.I * z) σ) 0 =
          Complex.I ^ (4 * k - j) * iteratedDeriv (4 * k - j) (fun z => jacobiTheta₂ z σ) (Complex.I * 0) :=
        congrFun (iteratedDeriv_comp_const_mul hf1_diff.contDiff Complex.I) 0
      rw [mul_zero] at hf2_d
      rw [hf2_d, htheta_d j, htheta_d (4 * k - j)]
      have hA_eq : ∀ m, (∑' n : ℤ, (n : ℂ) ^ m * cexp (-Real.pi * (t : ℂ) * (n : ℂ) ^ 2)) = ∑' n : ℤ, A m n := fun _ => rfl
      rw [hA_eq j, hA_eq (4 * k - j)]
      have hL : ((4 * k).choose j : ℂ) * ((2 * Real.pi * Complex.I : ℂ) ^ j * ∑' x : ℤ, A j x) *
            (Complex.I ^ (4 * k - j) * ((2 * Real.pi * Complex.I : ℂ) ^ (4 * k - j) * ∑' y : ℤ, A (4 * k - j) y)) =
          ((4 * k).choose j : ℂ) * Complex.I ^ (4 * k - j) * ((2 * Real.pi * Complex.I : ℂ) ^ j * (2 * Real.pi * Complex.I : ℂ) ^ (4 * k - j)) *
            ((∑' x : ℤ, A j x) * ∑' y : ℤ, A (4 * k - j) y) := by ring
      have hp : (2 * Real.pi * Complex.I : ℂ) ^ j * (2 * Real.pi * Complex.I : ℂ) ^ (4 * k - j) = (2 * Real.pi : ℂ) ^ (4 * k) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_pow, hI4k, mul_one]
      rw [hL, hp, tsum_mul_tsum_of_summable_norm (hA_norm j) (hA_norm (4 * k - j)), tsum_mul_left]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Summable.tsum_finsetSum (fun j _ => (summable_mul_of_summable_norm (hA_norm j) (hA_norm (4 * k - j))).mul_left _)]
    congr 1; exact tsum_congr fun p => (hF_bin p).symm
  have hF0 : F (0, 0) = 0 := by dsimp only [F]; simp [zero_pow (by linarith : 4 * k ≠ 0)]
  have hrot : ∀ m n : ℤ, F (-n, m) = F (m, n) := fun m n => by
    dsimp only [F]
    have hpow : (((-n : ℤ) : ℂ) + Complex.I * (m : ℂ)) ^ (4 * k) = ((m : ℂ) + Complex.I * (n : ℂ)) ^ (4 * k) := by
      rw [show ((-n : ℤ) : ℂ) + Complex.I * (m : ℂ) = Complex.I * ((m : ℂ) + Complex.I * (n : ℂ)) by push_cast; rw [mul_add, ← mul_assoc, Complex.I_mul_I]; ring, mul_pow, hI4k, one_mul]
    rw [hpow]; simp only [Int.cast_neg, neg_sq]; ring_nf
  let rot : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (-p.2, p.1), fun p => (p.2, -p.1), fun ⟨m, n⟩ => by simp, fun ⟨m, n⟩ => by simp⟩
  let F1 := fun p : ℤ × ℤ => if 0 < p.1 ∧ 0 ≤ p.2 then F p else 0; let F2 := fun p : ℤ × ℤ => if p.1 ≤ 0 ∧ 0 < p.2 then F p else 0
  let F3 := fun p : ℤ × ℤ => if p.1 < 0 ∧ p.2 ≤ 0 then F p else 0; let F4 := fun p : ℤ × ℤ => if 0 ≤ p.1 ∧ p.2 < 0 then F p else 0
  have hsplit : ∀ p : ℤ × ℤ, F p = F1 p + F2 p + F3 p + F4 p := fun ⟨m, n⟩ => by
    dsimp only [F1, F2, F3, F4]
    by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0
    · subst hm0 hn0; simp [hF0]
    · rcases lt_or_gt_of_ne hn0 with hn | hn <;> simp [hm0, hn, hn.le, hn.not_ge, hn.not_gt]
    · rcases lt_or_gt_of_ne hm0 with hm | hm <;> simp [hn0, hm, hm.le, hm.not_ge, hm.not_gt]
    · rcases lt_or_gt_of_ne hm0 with hm | hm <;> rcases lt_or_gt_of_ne hn0 with hn | hn <;> simp [hm, hn, hm.le, hn.le, hm.not_ge, hn.not_ge, hm.not_gt, hn.not_gt]
  have hs1 : Summable F1 := (hF_sum.norm.of_norm_bounded (fun p => by dsimp only [F1]; split_ifs <;> simp)).of_norm
  have hs2 : Summable F2 := (hF_sum.norm.of_norm_bounded (fun p => by dsimp only [F2]; split_ifs <;> simp)).of_norm
  have hs3 : Summable F3 := (hF_sum.norm.of_norm_bounded (fun p => by dsimp only [F3]; split_ifs <;> simp)).of_norm
  have hs4 : Summable F4 := (hF_sum.norm.of_norm_bounded (fun p => by dsimp only [F4]; split_ifs <;> simp)).of_norm
  have he2 : (∑' p, F2 p) = ∑' p, F1 p := (rot.tsum_eq F2).symm.trans (tsum_congr fun ⟨m, n⟩ => by
    dsimp only [F1, F2, rot]; by_cases hm : 0 < m <;> by_cases hn : 0 ≤ n <;> simp [hm, hn, hrot m n])
  have he3 : (∑' p, F3 p) = ∑' p, F2 p := (rot.tsum_eq F3).symm.trans (tsum_congr fun ⟨m, n⟩ => by
    dsimp only [F2, F3, rot]; by_cases hm : m ≤ 0 <;> by_cases hn : 0 < n <;> simp [hm, hn, hrot m n])
  have he4 : (∑' p, F4 p) = ∑' p, F3 p := (rot.tsum_eq F4).symm.trans (tsum_congr fun ⟨m, n⟩ => by
    dsimp only [F3, F4, rot]; by_cases hm : m < 0 <;> by_cases hn : n ≤ 0 <;> simp [hm, hn, hrot m n])
  have hQ1 : (∑' p : ℤ × ℤ, F1 p) = ∑' n : ℕ, ((heckeHarmonicCoeff k (n + 1) : ℝ) : ℂ) * ((Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have hinj : Function.Injective (fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (α.1.re, α.1.im)) := fun a b h => Subtype.ext (GaussInt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hQ1_if : (∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, F1 (α.1.re, α.1.im)) = ∑' b : ℤ × ℤ, F1 b :=
      hinj.tsum_eq (f := F1) fun ⟨m, n⟩ hne => by
        by_contra hnot
        exact (hne : F1 (m, n) ≠ 0) (by dsimp only [F1]; simp [show ¬(0 < m ∧ 0 ≤ n) from fun hQ => hnot ⟨⟨⟨m, n⟩, hQ⟩, rfl⟩])
    rw [← hQ1_if]; change (∑' b, (F1 ∘ fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (α.1.re, α.1.im)) b) = _
    rw [(hs1.comp_injective hinj).hasSum.tsum_fiberwise (fun α => (gaussNormSq α.1).toNat - 1) |>.tsum_eq.symm]; refine tsum_congr fun n => ?_
    let e : ((fun α : {α : GaussInt // gaussInPrimaryQ1 α} => (gaussNormSq α.1).toNat - 1) ⁻¹' {n}) ≃ ↥(q1NormFinset (n + 1)) :=
      { toFun := fun ⟨α, hα⟩ => ⟨α.1, (mem_q1NormFinset_iff (n + 1) α.1).mpr ⟨α.2, by
          have hpos : 0 < gaussNormSq α.1 := by unfold gaussNormSq; nlinarith [α.2.1, α.2.2]
          have h1 : 1 ≤ (gaussNormSq α.1).toNat := Int.lt_toNat.mpr hpos
          have hto : (gaussNormSq α.1).toNat = n + 1 := by
            have := Set.mem_singleton_iff.mp hα; dsimp only at this; linarith [Nat.sub_add_cancel h1]
          calc gaussNormSq α.1 = ((gaussNormSq α.1).toNat : ℤ) := (Int.toNat_of_nonneg hpos.le).symm
            _ = ((n + 1 : ℕ) : ℤ) := by rw [hto]⟩⟩
        invFun := fun ⟨α, hα⟩ => ⟨⟨α, ((mem_q1NormFinset_iff (n + 1) α).mp hα).1⟩, by simp only [Set.mem_preimage, Set.mem_singleton_iff, ((mem_q1NormFinset_iff (n + 1) α).mp hα).2]; simp⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← e.symm.tsum_eq, tsum_fintype]
    change (∑ b : ↥(q1NormFinset (n + 1)), F1 (b.1.re, b.1.im)) = _
    rw [Finset.sum_coe_sort (q1NormFinset (n + 1)) (fun α => F1 (α.re, α.im))]
    have hterm : ∑ α ∈ q1NormFinset (n + 1), F1 (α.re, α.im) = (∑ α ∈ q1NormFinset (n + 1), (gaussIntToComplex α) ^ (4 * k)) * cexp (-Real.pi * (t : ℂ) * ((n + 1 : ℕ) : ℂ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α hα => by
        have hq := ((mem_q1NormFinset_iff (n + 1) α).mp hα).1
        simp only [F1, hq.1, hq.2, and_self, ite_true]; dsimp only [F]
        rw [show ((α.re : ℂ) ^ 2 + (α.im : ℂ) ^ 2) = ((n + 1 : ℕ) : ℂ) from by
          have hn := ((mem_q1NormFinset_iff (n + 1) α).mp hα).2
          unfold gaussNormSq at hn; rw [← sq, ← sq] at hn; exact_mod_cast hn]; rfl
    rw [hterm, (hecke_harmonic_lattice_reality k (n + 1)).2, Complex.ofReal_exp]; push_cast; ring
  have hsum_parts : (∑' p : ℤ × ℤ, F p) = 4 * ∑' n : ℕ, ((heckeHarmonicCoeff k (n + 1) : ℝ) : ℂ) * ((Real.exp (-Real.pi * t * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have hadd12 : (∑' p : ℤ × ℤ, (F1 p + F2 p)) = (∑' p, F1 p) + ∑' p, F2 p := hs1.tsum_add hs2
    have hadd123 : (∑' p : ℤ × ℤ, (F1 p + F2 p + F3 p)) = (∑' p, (F1 p + F2 p)) + ∑' p, F3 p := (hs1.add hs2).tsum_add hs3
    have hadd1234 : (∑' p : ℤ × ℤ, (F1 p + F2 p + F3 p + F4 p)) = (∑' p, (F1 p + F2 p + F3 p)) + ∑' p, F4 p := ((hs1.add hs2).add hs3).tsum_add hs4
    rw [tsum_congr hsplit, hadd1234, hadd123, hadd12, he4, he3, he2, hQ1]; ring
  rw [hG_prod, hsum_parts, show (2 * (Real.pi : ℂ)) ^ (4 * k) = ((2 * Real.pi : ℝ) : ℂ) ^ (4 * k) by push_cast; rfl]; congr 1; unfold heckeTheta4k; push_cast; rfl

theorem heckeTheta4k_one_div {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : heckeTheta4k k (1 / t) = t ^ (4 * k + 1) * heckeTheta4k k t := by
  set τ : ℂ := Complex.I * (t : ℂ); have h1t_im : 0 < (Complex.I * ((1 / t : ℝ) : ℂ)).im := by simp [ht]
  have hG_feq : heckeG t = fun z => (1 / (t : ℂ)) * heckeG (1 / t) (τ⁻¹ * z) := by
    funext z; unfold heckeG; rw [jacobiTheta₂_functional_equation z τ, jacobiTheta₂_functional_equation (Complex.I * z) τ]
    have h1 : -Complex.I * τ = (t : ℂ) := by dsimp only [τ]; rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have h2 : -1 / τ = Complex.I * ((1 / t : ℝ) : ℂ) := by dsimp only [τ]; push_cast; field_simp [ht.ne']; ring_nf; exact Complex.I_sq.symm
    have hc : ((t : ℂ) ^ (1 / 2 : ℂ)) * ((t : ℂ) ^ (1 / 2 : ℂ)) = (t : ℂ) := by rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
    have hce : cexp (-Real.pi * Complex.I * z ^ 2 / τ) * cexp (-Real.pi * Complex.I * (Complex.I * z) ^ 2 / τ) = 1 := by rw [← Complex.exp_add]; convert Complex.exp_zero using 2; rw [mul_pow, Complex.I_sq]; ring
    rw [h1, h2, show z / τ = τ⁻¹ * z by ring, show Complex.I * z / τ = Complex.I * (τ⁻¹ * z) by ring]
    rw [show (1 / (t : ℂ) ^ (1 / 2 : ℂ) * cexp (-Real.pi * Complex.I * z ^ 2 / τ) * jacobiTheta₂ (τ⁻¹ * z) _) *
        (1 / (t : ℂ) ^ (1 / 2 : ℂ) * cexp (-Real.pi * Complex.I * (Complex.I * z) ^ 2 / τ) * jacobiTheta₂ (Complex.I * (τ⁻¹ * z)) _) =
      (1 / ((t : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ))) * (cexp (-Real.pi * Complex.I * z ^ 2 / τ) * cexp (-Real.pi * Complex.I * (Complex.I * z) ^ 2 / τ)) *
        (jacobiTheta₂ (τ⁻¹ * z) _ * jacobiTheta₂ (Complex.I * (τ⁻¹ * z)) _) by ring, hc, hce, mul_one]
  have hd1t : Differentiable ℂ (heckeG (1 / t)) := fun z =>
    (differentiableAt_jacobiTheta₂_fst z h1t_im).mul ((differentiableAt_jacobiTheta₂_fst (Complex.I * z) h1t_im).comp z (differentiableAt_id.const_mul Complex.I))
  have hderiv_feq := congrArg (fun f : ℂ → ℂ => iteratedDeriv (4 * k) f 0) hG_feq
  rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_mul hd1t.contDiff τ⁻¹) 0, mul_zero, heckeG_iteratedDeriv k hk ht, heckeG_iteratedDeriv k hk (one_div_pos.mpr ht)] at hderiv_feq
  have hτ_pow : (1 / (t : ℂ)) * (τ⁻¹) ^ (4 * k) = ((t : ℂ) ^ (4 * k + 1))⁻¹ := by
    dsimp only [τ]; rw [mul_inv, mul_pow, inv_pow, inv_pow, show (Complex.I : ℂ) ^ (4 * k) = 1 by rw [pow_mul, Complex.I_pow_four, one_pow], inv_one, one_mul, pow_succ']; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  rw [← mul_assoc, hτ_pow, mul_left_comm] at hderiv_feq
  have hc1 := mul_left_cancel₀ (pow_ne_zero (4 * k) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) hderiv_feq
  have ht_ne : (t : ℂ) ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')
  have hC : ((heckeTheta4k k (1 / t) : ℝ) : ℂ) = (t : ℂ) ^ (4 * k + 1) * ((heckeTheta4k k t : ℝ) : ℂ) := by
    rw [hc1, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re hC

-- SECTION 2: TAIL ENGINE, KERNEL `heckePolyaKernel`, POSITIVITY & `R5-GUARD-H1`

noncomputable def heckePolyaKernel (k : ℕ) (u : ℝ) : ℝ := Real.exp ((4 * k + 1 : ℝ) * u) * heckeTheta4k k (Real.exp (2 * u))
noncomputable def heckePolyaJensenGamma (k n : ℕ) : ℝ := ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * heckePolyaKernel k u
noncomputable def heckeT0 (k : ℕ) (u : ℝ) : ℝ := 4 * Real.exp ((4 * k + 1 : ℝ) * u) * Real.exp (-(polyaXVar u))
noncomputable def heckeRTermX (k j m : ℕ) (x : ℝ) : ℝ := heckeHarmonicCoeff k (m + 2) * (-1 : ℝ) ^ j * polyaEPoly j (((m + 1 : ℕ) : ℝ) * x) * Real.exp (-(((m + 1 : ℕ) : ℝ) * x))
noncomputable def heckeRSeries (k j : ℕ) (u : ℝ) : ℝ := ∑' m : ℕ, heckeRTermX k j m (polyaXVar u)
noncomputable def heckePhiDeriv (k : ℕ) (u : ℝ) : ℝ := heckeT0 k u * (((4 * k + 1 : ℝ) - 2 * polyaXVar u) * (1 + heckeRSeries k 0 u) + heckeRSeries k 1 u)
noncomputable def heckeLog1RDeriv4 (k : ℕ) (u : ℝ) : ℝ :=
  let R := heckeRSeries k 0 u; let R1 := heckeRSeries k 1 u; let R2 := heckeRSeries k 2 u; let R3 := heckeRSeries k 3 u; let R4 := heckeRSeries k 4 u;
  R4 / (1 + R) - (4 * R3 * R1 + 3 * R2 ^ 2) / (1 + R) ^ 2 + 12 * R2 * R1 ^ 2 / (1 + R) ^ 3 - 6 * R1 ^ 4 / (1 + R) ^ 4
noncomputable def heckeL3 (k : ℕ) (u : ℝ) : ℝ :=
  let R := heckeRSeries k 0 u; let R1 := heckeRSeries k 1 u; let R2 := heckeRSeries k 2 u; let R3 := heckeRSeries k 3 u;
  -8 * polyaXVar u + R3 / (1 + R) - 3 * R2 * R1 / (1 + R) ^ 2 + 2 * R1 ^ 3 / (1 + R) ^ 3

lemma hecke_E_abs_le {j : ℕ} (hj : j ≤ 4) {z : ℝ} (hz : 1 ≤ z) : |polyaEPoly j z| ≤ (2 : ℝ) ^ j * z ^ j ∧ |polyaEPoly j z| ≤ 16 * z ^ 4 := by
  have h1 : |polyaEPoly j z| ≤ (2 : ℝ) ^ j * z ^ j := by
    rcases j with _ | _ | _ | _ | _ | j'
    · simpa using polyaEPoly_abs_le_Bd 0 hz
    · simpa using polyaEPoly_abs_le_Bd 1 hz
    · have := polyaEPoly_abs_le_Bd 2 hz; norm_num at this ⊢; exact this
    · have := polyaEPoly_abs_le_Bd 3 hz; norm_num at this ⊢; exact this
    · have := polyaEPoly_abs_le_Bd 4 hz; norm_num at this ⊢; exact this
    · exfalso; linarith
  exact ⟨h1, h1.trans (mul_le_mul ((pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)) (pow_le_pow_right₀ hz hj) (by positivity) (by norm_num))⟩

lemma hecke_tail_abs_le (k j K : ℕ) {xmin ez0 q : ℝ} (hj4 : j ≤ 4) (hxmin : 0 < xmin)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hp_le : ((2 * k + 1 + j : ℕ) : ℝ) ≤ 3 * (((K + 1 : ℕ) : ℝ) * xmin) / 4)
    (hez0 : Real.exp (-(((K + 1 : ℕ) : ℝ) * xmin)) ≤ ez0) (hq : Real.exp (-xmin / 4) ≤ q) {x : ℝ} (hx : xmin ≤ x) :
    let z0 := ((K + 1 : ℕ) : ℝ) * xmin; let p := 2 * k + 1 + j; let ratio := (((K + 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ));
    |∑' m : ℕ, heckeRTermX k j (m + K) x| ≤ (ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j * z0 ^ p * ez0 / (1 - q) := by
  dsimp only; set z0 := ((K + 1 : ℕ) : ℝ) * xmin; set p := 2 * k + 1 + j; set ratio := (((K + 2 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ))
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hterm_bd : ∀ m : ℕ, ‖heckeRTermX k j (m + K) x‖ ≤ ((ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j * z0 ^ p * ez0) * q ^ m := fun m => by
    set a : ℝ := ((m + K + 1 : ℕ) : ℝ); set z : ℝ := a * x
    have ha_ge : ((K + 1 : ℕ) : ℝ) + (m : ℝ) ≤ a := by dsimp only [a]; push_cast; linarith
    have hz_ge : z0 + xmin * (m : ℝ) ≤ z := by dsimp only [z, z0]; exact (show z0 + xmin * (m : ℝ) = (((K + 1 : ℕ) : ℝ) + (m : ℝ)) * xmin by dsimp only [z0]; ring).trans_le ((mul_le_mul_of_nonneg_right ha_ge hxmin.le).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)))
    have hz1 : 1 ≤ z := by
      have hp_ge1 : (1 : ℝ) ≤ ((2 * k + 1 + j : ℕ) : ℝ) := by exact_mod_cast (Nat.le_trans (Nat.le_add_left 1 (2 * k)) (Nat.le_add_right _ j))
      have hz0_ge : (4 / 3 : ℝ) ≤ z0 := by linarith
      have hxm : 0 ≤ xmin * (m : ℝ) := mul_nonneg hxmin.le (Nat.cast_nonneg _)
      linarith
    have hmn_le : ((m + K + 2 : ℕ) : ℝ) ≤ (ratio / xmin) * z := by
      have hm1 : ((m + K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) * a := by dsimp only [a]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc ((m + K + 2 : ℕ) : ℝ) ≤ ratio * a := by dsimp only [ratio]; rw [div_mul_eq_mul_div, le_div_iff₀ hK1_pos]; exact hm1
        _ = (ratio / xmin) * (a * xmin) := by field_simp [hxmin.ne']
        _ ≤ (ratio / xmin) * z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (by positivity)
    have hpow_c : |heckeHarmonicCoeff k (m + K + 2)| * |polyaEPoly j z| ≤ (ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j * z ^ p := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmn_le (2 * k + 1); rw [mul_pow] at h1
      exact (mul_le_mul ((heckeHarmonicCoeff_abs_le k (m + K + 2)).trans h1) (hecke_E_abs_le hj4 hz1).1 (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [p]; rw [pow_add]; ring)
    have hpow_z : z ^ p * Real.exp (-(3 * z / 4)) ≤ z0 ^ p * Real.exp (-(3 * z0 / 4)) := by
      rw [show z ^ p * Real.exp (-(3 * z / 4)) = (4 / 3 : ℝ) ^ p * ((3 * z / 4) ^ p * Real.exp (-(3 * z / 4))) by rw [show z = (4 / 3 : ℝ) * (3 * z / 4) by ring, mul_pow, mul_assoc]; ring,
        show z0 ^ p * Real.exp (-(3 * z0 / 4)) = (4 / 3 : ℝ) ^ p * ((3 * z0 / 4) ^ p * Real.exp (-(3 * z0 / 4))) by rw [show z0 = (4 / 3 : ℝ) * (3 * z0 / 4) by ring, mul_pow, mul_assoc]; ring]
      exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_antitone p hp_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity)
    have hq_pow : Real.exp (-(z / 4)) ≤ Real.exp (-(z0 / 4)) * q ^ m :=
      ((Real.exp_le_exp.mpr (show -(z / 4) ≤ -(z0 / 4) + (m : ℝ) * (-xmin / 4) by linarith)).trans_eq (Real.exp_add _ _)).trans
        (mul_le_mul_of_nonneg_left (by rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hq m) (Real.exp_pos _).le)
    have hadd : Real.exp (-(3 * z0 / 4)) * Real.exp (-(z0 / 4)) = Real.exp (-z0) := by rw [← Real.exp_add]; congr 1; ring
    unfold heckeRTermX; rw [show m + K + 1 + 1 = m + K + 2 by ring, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
    calc |heckeHarmonicCoeff k (m + K + 2)| * |polyaEPoly j z| * Real.exp (-z) ≤ ((ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j * z ^ p) * (Real.exp (-(3 * z / 4)) * Real.exp (-(z / 4))) := by
          rw [← Real.exp_add, show -(3 * z / 4) + -(z / 4) = -z by ring]; exact mul_le_mul_of_nonneg_right hpow_c (Real.exp_pos _).le
      _ = ((ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j) * (z ^ p * Real.exp (-(3 * z / 4))) * Real.exp (-(z / 4)) := by ring
      _ ≤ ((ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j) * (z0 ^ p * Real.exp (-(3 * z0 / 4))) * (Real.exp (-(z0 / 4)) * q ^ m) := mul_le_mul (mul_le_mul_of_nonneg_left hpow_z (by positivity)) hq_pow (Real.exp_pos _).le (by positivity)
      _ = (ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j * z0 ^ p * Real.exp (-z0) * q ^ m := by linear_combination ((ratio / xmin) ^ (2 * k + 1) * (2 : ℝ) ^ j * z0 ^ p * q ^ m) * hadd
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hez0 (by positivity)) (pow_nonneg hq0 _)
  have hsum_raw := Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left _) hterm_bd
  refine ((norm_tsum_le_tsum_norm hsum_raw.norm).trans_eq' (by rw [← Real.norm_eq_abs])).trans ((Summable.tsum_le_tsum hterm_bd hsum_raw.norm ((summable_geometric_of_lt_one hq0 hq1).mul_left _)).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, ← div_eq_mul_inv]

lemma exp_neg_le_pt5_pow {m xN eHi : ℕ} (hxN : xN ≤ 200000) (he : (expNegPt5 xN).2 = eHi) {z b : ℝ} (hz : (m : ℝ) * ((xN : ℝ) / 100000) ≤ z) (hb : ((eHi : ℝ) / 100000) ^ m ≤ b) : Real.exp (-z) ≤ b := by
  have h1 : Real.exp (-z) ≤ Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ m := by rw [← Real.exp_natCast_mul]; congr 1; ring
  exact h1.trans (h2 ▸ (pow_le_pow_left₀ (Real.exp_pos _).le (he ▸ (expNegPt5_sound hxN).2) m).trans hb)

lemma exp_neg_ge_pt5_pow {m xN eLo : ℕ} (hxN : xN ≤ 200000) (he : (expNegPt5 xN).1 = eLo) {z b : ℝ} (hz : z ≤ (m : ℝ) * ((xN : ℝ) / 100000)) (hb : b ≤ ((eLo : ℝ) / 100000) ^ m) : b ≤ Real.exp (-z) := by
  have h1 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((m : ℝ) * ((xN : ℝ) / 100000))) = (Real.exp (-((xN : ℝ) / 100000))) ^ m := by rw [← Real.exp_natCast_mul]; congr 1; ring
  exact hb.trans ((pow_le_pow_left₀ (by positivity) (he ▸ (expNegPt5_sound hxN).1) m).trans (h2 ▸ h1))

private lemma summable_shifted_pow_exp (C : ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => C * ((m + 2 : ℕ) : ℝ) ^ p * Real.exp (-c * ((m + 2 : ℕ) : ℝ))) :=
  (((summable_nat_pow_exp_neg_lin_engine p hc).comp_injective (add_left_injective 2)).mul_left C).congr fun m => by
    simp only [Function.comp_def]; push_cast; ring

private lemma heckeRTermX_norm_le (k j : ℕ) (hj : j ≤ 4) {xmin xmax : ℝ} (hxmin : 0 < xmin) {x : ℝ} (hx1 : xmin ≤ x) (hx2 : x ≤ xmax) (m : ℕ) :
    ‖heckeRTermX k j m x‖ ≤ (240 * (1 + xmax) ^ 4 * Real.exp (xmin / 2)) * ((m + 2 : ℕ) : ℝ) ^ (2 * k + 5) * Real.exp (-(xmin / 2) * ((m + 2 : ℕ) : ℝ)) := by
  set a := ((m + 1 : ℕ) : ℝ); set z := a * x
  have hEz : |polyaEPoly j z| ≤ 240 * (max 1 z) ^ 4 := by
    rcases le_total 1 z with h1 | h1
    · rw [max_eq_right h1]; exact (hecke_E_abs_le hj h1).2.trans (by linarith [pow_nonneg (by linarith : 0 ≤ z) 4])
    · rw [max_eq_left h1, one_pow, mul_one]
      have hz0 : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hz2 : z ^ 2 ≤ 1 := by nlinarith
      have hz3 : z ^ 3 ≤ 1 := by nlinarith
      have hz4 : z ^ 4 ≤ 1 := by nlinarith
      rcases j with _ | _ | _ | _ | _ | j'
      · norm_num [polyaEPoly]
      · simp only [polyaEPoly]; rw [abs_le]; constructor <;> linarith
      · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
      · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
      · simp only [polyaEPoly]; rw [abs_le]; constructor <;> nlinarith
      · exfalso; linarith
  have hm2 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by linarith : 1 ≤ m + 2)
  have hle : max 1 z ≤ ((m + 2 : ℕ) : ℝ) * (1 + xmax) := max_le (by nlinarith [show 0 ≤ xmax by linarith]) (by dsimp only [z, a]; push_cast; nlinarith)
  have he_le : Real.exp (-z) ≤ Real.exp (xmin / 2) * Real.exp (-(xmin / 2) * ((m + 2 : ℕ) : ℝ)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [z, a]; push_cast; nlinarith)
  unfold heckeRTermX; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
  calc |heckeHarmonicCoeff k (m + 2)| * |polyaEPoly j z| * Real.exp (-z) ≤ ((m + 2 : ℕ) : ℝ) ^ (2 * k + 1) * (240 * (((m + 2 : ℕ) : ℝ) * (1 + xmax)) ^ 4) * (Real.exp (xmin / 2) * Real.exp (-(xmin / 2) * ((m + 2 : ℕ) : ℝ))) := by gcongr; exact heckeHarmonicCoeff_abs_le k (m + 2); exact hEz.trans (by gcongr)
    _ = _ := by rw [mul_pow, show 2 * k + 5 = (2 * k + 1) + 4 by ring, pow_add]; ring

lemma heckeRTermX_summable (k j : ℕ) (hj : j ≤ 4) {x : ℝ} (hx : 0 < x) : Summable (fun m : ℕ => heckeRTermX k j m x) :=
  Summable.of_norm_bounded (summable_shifted_pow_exp (240 * (1 + x) ^ 4 * Real.exp (x / 2)) (2 * k + 5) (by linarith : 0 < x / 2))
    (fun m => heckeRTermX_norm_le k j hj hx le_rfl le_rfl m)

lemma heckeRSeries_split_prefix (k j K : ℕ) (hj : j ≤ 4) (x : ℝ) (hx : 0 < x) :
    (∑' m : ℕ, heckeRTermX k j m x) = (∑ m ∈ Finset.range K, heckeRTermX k j m x) + ∑' m : ℕ, heckeRTermX k j (m + K) x :=
  ((heckeRTermX_summable k j hj hx).sum_add_tsum_nat_add K).symm

private lemma heckeTheta4k_eq_T0_one_add (k : ℕ) (u : ℝ) : heckeTheta4k k (Real.exp (2 * u)) = 4 * Real.exp (-(polyaXVar u)) * (1 + heckeRSeries k 0 u) := by
  have hsum : Summable (fun n : ℕ => heckeHarmonicCoeff k (n + 1) * Real.exp (-Real.pi * Real.exp (2 * u) * ((n + 1 : ℕ) : ℝ))) := by
    refine Summable.of_norm_bounded ((summable_nat_pow_exp_neg_lin_engine (2 * k + 1) (mul_pos Real.pi_pos (Real.exp_pos (2 * u)))).comp_injective Nat.succ_injective) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -Real.pi * Real.exp (2 * u) * ((n + 1 : ℕ) : ℝ) = -(Real.pi * Real.exp (2 * u)) * ((n.succ : ℕ) : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (heckeHarmonicCoeff_abs_le k (n + 1)) (Real.exp_pos _).le
  have hex : ∀ m : ℕ, heckeHarmonicCoeff k (m + 1 + 1) * Real.exp (-Real.pi * Real.exp (2 * u) * ((m + 1 + 1 : ℕ) : ℝ)) =
      Real.exp (-(Real.pi * Real.exp (2 * u))) * (heckeHarmonicCoeff k (m + 2) * Real.exp (-(((m + 1 : ℕ) : ℝ) * (Real.pi * Real.exp (2 * u))))) := fun m => by
    rw [show m + 1 + 1 = m + 2 by ring, show -Real.pi * Real.exp (2 * u) * ((m + 2 : ℕ) : ℝ) = -(Real.pi * Real.exp (2 * u)) + -(((m + 1 : ℕ) : ℝ) * (Real.pi * Real.exp (2 * u))) by push_cast; ring, Real.exp_add]
    ring
  unfold heckeTheta4k heckeRSeries heckeRTermX polyaXVar polyaEPoly
  rw [hsum.tsum_eq_zero_add, (heckeHarmonicCoeff_eval_le7 k).1]; simp only [pow_zero, mul_one, zero_add, Nat.cast_one]
  simp_rw [hex, tsum_mul_left]; rw [one_mul]; ring

lemma hecke_one_two_1R_pos {k : ℕ} (hk : k = 1 ∨ k = 2) {u : ℝ} (hu : -(1 / 10 : ℝ) < u) : 0 < 1 + heckeRSeries k 0 u := by
  have hx : (5 / 2 : ℝ) ≤ polyaXVar u := (polyaXVar_ge_five_halves hu).1.le
  have hq : Real.exp (-(5 / 2 : ℝ) / 4) ≤ 53529 / 100000 := by
    rw [show -(5 / 2 : ℝ) / 4 = -((5 / 2 : ℝ) / 4) by ring]
    exact exp_neg_le_pt5_pow (m := 1) (xN := 62500) (eHi := 53529) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(((4 + 1 : ℕ) : ℝ) * (5 / 2 : ℝ))) ≤ (53529 / 100000 : ℝ) ^ 20 := exp_neg_le_pt5_pow (m := 20) (xN := 62500) (eHi := 53529) (by norm_num) rfl (by norm_num) le_rfl
  have he1 : Real.exp (-(polyaXVar u)) ≤ (53529 / 100000 : ℝ) ^ 4 := exp_neg_le_pt5_pow (m := 4) (xN := 62500) (eHi := 53529) (by norm_num) rfl (by norm_num; linarith) le_rfl
  have he4 : Real.exp (-(4 * polyaXVar u)) ≤ (53529 / 100000 : ℝ) ^ 16 := exp_neg_le_pt5_pow (m := 16) (xN := 62500) (eHi := 53529) (by norm_num) rfl (by norm_num; linarith) le_rfl
  have hpre : ∑ m ∈ Finset.range 4, heckeRTermX k 0 m (polyaXVar u) =
      heckeHarmonicCoeff k 2 * Real.exp (-polyaXVar u) + heckeHarmonicCoeff k 3 * Real.exp (-(2 * polyaXVar u)) +
      heckeHarmonicCoeff k 4 * Real.exp (-(3 * polyaXVar u)) + heckeHarmonicCoeff k 5 * Real.exp (-(4 * polyaXVar u)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    unfold heckeRTermX polyaEPoly; norm_num
  unfold heckeRSeries; rw [heckeRSeries_split_prefix k 0 4 (by norm_num) (polyaXVar u) (by linarith), hpre]
  rcases hk with rfl | rfl
  · have htl := hecke_tail_abs_le 1 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hez hq hx
    dsimp only at htl
    have htl_bd : |∑' m : ℕ, heckeRTermX 1 0 (m + 4) (polyaXVar u)| ≤ 1 / 100 := htl.trans (by norm_num)
    rw [(heckeHarmonicCoeff_eval_le7 1).2.2.1, heckeHarmonicCoeff_k123_values.1.1, heckeHarmonicCoeff_k123_values.1.2.1, heckeHarmonicCoeff_k123_values.1.2.2]
    have hp4 : (0 : ℝ) ≤ 16 * Real.exp (-(3 * polyaXVar u)) := by positivity
    linarith [(abs_le.mp htl_bd).1, he1, he4, hp4]
  · have htl := hecke_tail_abs_le 2 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hez hq hx
    dsimp only at htl
    have htl_bd : |∑' m : ℕ, heckeRTermX 2 0 (m + 4) (polyaXVar u)| ≤ 1 / 10 := htl.trans (by norm_num)
    rw [(heckeHarmonicCoeff_eval_le7 2).2.2.1, heckeHarmonicCoeff_k123_values.2.1.1, heckeHarmonicCoeff_k123_values.2.1.2.1, heckeHarmonicCoeff_k123_values.2.1.2.2]
    have hp2 : (0 : ℝ) ≤ 16 * Real.exp (-(polyaXVar u)) := by positivity
    have hp4 : (0 : ℝ) ≤ 256 * Real.exp (-(3 * polyaXVar u)) := by positivity
    linarith [(abs_le.mp htl_bd).1, he4, hp2, hp4]

theorem heckeTheta4k_one_pos : ∀ t : ℝ, 1 ≤ t → 0 < heckeTheta4k 1 t := fun t ht => by
  rw [show t = Real.exp (2 * (Real.log t / 2)) by rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log (by linarith)], heckeTheta4k_eq_T0_one_add]
  exact mul_pos (by positivity) (hecke_one_two_1R_pos (Or.inl rfl) (by linarith [div_nonneg (Real.log_nonneg ht) (by norm_num : (0 : ℝ) ≤ 2)]))

theorem heckeTheta4k_two_pos : ∀ t : ℝ, 1 ≤ t → 0 < heckeTheta4k 2 t := fun t ht => by
  rw [show t = Real.exp (2 * (Real.log t / 2)) by rw [show 2 * (Real.log t / 2) = Real.log t by ring, Real.exp_log (by linarith)], heckeTheta4k_eq_T0_one_add]
  exact mul_pos (by positivity) (hecke_one_two_1R_pos (Or.inr rfl) (by linarith [div_nonneg (Real.log_nonneg ht) (by norm_num : (0 : ℝ) ≤ 2)]))

theorem heckeLambda_one_two_real_axis_pos_and_ne_zero (k : ℕ) (hk : k = 1 ∨ k = 2) (σ : ℝ) : 0 < heckeLambdaReal k σ ∧ heckeLambda k (σ : ℂ) ≠ 0 := by
  rcases hk with rfl | rfl
  · exact (heckeLambda_symm_and_pos_of_theta_pos 1).2.2 heckeTheta4k_one_pos σ
  · exact (heckeLambda_symm_and_pos_of_theta_pos 2).2.2 heckeTheta4k_two_pos σ

/-- **`R5-GUARD-H1`:** `heckeTheta4k 3 1 < 0` at weight 12. -/
theorem r5_guard_h1_theta12_neg_at_one : heckeTheta4k 3 1 < 0 := by
  have hx : (31415 / 10000 : ℝ) ≤ polyaXVar 0 := by unfold polyaXVar; simp only [mul_zero, Real.exp_zero, mul_one]; linarith [Real.pi_gt_d4]
  have hq : Real.exp (-(31415 / 10000 : ℝ) / 4) ≤ 45598 / 100000 := by
    rw [show -(31415 / 10000 : ℝ) / 4 = -((31415 / 10000 : ℝ) / 4) by ring]
    exact exp_neg_le_pt5_pow (m := 1) (xN := 78537) (eHi := 45598) (by norm_num) rfl (by norm_num) (by norm_num)
  have hez : Real.exp (-(((4 + 1 : ℕ) : ℝ) * (31415 / 10000 : ℝ))) ≤ (45598 / 100000 : ℝ) ^ 20 := exp_neg_le_pt5_pow (m := 20) (xN := 78537) (eHi := 45598) (by norm_num) rfl (by norm_num) le_rfl
  have htl := hecke_tail_abs_le 3 0 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hez hq hx
  dsimp only at htl
  have htl_bd : |∑' m : ℕ, heckeRTermX 3 0 (m + 4) (polyaXVar 0)| ≤ 1 / 10 := htl.trans (by norm_num)
  have he1 : (4319 / 100000 : ℝ) ≤ Real.exp (-(polyaXVar 0)) := by unfold polyaXVar; simp only [mul_zero, Real.exp_zero, mul_one]; exact exp_neg_ge_pt5_pow (m := 4) (xN := 78540) (eLo := 45590) (by norm_num) rfl (by norm_num; linarith [Real.pi_lt_d4]) (by norm_num)
  have he_hi : Real.exp (-(polyaXVar 0)) ≤ 4323 / 100000 := by unfold polyaXVar; simp only [mul_zero, Real.exp_zero, mul_one]; exact exp_neg_le_pt5_pow (m := 4) (xN := 78537) (eHi := 45598) (by norm_num) rfl (by norm_num; linarith [Real.pi_gt_d4]) (by norm_num)
  have he3 : Real.exp (-(3 * polyaXVar 0)) ≤ (4323 / 100000 : ℝ) ^ 3 := by rw [show -(3 * polyaXVar 0) = (3 : ℕ) * (-(polyaXVar 0)) by push_cast; ring, Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he_hi 3
  have he4 : Real.exp (-(4 * polyaXVar 0)) ≤ (4323 / 100000 : ℝ) ^ 4 := by rw [show -(4 * polyaXVar 0) = (4 : ℕ) * (-(polyaXVar 0)) by push_cast; ring, Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he_hi 4
  have hpre : ∑ m ∈ Finset.range 4, heckeRTermX 3 0 m (polyaXVar 0) =
      heckeHarmonicCoeff 3 2 * Real.exp (-polyaXVar 0) + heckeHarmonicCoeff 3 3 * Real.exp (-(2 * polyaXVar 0)) +
      heckeHarmonicCoeff 3 4 * Real.exp (-(3 * polyaXVar 0)) + heckeHarmonicCoeff 3 5 * Real.exp (-(4 * polyaXVar 0)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    unfold heckeRTermX polyaEPoly; norm_num
  rw [show (1 : ℝ) = Real.exp (2 * 0) by simp, heckeTheta4k_eq_T0_one_add]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  unfold heckeRSeries; rw [heckeRSeries_split_prefix 3 0 4 (by norm_num) (polyaXVar 0) (by linarith), hpre]
  rw [(heckeHarmonicCoeff_eval_le7 3).2.2.1, heckeHarmonicCoeff_k123_values.2.2.1, heckeHarmonicCoeff_k123_values.2.2.2.1, heckeHarmonicCoeff_k123_values.2.2.2.2]
  linarith [(abs_le.mp htl_bd).2, he1, he3, he4]

-- SECTION 3: KERNEL SMOOTHNESS, EVENNESS & RADIAL LOG-SLOPE TURÁN ENGINE

theorem heckePolyaKernel_even {k : ℕ} (hk : 1 ≤ k) (u : ℝ) : heckePolyaKernel k (-u) = heckePolyaKernel k u := by
  unfold heckePolyaKernel; rw [show Real.exp (2 * (-u)) = 1 / Real.exp (2 * u) by rw [one_div, ← Real.exp_neg]; congr 1; ring,
    heckeTheta4k_one_div hk (Real.exp_pos (2 * u)), show (Real.exp (2 * u)) ^ (4 * k + 1) = Real.exp (((4 * k + 1 : ℕ) : ℝ) * (2 * u)) by rw [← Real.exp_natCast_mul], ← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

theorem heckePolyaKernel_contDiff (k : ℕ) : ContDiff ℝ 5 (heckePolyaKernel k) := by
  let g : ℕ → ℂ → ℂ := fun n w => 4 * ((heckeHarmonicCoeff k (n + 1) : ℝ) : ℂ) * cexp (-Real.pi * ((n + 1 : ℕ) : ℂ) * w)
  let U : Set ℂ := {w : ℂ | 0 < w.re}; have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiffU : DifferentiableOn ℂ (fun w => ∑' n : ℕ, g n w) U := fun w₀ hw₀ => by
    set r : ℝ := w₀.re / 2; have hr : 0 < r := by dsimp only [r]; linarith [show 0 < w₀.re from hw₀]
    let bd : ℕ → ℝ := fun n => 4 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ (2 * k + 2) * Real.exp (-Real.pi * r * ((n + 1 : ℕ) : ℝ))
    have hbd : Summable bd := (((summable_nat_pow_exp_neg_lin_engine (2 * k + 2) (mul_pos Real.pi_pos hr)).comp_injective Nat.succ_injective).mul_left (4 * Real.pi)).congr fun n => by
      dsimp only [bd, Function.comp_def]; push_cast; ring
    exact (hasDerivAt_tsum_of_isPreconnected hbd Metric.isOpen_ball (convex_ball w₀ r).isPreconnected
      (fun n w _ => (((hasDerivAt_id w).const_mul (-Real.pi * ((n + 1 : ℕ) : ℂ))).cexp).const_mul (4 * ((heckeHarmonicCoeff k (n + 1) : ℝ) : ℂ)))
      (fun n w hw => by
        have hw_re : r ≤ w.re := by
          have hsub := (Complex.abs_re_le_norm (w - w₀)).trans (by simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hw).le)
          rw [Complex.sub_re] at hsub; dsimp only [r] at *; linarith [(abs_le.mp hsub).1, show 0 < w₀.re from hw₀]
        have hre : (-Real.pi * ((n + 1 : ℕ) : ℂ) * w).re = -Real.pi * ((n + 1 : ℕ) : ℝ) * w.re := by
          rw [show -(Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) * w = ((-Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w by push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        simp only [id_eq]
        rw [show 4 * ((heckeHarmonicCoeff k (n + 1) : ℝ) : ℂ) * (cexp (-Real.pi * ((n + 1 : ℕ) : ℂ) * w) * (-Real.pi * ((n + 1 : ℕ) : ℂ) * 1)) =
            4 * ((heckeHarmonicCoeff k (n + 1) : ℝ) : ℂ) * ((Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-cexp (-Real.pi * ((n + 1 : ℕ) : ℂ) * w)) by push_cast; ring,
          norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)), norm_neg, Complex.norm_exp, hre]
        have hpin : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
        calc 4 * |heckeHarmonicCoeff k (n + 1)| * (Real.pi * ((n + 1 : ℕ) : ℝ)) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) * w.re)
            ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1) * (Real.pi * ((n + 1 : ℕ) : ℝ)) * Real.exp (-Real.pi * r * ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (heckeHarmonicCoeff_abs_le k (n + 1)) (by norm_num)) (by positivity))
                (Real.exp_le_exp.mpr (by nlinarith [hpin, hw_re])) (Real.exp_pos _).le (by positivity)
          _ = bd n := by dsimp only [bd]; rw [pow_succ]; ring)
      (Metric.mem_ball_self hr)
      (hbd.of_norm_bounded fun n => by
        simp only [bd, id_eq]
        have hre0 : (-Real.pi * ((n + 1 : ℕ) : ℂ) * w₀).re = -Real.pi * ((n + 1 : ℕ) : ℝ) * w₀.re := by
          rw [show -(Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) * w₀ = ((-Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w₀ by push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre0]
        have h1 : |heckeHarmonicCoeff k (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * k + 2) := (heckeHarmonicCoeff_abs_le k (n + 1)).trans (le_mul_of_one_le_right (by positivity) (show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) |>.trans_eq (pow_succ _ _))
        have h4pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
        have hpin0 : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
        calc 4 * |heckeHarmonicCoeff k (n + 1)| * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) * w₀.re) ≤ 4 * (Real.pi * ((n + 1 : ℕ) : ℝ) ^ (2 * k + 2)) * Real.exp (-Real.pi * r * ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (by positivity) h4pi).trans' h1) (by norm_num))
                (Real.exp_le_exp.mpr (by nlinarith [hpin0, (show r ≤ w₀.re by dsimp only [r]; linarith [show 0 < w₀.re from hw₀])])) (Real.exp_pos _).le (by positivity)
          _ = _ := by ring)
      (Metric.mem_ball_self hr)).differentiableAt.differentiableWithinAt
  have hcont_th : ContDiff ℝ 5 (fun u : ℝ => heckeTheta4k k (Real.exp (2 * u))) := by
    have hC : ContDiffOn ℝ 5 (fun w : ℂ => (∑' n : ℕ, g n w).re) U := Complex.reCLM.contDiff.comp_contDiffOn ((hdiffU.contDiffOn hU).restrict_scalars ℝ)
    have harg : ContDiff ℝ 5 (fun u : ℝ => ((Real.exp (2 * u) : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have heq : (fun u : ℝ => heckeTheta4k k (Real.exp (2 * u))) = fun u => (∑' n : ℕ, g n ((Real.exp (2 * u) : ℝ) : ℂ)).re := funext fun u => by
      unfold heckeTheta4k
      have hg_eq : (fun n : ℕ => g n ((Real.exp (2 * u) : ℝ) : ℂ)) = fun n : ℕ => (((4 * (heckeHarmonicCoeff k (n + 1) * Real.exp (-Real.pi * Real.exp (2 * u) * ((n + 1 : ℕ) : ℝ))) : ℝ) : ℂ)) := by
        ext n; dsimp only [g]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp, ← mul_assoc]
        congr 2; push_cast; ring
      rw [hg_eq, ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left]
    rw [heq]; exact hC.comp_contDiff harg fun u => by change 0 < ((Real.exp (2 * u) : ℝ) : ℂ).re; rw [Complex.ofReal_re]; exact Real.exp_pos (2 * u)
  unfold heckePolyaKernel; exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hcont_th

private lemma heckePolyaKernel_eq_T0_mul (k : ℕ) (u : ℝ) : heckePolyaKernel k u = heckeT0 k u * (1 + heckeRSeries k 0 u) := by
  unfold heckePolyaKernel heckeT0; rw [heckeTheta4k_eq_T0_one_add]; ring

private lemma heckeRSeries_hasDerivAt (k : ℕ) {u₀ : ℝ} (hu₀ : -(1 / 10 : ℝ) < u₀) :
    HasDerivAt (heckeRSeries k 0) (heckeRSeries k 1 u₀) u₀ ∧ HasDerivAt (heckeRSeries k 1) (heckeRSeries k 2 u₀) u₀ ∧
    HasDerivAt (heckeRSeries k 2) (heckeRSeries k 3 u₀) u₀ ∧ HasDerivAt (heckeRSeries k 3) (heckeRSeries k 4 u₀) u₀ := by
  have hx : ∀ u : ℝ, HasDerivAt polyaXVar (2 * polyaXVar u) u := fun u => by unfold polyaXVar; refine ((((hasDerivAt_id u).const_mul 2).exp).const_mul Real.pi).congr_deriv ?_; simp; ring
  have htd : ∀ (m : ℕ) (u : ℝ), HasDerivAt (fun t => heckeRTermX k 0 m (polyaXVar t)) (heckeRTermX k 1 m (polyaXVar u)) u ∧
      HasDerivAt (fun t => heckeRTermX k 1 m (polyaXVar t)) (heckeRTermX k 2 m (polyaXVar u)) u ∧
      HasDerivAt (fun t => heckeRTermX k 2 m (polyaXVar t)) (heckeRTermX k 3 m (polyaXVar u)) u ∧
      HasDerivAt (fun t => heckeRTermX k 3 m (polyaXVar t)) (heckeRTermX k 4 m (polyaXVar u)) u := fun m u => by
    have hz : HasDerivAt (fun t => ((m + 1 : ℕ) : ℝ) * polyaXVar t) (2 * (((m + 1 : ℕ) : ℝ) * polyaXVar u)) u := ((hx u).const_mul _).congr_deriv (by ring)
    set z := ((m + 1 : ℕ) : ℝ) * polyaXVar u; have hz_pos : 0 < z := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) (by unfold polyaXVar; positivity)
    have step : ∀ j : ℕ, (∀ z0 : ℝ, z0 ≠ 0 → HasDerivAt (fun t => polyaEPoly j t * Real.exp (-t)) ((-(polyaEPoly (j + 1) z0) / (2 * z0)) * Real.exp (-z0)) z0) →
        HasDerivAt (fun t => heckeRTermX k j m (polyaXVar t)) (heckeRTermX k (j + 1) m (polyaXVar u)) u := fun j hs => by
      have hc := ((hs z hz_pos.ne').comp u hz).const_mul (heckeHarmonicCoeff k (m + 2) * (-1 : ℝ) ^ j)
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun t => by unfold heckeRTermX; dsimp only [Function.comp_def]; ring)).congr_deriv ?_
      unfold heckeRTermX; dsimp only [z]
      have hx_ne : polyaXVar u ≠ 0 := by unfold polyaXVar; positivity
      rw [pow_succ]; field_simp [hx_ne, (Nat.cast_add_one_pos m).ne']
    exact ⟨step 0 (fun z0 hz0 => by simp only [polyaEPoly, one_mul]; exact (hasDerivAt_neg z0).exp.congr_deriv (by field_simp [hz0])),
      step 1 (fun z0 hz0 => by simp only [polyaEPoly]; exact (((hasDerivAt_id z0).const_mul 2).mul (hasDerivAt_neg z0).exp).congr_deriv (by simp; field_simp [hz0]; ring)),
      step 2 (fun z0 hz0 => by
        simp only [polyaEPoly]
        have hP : HasDerivAt (fun t : ℝ => 4 * t ^ 2 - 4 * t) (8 * z0 - 4) z0 :=
          (((hasDerivAt_pow 2 z0).const_mul 4).congr_deriv (by ring)).sub (by simpa using (hasDerivAt_id z0).const_mul 4)
        exact (hP.mul (hasDerivAt_neg z0).exp).congr_deriv (by field_simp [hz0]; ring)),
      step 3 (fun z0 hz0 => by
        simp only [polyaEPoly]
        have hP : HasDerivAt (fun t : ℝ => 8 * t ^ 3 - 24 * t ^ 2 + 8 * t) (24 * z0 ^ 2 - 48 * z0 + 8) z0 :=
          ((((hasDerivAt_pow 3 z0).const_mul 8).congr_deriv (by ring)).sub
            (((hasDerivAt_pow 2 z0).const_mul 24).congr_deriv (by ring))).add
            (by simpa using (hasDerivAt_id z0).const_mul 8)
        exact (hP.mul (hasDerivAt_neg z0).exp).congr_deriv (by field_simp [hz0]; ring))⟩
  let r : ℝ := (u₀ + 1 / 10) / 2; have hr : 0 < r := by dsimp only [r]; linarith
  set xmin : ℝ := 5 / 2; set xmax : ℝ := Real.pi * Real.exp (2 * (u₀ + r))
  let M : ℝ := 240 * (1 + xmax) ^ 4 * Real.exp (xmin / 2)
  let maj : ℕ → ℝ := fun m => M * ((m + 2 : ℕ) : ℝ) ^ (2 * k + 5) * Real.exp (-(xmin / 2) * ((m + 2 : ℕ) : ℝ))
  have hmaj : Summable maj := summable_shifted_pow_exp M (2 * k + 5) (by dsimp only [xmin]; positivity)
  have hbd : ∀ (j : ℕ) (hj : j ≤ 4) (m : ℕ) (u : ℝ), u ∈ Metric.ball u₀ r → ‖heckeRTermX k j m (polyaXVar u)‖ ≤ maj m := fun j hj m u hu => by
    have hmem := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    have hu_lo : -(1 / 10 : ℝ) < u := by dsimp only [r] at hmem; linarith [hmem.1]
    have hu_hi : 2 * u ≤ 2 * (u₀ + r) := by dsimp only [r] at hmem ⊢; linarith [hmem.2]
    exact heckeRTermX_norm_le k j hj (by positivity) (polyaXVar_ge_five_halves hu_lo).1.le
      (by dsimp only [xmax]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_hi) Real.pi_pos.le) m
  have mk : ∀ j : ℕ, j ≤ 3 → HasDerivAt (heckeRSeries k j) (heckeRSeries k (j + 1) u₀) u₀ := fun j hj => by
    have hdrv : ∀ m u, u ∈ Metric.ball u₀ r → HasDerivAt (fun t => heckeRTermX k j m (polyaXVar t)) (heckeRTermX k (j + 1) m (polyaXVar u)) u := by
      rcases j with _ | _ | _ | _ | j'; exact fun m u _ => (htd m u).1; exact fun m u _ => (htd m u).2.1; exact fun m u _ => (htd m u).2.2.1; exact fun m u _ => (htd m u).2.2.2; exfalso; linarith
    exact hasDerivAt_tsum_of_isPreconnected hmaj Metric.isOpen_ball (convex_ball u₀ r).isPreconnected hdrv (fun m u hu => hbd (j + 1) (by linarith) m u hu) (Metric.mem_ball_self hr) (hmaj.of_norm_bounded fun m => hbd j (by linarith) m u₀ (Metric.mem_ball_self hr)) (Metric.mem_ball_self hr)
  exact ⟨mk 0 (by norm_num), mk 1 (by norm_num), mk 2 (by norm_num), mk 3 (by norm_num)⟩

lemma hasDerivAt_log_heckePolyaKernel_chain {k : ℕ} (hk : 1 ≤ k) (h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + heckeRSeries k 0 t) :
    (∀ u : ℝ, -(1 / 10 : ℝ) < u →
      0 < heckePolyaKernel k u ∧ HasDerivAt (heckePolyaKernel k) (heckePhiDeriv k u) u ∧
      HasDerivAt (fun t => Real.log (heckePolyaKernel k t)) (heckePhiDeriv k u / heckePolyaKernel k u) u ∧
      HasDerivAt (deriv (fun t => Real.log (heckePolyaKernel k t))) (iteratedDeriv 2 (fun t => Real.log (heckePolyaKernel k t)) u) u ∧
      HasDerivAt (iteratedDeriv 2 (fun t => Real.log (heckePolyaKernel k t))) (iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel k t)) u) u ∧
      iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel k t)) u = heckeL3 k u ∧
      HasDerivAt (iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel k t))) (-16 * polyaXVar u + heckeLog1RDeriv4 k u) u) ∧
    (deriv (fun t => Real.log (heckePolyaKernel k t)) 0 = 0 ∧ iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel k t)) 0 = 0) := by
  let Φ := heckePolyaKernel k; let Φ' := heckePhiDeriv k; let L : ℝ → ℝ := fun t => Real.log (Φ t)
  have hPhi_pos : ∀ u : ℝ, -(1 / 10 : ℝ) < u → 0 < Φ u := fun u hu => by dsimp only [Φ]; rw [heckePolyaKernel_eq_T0_mul]; exact mul_pos (by unfold heckeT0; positivity) (h1R_pos u hu)
  have hdx : ∀ u : ℝ, HasDerivAt polyaXVar (2 * polyaXVar u) u := fun u => by unfold polyaXVar; refine ((((hasDerivAt_id u).const_mul 2).exp).const_mul Real.pi).congr_deriv ?_; simp; ring
  have hPhi_d : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt Φ (Φ' u) u := fun u hu => by
    have hT0 : HasDerivAt (heckeT0 k) (((4 * k + 1 : ℝ) - 2 * polyaXVar u) * heckeT0 k u) u := by
      have hexp1 : HasDerivAt (fun t : ℝ => 4 * Real.exp ((4 * k + 1 : ℝ) * t)) (4 * (Real.exp ((4 * k + 1 : ℝ) * u) * (4 * k + 1 : ℝ))) u :=
        (((hasDerivAt_id u).const_mul (4 * k + 1 : ℝ)).exp.const_mul (4 : ℝ)).congr_deriv (by simp only [id_eq, mul_one])
      have hexp2 : HasDerivAt (fun t : ℝ => Real.exp (-(polyaXVar t))) (Real.exp (-(polyaXVar u)) * -(2 * polyaXVar u)) u :=
        ((hdx u).neg.exp).congr_of_eventuallyEq (Eventually.of_forall fun t => by simp)
      exact ((hexp1.mul hexp2).congr_of_eventuallyEq (Eventually.of_forall fun t => by unfold heckeT0; rfl)).congr_deriv (by unfold heckeT0; ring)
    exact ((hT0.mul ((heckeRSeries_hasDerivAt k hu).1.const_add 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp only [Pi.mul_apply, ← heckePolyaKernel_eq_T0_mul k t]; rfl)).congr_deriv (by unfold Φ' heckePhiDeriv; ring)
  let D1 : ℝ → ℝ := fun u => ((4 * k + 1 : ℝ) - 2 * polyaXVar u) + heckeRSeries k 1 u / (1 + heckeRSeries k 0 u)
  let D2 : ℝ → ℝ := fun u => -4 * polyaXVar u + (heckeRSeries k 2 u * (1 + heckeRSeries k 0 u) - heckeRSeries k 1 u ^ 2) / (1 + heckeRSeries k 0 u) ^ 2
  have hL_d1 : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt L (Φ' u / Φ u) u := fun u hu => (hPhi_d u hu).log (hPhi_pos u hu).ne'
  have hderiv_L_eq : ∀ u : ℝ, -(1 / 10 : ℝ) < u → deriv L u = D1 u := fun u hu => by
    rw [(hL_d1 u hu).deriv]; dsimp only [Φ, Φ', D1]; rw [heckePolyaKernel_eq_T0_mul]; unfold heckePhiDeriv
    have hT0_ne : heckeT0 k u ≠ 0 := by unfold heckeT0; positivity
    field_simp [hT0_ne, (h1R_pos u hu).ne']
  have hD1_d : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt D1 (D2 u) u := fun u hu => by
    have ⟨hR1, hR2, _, _⟩ := heckeRSeries_hasDerivAt k hu; have h1R := h1R_pos u hu
    have h1 := ((HasDerivAt.const_sub (4 * k + 1 : ℝ) ((hdx u).const_mul 2)).add (hR2.div (hR1.const_add 1) h1R.ne')).congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp only [D1])
    exact h1.congr_deriv (by dsimp only [D2]; field_simp [h1R.ne']; ring)
  have hL_d2 : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt (deriv L) (D2 u) u := fun u hu => (hD1_d u hu).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hu] with s hs; exact hderiv_L_eq s hs)
  have hd2_eq : ∀ u : ℝ, -(1 / 10 : ℝ) < u → iteratedDeriv 2 L u = D2 u := fun u hu => by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, (hL_d2 u hu).deriv]
  have hD2_d : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt D2 (heckeL3 k u) u := fun u hu => by
    have ⟨hR1, hR2, hR3, _⟩ := heckeRSeries_hasDerivAt k hu; have h1R := h1R_pos u hu
    have h1 := (((hdx u).const_mul (-4)).add (((hR3.mul (hR1.const_add 1)).sub (hR2.pow 2)).div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R.ne'))).congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp only [D2])
    exact h1.congr_deriv (by unfold heckeL3; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; norm_num; field_simp [h1R.ne']; ring)
  have hL_d3 : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt (iteratedDeriv 2 L) (heckeL3 k u) u := fun u hu => (hD2_d u hu).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hu] with s hs; exact hd2_eq s hs)
  have hd3_eq : ∀ u : ℝ, -(1 / 10 : ℝ) < u → iteratedDeriv 3 L u = heckeL3 k u := fun u hu => by rw [iteratedDeriv_succ, (hL_d3 u hu).deriv]
  have hL_d4 : ∀ u : ℝ, -(1 / 10 : ℝ) < u → HasDerivAt (iteratedDeriv 3 L) (-16 * polyaXVar u + heckeLog1RDeriv4 k u) u := fun u hu => by
    have ⟨hR1, hR2, hR3, hR4⟩ := heckeRSeries_hasDerivAt k hu; have h1R := h1R_pos u hu
    have h1 := (((hdx u).const_mul (-8)).add (((hR4.div (hR1.const_add 1) h1R.ne').sub (((hR3.const_mul 3).mul hR2).div ((hR1.const_add 1).pow 2) (pow_ne_zero 2 h1R.ne'))).add
      (((hR2.pow 3).const_mul 2).div ((hR1.const_add 1).pow 3) (pow_ne_zero 3 h1R.ne'))))
    have h2 : HasDerivAt (heckeL3 k) (-16 * polyaXVar u + heckeLog1RDeriv4 k u) u :=
      (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by unfold heckeL3; dsimp; ring)).congr_deriv
        (by unfold heckeLog1RDeriv4; dsimp; field_simp [h1R.ne']; ring)
    exact h2.congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hu] with s hs; exact hd3_eq s hs)
  have hchain : ∀ u : ℝ, -(1 / 10 : ℝ) < u → 0 < Φ u ∧ HasDerivAt Φ (Φ' u) u ∧ HasDerivAt L (Φ' u / Φ u) u ∧ HasDerivAt (deriv L) (iteratedDeriv 2 L u) u ∧
      HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L u) u ∧ iteratedDeriv 3 L u = heckeL3 k u ∧ HasDerivAt (iteratedDeriv 3 L) (-16 * polyaXVar u + heckeLog1RDeriv4 k u) u :=
    fun u hu => ⟨hPhi_pos u hu, hPhi_d u hu, hL_d1 u hu, (hd2_eq u hu) ▸ hL_d2 u hu, (hd3_eq u hu) ▸ hL_d3 u hu, hd3_eq u hu, hL_d4 u hu⟩
  have hL_even : ∀ t : ℝ, L (-t) = L t := fun t => by dsimp only [L, Φ]; rw [heckePolyaKernel_even hk t]
  have hd1_odd : ∀ t : ℝ, -(1 / 10 : ℝ) < t → t < 1 / 10 → deriv L (-t) = -deriv L t := fun t hlo hhi => by
    have hd_neg := hL_d1 (-t) (by linarith)
    linarith [((hd_neg.comp t (hasDerivAt_neg t)).congr_of_eventuallyEq (Eventually.of_forall fun s => (hL_even s).symm)).unique (hL_d1 t hlo), hd_neg.deriv, (hL_d1 t hlo).deriv]
  have hd1_0 : deriv L 0 = 0 := by have h := hd1_odd 0 (by norm_num) (by norm_num); rw [neg_zero] at h; linarith
  have hd2_even : ∀ t : ℝ, -(1 / 10 : ℝ) < t → t < 1 / 10 → iteratedDeriv 2 L (-t) = iteratedDeriv 2 L t := fun t hlo hhi => by
    have hd_neg := (hchain (-t) (by linarith)).2.2.2.1
    linarith [((hd_neg.comp t (hasDerivAt_neg t)).congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds hlo hhi] with s hs; exact (hd1_odd s hs.1 hs.2).symm)).unique (hchain t hlo).2.2.2.1.neg]
  have hd3_0 : iteratedDeriv 3 L 0 = 0 := by
    have hd0 := (hchain 0 (by norm_num)).2.2.2.2.1; have hd0' : HasDerivAt (iteratedDeriv 2 L) (iteratedDeriv 3 L 0) (-0) := by simpa only [neg_zero] using hd0
    linarith [((hd0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 10 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 10)] with s hs; exact (hd2_even s hs.1 hs.2).symm)).unique hd0]
  exact ⟨hchain, hd1_0, hd3_0⟩

lemma hecke_turan_of_L3_nonpos {k : ℕ} (hk : 1 ≤ k) (h1R_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < 1 + heckeRSeries k 0 t)
    {B : ℝ} (hB : 0 ≤ B) (hR_bd : ∀ u : ℝ, 0 ≤ u → |heckeRSeries k 0 u| ≤ B ∧ |heckeRSeries k 1 u| ≤ B)
    (hL3 : ∀ u : ℝ, 0 ≤ u → iteratedDeriv 3 (fun t => Real.log (heckePolyaKernel k t)) u ≤ 0) :
    (∀ u : ℝ, 0 ≤ u → 0 < heckePolyaKernel k u) ∧ (∀ n : ℕ, Tendsto (fun u : ℝ => u ^ (2 * n + 1) * heckePolyaKernel k u) atTop (𝓝 0)) ∧
    MonotoneOn (fun u : ℝ => -deriv (heckePolyaKernel k) u / (u * heckePolyaKernel k u)) (Set.Ioi 0) ∧
    (∀ n : ℕ, let γ := heckePolyaJensenGamma k; 0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n)) := by
  obtain ⟨hchain, hd1_0, _⟩ := hasDerivAt_log_heckePolyaKernel_chain hk h1R_pos; let Φ := heckePolyaKernel k; let Φ' := heckePhiDeriv k; let L : ℝ → ℝ := fun t => Real.log (Φ t)
  have hL2_anti : AntitoneOn (iteratedDeriv 2 L) (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuousOn_of_forall_continuousAt fun u hu => (hchain u (by linarith [Set.mem_Ici.mp hu])).2.2.2.2.1.continuousAt)
    (fun u hu => (hchain u (by linarith [show (0 : ℝ) < u by simpa [interior_Ici] using hu])).2.2.2.2.1.differentiableAt.differentiableWithinAt)
    fun u hu => by rw [(hchain u (by linarith [show (0 : ℝ) < u by simpa [interior_Ici] using hu])).2.2.2.2.1.deriv]; exact hL3 u (le_of_lt (by simpa [interior_Ici] using hu))
  have huL2_le : ∀ u ∈ Set.Ioi (0 : ℝ), u * iteratedDeriv 2 L u ≤ deriv L u := fun u hu => by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv L) (iteratedDeriv 2 L) hu_pos (continuousOn_of_forall_continuousAt fun t ht => (hchain t (by linarith [ht.1])).2.2.2.1.continuousAt) (fun t ht => (hchain t (by linarith [ht.1])).2.2.2.1)
    rw [hd1_0, sub_zero, sub_zero] at hξ_eq; have hmul := mul_le_mul_of_nonneg_left (hξ_eq ▸ hL2_anti hξ_mem.1.le hu_pos.le hξ_mem.2.le) hu_pos.le; rwa [mul_div_cancel₀ _ hu_pos.ne'] at hmul
  have hF_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -deriv L t / t) ((deriv L u - u * iteratedDeriv 2 L u) / u ^ 2) u := fun u hu => by
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'; refine ((hchain u (by linarith [Set.mem_Ioi.mp hu])).2.2.2.1.neg.div (hasDerivAt_id u) hu_ne).congr_deriv ?_; simp only [id_eq, Pi.neg_apply]; field_simp [hu_ne]; ring
  have hmono_L : MonotoneOn (fun t : ℝ => -deriv L t / t) (Set.Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0) (continuousOn_of_forall_continuousAt fun u hu => (hF_deriv u hu).continuousAt)
    (fun u hu => (hF_deriv u (by simpa [interior_Ioi] using hu)).differentiableAt.differentiableWithinAt) fun u hu => by rw [(hF_deriv u (by simpa [interior_Ioi] using hu)).deriv]; exact div_nonneg (by linarith [huL2_le u (by simpa [interior_Ioi] using hu)]) (sq_nonneg u)
  have hmono_Φ' : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0) := fun a ha b hb hab => by
    dsimp only; rw [show -Φ' a / (a * Φ a) = -deriv L a / a by rw [(hchain a (by linarith [Set.mem_Ioi.mp ha])).2.2.1.deriv]; ring, show -Φ' b / (b * Φ b) = -deriv L b / b by rw [(hchain b (by linarith [Set.mem_Ioi.mp hb])).2.2.1.deriv]; ring]; exact hmono_L ha hb hab
  have hmono_d : MonotoneOn (fun u : ℝ => -deriv Φ u / (u * Φ u)) (Set.Ioi 0) := fun a ha b hb hab => by
    dsimp only; rw [(hchain a (by linarith [Set.mem_Ioi.mp ha])).2.1.deriv, (hchain b (by linarith [Set.mem_Ioi.mp hb])).2.1.deriv]; exact hmono_Φ' ha hb hab
  have hpos_nn : ∀ u : ℝ, 0 ≤ u → 0 < Φ u := fun u hu => (hchain u (by linarith)).1; have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u := fun u hu => hpos_nn u (Set.mem_Ioi.mp hu).le
  have hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0 := (hchain 0 (by norm_num)).2.1.continuousAt.continuousWithinAt; have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u := fun u hu => (hchain u (by linarith [Set.mem_Ioi.mp hu])).2.1
  have hT0_dom : ∀ A : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → heckeT0 k u * Real.exp (A * u) ≤ M * Real.exp (-u) := fun A => by
    obtain ⟨M, _, hMbd⟩ := double_exp_dom_exp Real.pi_pos (A + (4 * k + 1 : ℝ)); refine ⟨4 * M, by positivity, fun u hu => ?_⟩; unfold heckeT0 polyaXVar
    rw [show 4 * Real.exp ((4 * k + 1 : ℝ) * u) * Real.exp (-(Real.pi * Real.exp (2 * u))) * Real.exp (A * u) = 4 * Real.exp ((A + (4 * k + 1 : ℝ)) * u - Real.pi * Real.exp (2 * u)) by rw [mul_assoc 4, mul_assoc 4, ← Real.exp_add, ← Real.exp_add]; congr 2; ring, mul_assoc]; exact mul_le_mul_of_nonneg_left (hMbd u hu) (by norm_num)
  have hint_e : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) := by simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hpow_exp : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u → u ^ m ≤ (Nat.factorial m : ℝ) * Real.exp u := fun m {u} hu => ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp (Real.pow_div_factorial_le_exp u hu m)).trans_eq (mul_comm _ _)
  have hpow_phi_bd : ∀ m : ℕ, ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → u ^ m * Φ u ≤ C * Real.exp (-u) := fun m => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 1; refine ⟨(1 + B) * (Nat.factorial m : ℝ) * M, fun u hu => ?_⟩
    have hT0_nn : 0 ≤ heckeT0 k u := by unfold heckeT0; positivity
    have hphi_le : Φ u ≤ (1 + B) * heckeT0 k u := by dsimp only [Φ]; rw [heckePolyaKernel_eq_T0_mul]; nlinarith [(abs_le.mp (hR_bd u hu).1).2]
    calc u ^ m * Φ u ≤ ((Nat.factorial m : ℝ) * Real.exp u) * ((1 + B) * heckeT0 k u) := mul_le_mul (hpow_exp m hu) hphi_le (hpos_nn u hu).le (by positivity)
      _ ≤ (1 + B) * (Nat.factorial m : ℝ) * (M * Real.exp (-u)) := by rw [show ((Nat.factorial m : ℝ) * Real.exp u) * ((1 + B) * heckeT0 k u) = (1 + B) * (Nat.factorial m : ℝ) * (heckeT0 k u * Real.exp (1 * u)) by rw [one_mul]; ring]; exact mul_le_mul_of_nonneg_left (hMbd u hu) (by positivity)
      _ = _ := by ring
  have hint_mom : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0) := fun n => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * n)
    exact (hint_e.const_mul C).mono' (((continuous_pow (2 * n)).continuousOn.mul (continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt)).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le)]; exact hCbd u (Set.mem_Ioi.mp hu).le)
  have hint_der : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n + 1) * Φ' u) (Set.Ioi 0) := fun n => by
    obtain ⟨M, _, hMbd⟩ := hT0_dom 3; let K : ℝ := (4 * k + 1 + 8) * (1 + B) + B
    have hcont_der : ContinuousOn Φ' (Set.Ioi 0) := by
      dsimp only [Φ']; unfold heckePhiDeriv heckeT0 polyaXVar
      exact (by fun_prop : ContinuousOn (fun u : ℝ => 4 * Real.exp ((4 * k + 1 : ℝ) * u) * Real.exp (-(Real.pi * Real.exp (2 * u)))) (Set.Ioi 0)).mul
        (((by fun_prop : ContinuousOn (fun u : ℝ => (4 * k + 1 : ℝ) - 2 * (Real.pi * Real.exp (2 * u))) (Set.Ioi 0)).mul
          (continuousOn_const.add (continuousOn_of_forall_continuousAt fun u hu => (heckeRSeries_hasDerivAt k (by linarith [Set.mem_Ioi.mp hu])).1.continuousAt))).add
          (continuousOn_of_forall_continuousAt fun u hu => (heckeRSeries_hasDerivAt k (by linarith [Set.mem_Ioi.mp hu])).2.1.continuousAt))
    refine (hint_e.const_mul (K * (Nat.factorial (2 * n + 1) : ℝ) * M)).mono' (((continuous_pow (2 * n + 1)).continuousOn.mul hcont_der).aestronglyMeasurable measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    have hder_le : |Φ' u| ≤ K * heckeT0 k u * Real.exp (2 * u) := by
      dsimp only [Φ', K]; unfold heckePhiDeriv; have hT0_nn : 0 ≤ heckeT0 k u := by unfold heckeT0; positivity
      have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith); have hx_le : polyaXVar u ≤ 4 * Real.exp (2 * u) := by unfold polyaXVar; nlinarith [Real.pi_lt_four, Real.exp_pos (2 * u)]
      have h1 : |(4 * k + 1 : ℝ) - 2 * polyaXVar u| ≤ (4 * k + 1 + 8) * Real.exp (2 * u) := by rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ polyaXVar u by unfold polyaXVar; positivity]
      have h2 : |1 + heckeRSeries k 0 u| ≤ 1 + B := by rw [abs_le]; constructor <;> linarith [(abs_le.mp (hR_bd u hu0).1).1, (abs_le.mp (hR_bd u hu0).1).2]
      have hbr : |((4 * k + 1 : ℝ) - 2 * polyaXVar u) * (1 + heckeRSeries k 0 u) + heckeRSeries k 1 u| ≤ K * Real.exp (2 * u) := (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg ((4 * k + 1 : ℝ) - 2 * polyaXVar u), (hR_bd u hu0).2])
      rw [abs_mul, abs_of_nonneg hT0_nn]; nlinarith
    have he3 : Real.exp u * Real.exp (2 * u) = Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 _)]
    calc u ^ (2 * n + 1) * |Φ' u| ≤ ((Nat.factorial (2 * n + 1) : ℝ) * Real.exp u) * (K * heckeT0 k u * Real.exp (2 * u)) := mul_le_mul (hpow_exp (2 * n + 1) hu0) hder_le (abs_nonneg _) (by positivity)
      _ = K * (Nat.factorial (2 * n + 1) : ℝ) * (heckeT0 k u * Real.exp (3 * u)) := by linear_combination K * (Nat.factorial (2 * n + 1) : ℝ) * heckeT0 k u * he3
      _ ≤ K * (Nat.factorial (2 * n + 1) : ℝ) * (M * Real.exp (-u)) := mul_le_mul_of_nonneg_left (hMbd u hu0) (by dsimp only [K]; positivity)
      _ = _ := by ring
  have htend : ∀ n : ℕ, Tendsto (fun u : ℝ => u ^ (2 * n + 1) * Φ u) atTop (𝓝 0) := fun n => by
    obtain ⟨C, hCbd⟩ := hpow_phi_bd (2 * n + 1); exact squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu _) (hpos_nn u hu).le) ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hCbd u hu) (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C)
  exact ⟨hpos_nn, htend, hmono_d, fun n => turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone hpos hcont0 hderiv hint_mom hint_der htend hmono_Φ' n⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims
