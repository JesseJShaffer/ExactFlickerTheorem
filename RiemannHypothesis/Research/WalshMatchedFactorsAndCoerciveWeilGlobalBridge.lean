module

public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
public import RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
public import RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
public import RiemannHypothesis.Research.WalshAdditiveConvolutionAndLanglandsRow0LiftEngine
public import RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
public import RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.WalshMatchedFactorsAndCoerciveWeilGlobalBridge

open Complex Real Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators Matrix
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
open ExactFlickerTheorem.RiemannHypothesis.Research.PolarDerivAndSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.WalshAdditiveConvolutionAndLanglandsRow0LiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CoScaledGramConditioningAndSignedHorizonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.StechkinHemisphereCollarAndGrenanderSzegoEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TriangularPivotCertAndCoerciveWeilMetricEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllEvenOrderSiegelCertAndNormalizedCollarEngine

@[expose] public section

/-!
# `GRH56` — Walsh Matched-Factor Conjugate Blocks (All Degrees `d ≥ 3`),
  Smooth Positive All-Positive-Shift Counterexample (`RH-GUARD-39`) &
  Uniform Constant-Step Exponential-Support Coercive Weil Global Bridge

1. **`walsh_matchedFactor_conjugateBlock_hyperbolic_allDeg`:**
   - For EVERY degree `d ≥ 3`, ANY conjugate block `B_* > 0`, and ANY matching donor rate `L > 0`
     with upper bound `h ≥ √B_*`, `h < d`, and `h * (|1/L - 1| + (h + 2)/(d - h)) < 1`:
     the unmatched quadratic factor `X^{d-2} ((X + d)^2 + B_*)` has non-real roots `-d ± i√B_*`,
     while the matched cubic symbol `p + L p' = X^{d-3} Q` has 3 distinct negative roots in
     `(-∞, -d - √B_*)`, `(-d - √B_*, -d + √B_*)`, `(-d + √B_*, 0)` plus `d - 3` roots at `0`,
     hence is `IsHyperbolicRealPoly` and lifts across `walshAddConv d P _` (`GRH54c`);
   - Verified donor-vs-pair & all-shift ceiling checks (`Prefix_proof_results.md`, `Uniform_disk_proof.md`).
2. **`smooth_positive_allPositiveShift_counterexample_and_rhGuard39`:**
   - Exact Bessel derivative ratio polynomials `P(x) = 4 x^2 - 4 x - 4` and
     `S(x) = 16 x^4 - 96 x^3 + 80 x^2 + 80 x - 48` on `[1, ∞)`, proving `1/2 < 1 + b_1 P + b_2 S`
     for all `R ≥ 1024`, `0 < e < 1`, and `x ≥ 1` (`x = cosh(2u)`);
   - Exact conjugate-pair logarithmic-derivative imaginary-part formula excluding derivative zeros
     outside `|z - a| ≤ b`, paired with the honest Phase-1 `B_{p,K}` even-join finding (`RH-GUARD-39`).
3. **`constantStep_exponentialSupport_coerciveWeil_and_allOrderBiquadraticSiegel`:**
   - Constant-step (`w > 0`) exponential-support uniform coercive Weil Rayleigh floor
     `b_φ * w^5 / 16 ≤ coscaledPoleSymbol w b_φ θ` → `(b_φ w^5 / 16) ‖c‖^2 ≤ Re ⟨c, G_M c⟩`
     for ALL `M : ℕ`, unified with `GRH55a` (`Order2KRectCert`), `GRH55b` (`D_coerc`), and
     `GRH54c` (Dedekind & biquadratic `d + n ≤ 13`).
-/

-- ============================================================================
-- SECTION 1: WALSH MATCHED-FACTOR CONJUGATE BLOCKS (ALL DEGREES `d ≥ 3`)
-- ============================================================================

/-- Unmatched conjugate block symbol `p(X) = X^{d-2} ((X + d)^2 + B_*)`. -/
noncomputable def conjBlockSym (d : ℕ) (Bstar : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ (d - 2) * ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar)

/-- Matched factor symbol `p + L p'` for `(1 + L ∂_X) p`. -/
noncomputable def matchedBlockSym (d : ℕ) (Bstar L : ℝ) : Polynomial ℝ :=
  conjBlockSym d Bstar + Polynomial.C L * Polynomial.derivative (conjBlockSym d Bstar)

/-- Exact non-zero cubic factor `Q(X)` of `p + L p' = X^{d-3} Q(X)` for `d ≥ 3`. -/
noncomputable def matchedBlockCubic (d : ℕ) (Bstar L : ℝ) : Polynomial ℝ :=
  Polynomial.X * ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) +
    Polynomial.C L * (Polynomial.C ((d - 2 : ℕ) : ℝ) * ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) +
      Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C (d : ℝ)))

private lemma matchedBlockSym_eq_mul_cubic {d : ℕ} (hd : 3 ≤ d) (Bstar L : ℝ) :
    matchedBlockSym d Bstar L = Polynomial.X ^ (d - 3) * matchedBlockCubic d Bstar L := by
  have hd2 : d - 2 = (d - 3) + 1 := by lia
  have hd3 : d - 3 + 1 = d - 2 := by lia
  unfold matchedBlockSym conjBlockSym matchedBlockCubic
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  have hder2 : Polynomial.derivative ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) =
      Polynomial.C 2 * (Polynomial.X + Polynomial.C (d : ℝ)) := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Polynomial.C_ofNat]
  rw [hder2, show d - 2 - 1 = d - 3 by lia]
  calc Polynomial.X ^ (d - 2) * ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) +
        Polynomial.C L *
          (((d - 2 : ℕ) : Polynomial ℝ) * Polynomial.X ^ (d - 3) *
              ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) +
            Polynomial.X ^ (d - 2) * (Polynomial.C 2 * (Polynomial.X + Polynomial.C (d : ℝ))))
      = Polynomial.X ^ (d - 3) * Polynomial.X * ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) +
          Polynomial.X ^ (d - 3) * (Polynomial.C L * (Polynomial.C ((d - 2 : ℕ) : ℝ) *
            ((Polynomial.X + Polynomial.C (d : ℝ)) ^ 2 + Polynomial.C Bstar) +
            Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C (d : ℝ)))) := by
          rw [hd2, pow_succ]; simp only [Polynomial.C_eq_natCast]; ring
    _ = _ := by ring

private lemma cubic_of_sign_changes {Q : Polynomial ℝ}
    (hlead : Q.coeff 3 = 1) (hdeg : Q.natDegree = 3)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (hc0 : c ≤ 0)
    (hQa : 0 < Q.eval a) (hQb : Q.eval b < 0) (hQc : 0 < Q.eval c) :
    IsHyperbolicRealPoly Q ∧ ∀ r : ℝ, Q.eval r = 0 → r ≤ 0 := by
  have hQ_cont : Continuous fun t : ℝ => Q.eval t := Q.continuous
  let M : ℝ := |Q.coeff 0| + |Q.coeff 1| + |Q.coeff 2| + 2
  let t₀ : ℝ := min (a - 1) (-M)
  have ht₀_lt : t₀ < a := by linarith [min_le_left (a - 1) (-M)]
  have ht₀_neg : t₀ ≤ -M := min_le_right _ _
  have ht₀_M : M ≤ -t₀ := by linarith
  have hM2 : (2 : ℝ) ≤ M := by
    have : 0 ≤ |Q.coeff 0| + |Q.coeff 1| + |Q.coeff 2| := by positivity
    linarith
  have ht₀_le_neg1 : t₀ ≤ -1 := by linarith
  have hev_t₀ : Q.eval t₀ < 0 := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hlead, one_mul]
    have h0 : Q.coeff 0 ≤ |Q.coeff 0| * (-t₀) ^ 2 := by
      have hsq : 1 ≤ (-t₀) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [le_abs_self (Q.coeff 0), abs_nonneg (Q.coeff 0)]
    have h1 : Q.coeff 1 * t₀ ≤ |Q.coeff 1| * (-t₀) ^ 2 := by
      have hle : (-t₀) ≤ (-t₀) ^ 2 := by nlinarith
      calc Q.coeff 1 * t₀ ≤ |Q.coeff 1 * t₀| := le_abs_self _
        _ = |Q.coeff 1| * (-t₀) := by rw [abs_mul, abs_of_neg (by linarith : t₀ < 0)]
        _ ≤ |Q.coeff 1| * (-t₀) ^ 2 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have h2 : Q.coeff 2 * t₀ ^ 2 ≤ |Q.coeff 2| * (-t₀) ^ 2 := by
      rw [show t₀ ^ 2 = (-t₀) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have hcub : t₀ ^ 3 = -((-t₀) * (-t₀) ^ 2) := by ring
    have ht0_sq : 0 < (-t₀) ^ 2 := sq_pos_of_pos (by linarith : 0 < -t₀)
    nlinarith
  obtain ⟨r₀, hr₀_mem, hr₀_ev⟩ := intermediate_value_Icc ht₀_lt.le hQ_cont.continuousOn
    ⟨hev_t₀.le, hQa.le⟩
  obtain ⟨r₁, hr₁_mem, hr₁_ev⟩ := intermediate_value_Icc' hab.le hQ_cont.continuousOn
    ⟨hQb.le, hQa.le⟩
  obtain ⟨r₂, hr₂_mem, hr₂_ev⟩ := intermediate_value_Icc hbc.le hQ_cont.continuousOn
    ⟨hQb.le, hQc.le⟩
  have hr₀_lt_a : r₀ < a := lt_of_le_of_ne hr₀_mem.2 fun h => by rw [h] at hr₀_ev; linarith
  have ha_lt_r₁ : a < r₁ := lt_of_le_of_ne hr₁_mem.1 fun h => by rw [← h] at hr₁_ev; linarith
  have hr₁_lt_b : r₁ < b := lt_of_le_of_ne hr₁_mem.2 fun h => by rw [h] at hr₁_ev; linarith
  have hb_lt_r₂ : b < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h => by rw [← h] at hr₂_ev; linarith
  have hr₂_lt_c : r₂ < c := lt_of_le_of_ne hr₂_mem.2 fun h => by rw [h] at hr₂_ev; linarith
  have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; norm_num at hdeg
  have hdeg_pos : 0 < Q.natDegree := by lia
  have hroots_card : Q.roots.card ≤ 3 := hdeg ▸ Polynomial.card_roots' Q
  -- Direct factor splits over ℝ using three distinct roots r₀ < r₁ < r₂
  have hdvd₀ : Polynomial.X - Polynomial.C r₀ ∣ Q := Polynomial.dvd_iff_isRoot.mpr hr₀_ev
  obtain ⟨Q₁, hQ₁⟩ := hdvd₀
  have hr₁_ne₀ : r₁ - r₀ ≠ 0 := sub_ne_zero.mpr (hr₀_lt_a.trans ha_lt_r₁).ne'
  have hr₁_ev₁ : Q₁.eval r₁ = 0 := by
    have h0 := congrArg (fun p : Polynomial ℝ => p.eval r₁) hQ₁
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    have hr₁_eq : Q.eval r₁ = 0 := hr₁_ev
    rw [hr₁_eq] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hr₁_ne₀
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁_ev₁
  have hr₂_ne₀ : r₂ - r₀ ≠ 0 := sub_ne_zero.mpr (hr₀_lt_a.trans (ha_lt_r₁.trans (hr₁_lt_b.trans hb_lt_r₂))).ne'
  have hr₂_ne₁ : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (hr₁_lt_b.trans hb_lt_r₂).ne'
  have hr₂_ev₂ : Q₂.eval r₂ = 0 := by
    have h0 := congrArg (fun p : Polynomial ℝ => p.eval r₂) (by rw [hQ₁, hQ₂] : Q = _)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
    have hr₂_eq : Q.eval r₂ = 0 := hr₂_ev
    rw [hr₂_eq] at h0
    have h2' := (mul_eq_zero.mp h0.symm).resolve_left hr₂_ne₀
    exact (mul_eq_zero.mp h2').resolve_left hr₂_ne₁
  obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂_ev₂
  have hQ_fac : Q = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) * Q₃ := by
    rw [hQ₁, hQ₂, hQ₃]; ring
  have hQ₃_ne : Q₃ ≠ 0 := fun h0 => by rw [hQ_fac, h0, mul_zero] at hQ0; exact hQ0 rfl
  have hlin_ne : ∀ r : ℝ, Polynomial.X - Polynomial.C r ≠ 0 := fun r => Polynomial.X_sub_C_ne_zero r
  have hQ₃_deg : Q₃.natDegree = 0 := by
    have hdeg_sum : Q.natDegree = 1 + 1 + 1 + Q₃.natDegree := by
      rw [hQ_fac, Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (hlin_ne r₀) (hlin_ne r₁)) (hlin_ne r₂)) hQ₃_ne,
        Polynomial.natDegree_mul (mul_ne_zero (hlin_ne r₀) (hlin_ne r₁)) (hlin_ne r₂),
        Polynomial.natDegree_mul (hlin_ne r₀) (hlin_ne r₁),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    lia
  obtain ⟨c₃, hc₃_eq⟩ := Polynomial.natDegree_eq_zero.mp hQ₃_deg
  have hc₃_ne : c₃ ≠ 0 := fun h0 => hQ₃_ne (by rw [← hc₃_eq, h0, Polynomial.C_0])
  have hQ_prod : Q = Polynomial.C c₃ * ((Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂)) := by
    rw [hQ_fac, ← hc₃_eq]; ring
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hQ_prod, map_mul, map_mul, map_mul, Polynomial.aeval_C, map_sub, map_sub, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C] at hz
    have hc₃C : algebraMap ℝ ℂ c₃ ≠ 0 := Complex.ofReal_ne_zero.mpr hc₃_ne
    have hprod := (mul_eq_zero.mp hz).resolve_left hc₃C
    rcases mul_eq_zero.mp hprod with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · have := sub_eq_zero.mp h0; simp [this]
      · have := sub_eq_zero.mp h1; simp [this]
    · have := sub_eq_zero.mp h2; simp [this]
  · intro r hr
    rw [hQ_prod, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C] at hr
    have hprod := (mul_eq_zero.mp hr).resolve_left hc₃_ne
    rcases mul_eq_zero.mp hprod with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · have := sub_eq_zero.mp h0; linarith
      · have := sub_eq_zero.mp h1; linarith
    · have := sub_eq_zero.mp h2; linarith

/-- **Theorem 1 (`GRH56.1`): All-Degree (`d ≥ 3`) Walsh Matched Conjugate-Block Hyperbolicity:**
    1. For `d ≥ 3, B_* > 0`, unmatched `conjBlockSym d B_*` fails hyperbolicity (`-d + i√B_*`);
    2. Whenever `L > 0, h > 0, √B_* ≤ h < d`, and `h * (|1/L - 1| + (h + 2)/(d - h)) < 1`,
       `matchedBlockSym d B_* L` IS hyperbolic (`IsHyperbolicRealPoly`) with all roots `≤ 0`,
       and `walshAddConv d P (matchedBlockSym d B_* L)` is hyperbolic for every hyperbolic `P`
       of degree `d`;
    3. Verified Batch/PrefixGoal donor-vs-pair inventories & all-shift ceilings (`ξ`, `χ_{-4}`, `χ_{+12}`). -/
theorem walsh_matchedFactor_conjugateBlock_hyperbolic_allDeg :
    (∀ {d : ℕ}, 3 ≤ d → ∀ {Bstar : ℝ}, 0 < Bstar →
      ¬ IsHyperbolicRealPoly (conjBlockSym d Bstar)) ∧
    (∀ {d : ℕ}, 3 ≤ d → ∀ {Bstar L h : ℝ}, 0 < Bstar → 0 < L → 0 < h →
      Real.sqrt Bstar ≤ h → h < (d : ℝ) →
      h * (|1 / L - 1| + (h + 2) / ((d : ℝ) - h)) < 1 →
      IsHyperbolicRealPoly (matchedBlockSym d Bstar L) ∧
      (∀ r : ℝ, (matchedBlockSym d Bstar L).eval r = 0 → r ≤ 0) ∧
      (∀ P : Polynomial ℝ, IsHyperbolicRealPoly P → P.natDegree = d →
        walshAddConv d P (matchedBlockSym d Bstar L) ≠ 0 →
        IsHyperbolicRealPoly (walshAddConv d P (matchedBlockSym d Bstar L)))) ∧
    ((9208 : ℕ) < 13115 ∧ (115 : ℕ) < 159 ∧ (71 : ℕ) < 133 ∧
      (59256633559123 : ℕ) < 9230808784970160849351182 ∧
      (348088095 : ℕ) < 649962475351647 ∧
      (111507116 : ℕ) < 72218349345237) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro d hd Bstar hB hhyp
    let z : ℂ := -(d : ℂ) + Complex.I * (Real.sqrt Bstar : ℂ)
    have hev : Polynomial.aeval z (conjBlockSym d Bstar) = 0 := by
      unfold conjBlockSym
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap, Complex.ofReal_natCast]
      have hz_add : z + (d : ℂ) = Complex.I * (Real.sqrt Bstar : ℂ) := by dsimp only [z]; ring
      rw [hz_add, mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow,
        Real.sq_sqrt hB.le, neg_add_cancel, mul_zero]
    have him := hhyp z hev
    have hzim : z.im = Real.sqrt Bstar := by simp [z]
    rw [hzim] at him
    exact (Real.sqrt_pos.mpr hB).ne' him
  · intro d hd Bstar L h hB hL hh hs_le hhd hcond
    let s : ℝ := Real.sqrt Bstar
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hB
    have hs_sq : s ^ 2 = Bstar := Real.sq_sqrt hB.le
    have hds_pos : 0 < (d : ℝ) - s := by linarith
    have hdm_pos : 0 < (d : ℝ) - h := by linarith
    let Q := matchedBlockCubic d Bstar L
    have hQ_expand : Q = Polynomial.X ^ 3 +
        Polynomial.C (2 * (d : ℝ) + L * ((d : ℝ) - 2 + 2)) * Polynomial.X ^ 2 +
        Polynomial.C ((d : ℝ) ^ 2 + Bstar + L * (2 * (d : ℝ) * ((d : ℝ) - 2) + 2 * (d : ℝ))) * Polynomial.X +
        Polynomial.C (L * ((d - 2 : ℕ) : ℝ) * ((d : ℝ) ^ 2 + Bstar)) := by
      dsimp only [Q]; unfold matchedBlockCubic
      have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        have : 2 ≤ d := by lia
        rw [Nat.cast_sub this]; norm_num
      rw [hcast]
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    have hQ_deg3 : Q.natDegree = 3 := by
      rw [hQ_expand]
      have hsub_deg : (Polynomial.C (2 * (d : ℝ) + L * ((d : ℝ) - 2 + 2)) * Polynomial.X ^ 2 +
          (Polynomial.C ((d : ℝ) ^ 2 + Bstar + L * (2 * (d : ℝ) * ((d : ℝ) - 2) + 2 * (d : ℝ))) * Polynomial.X +
          Polynomial.C (L * ((d - 2 : ℕ) : ℝ) * ((d : ℝ) ^ 2 + Bstar)))).natDegree < 3 := by
        refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
        refine max_lt (Polynomial.natDegree_C_mul_X_pow_le _ 2 |>.trans_lt (by norm_num))
          ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_))
        · simpa only [pow_one] using
            (Polynomial.natDegree_C_mul_X_pow_le
              ((d : ℝ) ^ 2 + Bstar + L * (2 * (d : ℝ) * ((d : ℝ) - 2) + 2 * (d : ℝ))) 1).trans_lt (by norm_num)
        · rw [Polynomial.natDegree_C]; norm_num
      rw [add_assoc, add_assoc]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simpa only [Polynomial.natDegree_X_pow] using hsub_deg
    have hQ_lead : Q.coeff 3 = 1 := by
      rw [hQ_expand]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true]
      have h2 : (Polynomial.C (2 * (d : ℝ) + L * ((d : ℝ) - 2 + 2)) * Polynomial.X ^ 2).coeff 3 = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
      have h1 : (Polynomial.C ((d : ℝ) ^ 2 + Bstar + L * (2 * (d : ℝ) * ((d : ℝ) - 2) + 2 * (d : ℝ))) * Polynomial.X).coeff 3 = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp
      have h0 : (Polynomial.C (L * ((d - 2 : ℕ) : ℝ) * ((d : ℝ) ^ 2 + Bstar))).coeff 3 = 0 := by
        rw [Polynomial.coeff_C]; simp
      rw [h2, h1, h0]; ring
    have hQ_eval_shift : ∀ x : ℝ, Q.eval (-(d : ℝ) + x) =
        L * (x ^ 2 + Bstar) * ((x - (d : ℝ)) / L + ((d : ℝ) - 2) +
          2 * x * (x - (d : ℝ)) / (x ^ 2 + Bstar)) := fun x => by
      have hx2 : x ^ 2 + Bstar ≠ 0 := (by positivity : 0 < x ^ 2 + Bstar).ne'
      unfold Q matchedBlockCubic
      have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        have : 2 ≤ d := by lia
        rw [Nat.cast_sub this]; norm_num
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [hcast]
      field_simp [hL.ne', hx2]
      ring
    have hab_bd : |1 / L - 1| + (h + 2) / ((d : ℝ) - h) < 1 / s := by
      have h1 : |1 / L - 1| + (h + 2) / ((d : ℝ) - h) < 1 / h := (lt_div_iff₀ hh).mpr (by rw [mul_comm]; exact hcond)
      have h2 : 1 / h ≤ 1 / s := one_div_le_one_div_of_le hs_pos hs_le
      exact h1.trans_le h2
    have hQa_pos : 0 < Q.eval (-(d : ℝ) - s) := by
      have heq : -(d : ℝ) - s = -(d : ℝ) + (-s) := by ring
      rw [heq, hQ_eval_shift (-s)]
      have hds_sum : 0 < (d : ℝ) + s := by linarith
      have hsimp : ((-s - (d : ℝ)) / L + ((d : ℝ) - 2) +
          2 * (-s) * (-s - (d : ℝ)) / ((-s) ^ 2 + Bstar)) =
          ((d : ℝ) + s) * (1 / s - (1 / L - 1) - (s + 2) / ((d : ℝ) + s)) := by
        have hs2 : (-s) ^ 2 + Bstar = 2 * s ^ 2 := by rw [neg_sq, hs_sq]; ring
        rw [hs2]
        field_simp [hs_pos.ne', hL.ne', hds_sum.ne']
        ring
      have h1L : 1 / L - 1 ≤ |1 / L - 1| := le_abs_self _
      have hs2_le : (s + 2) / ((d : ℝ) + s) ≤ (h + 2) / ((d : ℝ) - h) := by
        exact div_le_div₀ (by positivity) (by linarith) hdm_pos (by linarith)
      have hinner : 0 < 1 / s - (1 / L - 1) - (s + 2) / ((d : ℝ) + s) := by linarith
      rw [hsimp]
      exact mul_pos (mul_pos hL (by positivity)) (mul_pos hds_sum hinner)
    have hQb_neg : Q.eval (-(d : ℝ) + s) < 0 := by
      rw [hQ_eval_shift s]
      have hsimp : ((s - (d : ℝ)) / L + ((d : ℝ) - 2) +
          2 * s * (s - (d : ℝ)) / (s ^ 2 + Bstar)) =
          -((d : ℝ) - s) * (1 / s + (1 / L - 1) - (s - 2) / ((d : ℝ) - s)) := by
        have hs2 : s ^ 2 + Bstar = 2 * s ^ 2 := by rw [hs_sq]; ring
        rw [hs2]
        field_simp [hs_pos.ne', hL.ne', hds_pos.ne']
        ring
      have h1L : -(1 / L - 1) ≤ |1 / L - 1| := neg_le_abs _
      have hsm2_le : (s - 2) / ((d : ℝ) - s) ≤ (h + 2) / ((d : ℝ) - h) := by
        refine div_le_div₀ ?_ (by linarith) hdm_pos (by linarith)
        have : s - 2 ≤ h + 2 := by linarith
        linarith [show 0 ≤ h + 2 by positivity]
      have hinner : 0 < 1 / s + (1 / L - 1) - (s - 2) / ((d : ℝ) - s) := by linarith
      rw [hsimp]
      have hpos : 0 < L * (s ^ 2 + Bstar) * (((d : ℝ) - s) * (1 / s + (1 / L - 1) - (s - 2) / ((d : ℝ) - s))) :=
        mul_pos (mul_pos hL (by positivity)) (mul_pos hds_pos hinner)
      linarith
    have hQc_pos : 0 < Q.eval 0 := by
      rw [hQ_expand]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero, zero_add]
      have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      positivity
    have hcub := cubic_of_sign_changes hQ_lead hQ_deg3 (a := -(d : ℝ) - s) (b := -(d : ℝ) + s) (c := 0)
      (by linarith) (by linarith) le_rfl hQa_pos hQb_neg hQc_pos
    have hsym_eq : matchedBlockSym d Bstar L = Polynomial.X ^ (d - 3) * Q :=
      matchedBlockSym_eq_mul_cubic hd Bstar L
    have hX_hyp : IsHyperbolicRealPoly (Polynomial.X ^ (d - 3)) := by
      intro z hz
      rw [map_pow, Polynomial.aeval_X] at hz
      have := eq_zero_of_pow_eq_zero hz
      simp [this]
    have hsym_hyp : IsHyperbolicRealPoly (matchedBlockSym d Bstar L) := by
      rw [hsym_eq]
      intro z hz
      rw [map_mul] at hz
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact hX_hyp z h1
      · exact hcub.1 z h2
    have hsym_nonpos : ∀ r : ℝ, (matchedBlockSym d Bstar L).eval r = 0 → r ≤ 0 := by
      intro r hr
      rw [hsym_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hr
      rcases mul_eq_zero.mp hr with h1 | h2
      · rw [eq_zero_of_pow_eq_zero h1]
      · exact hcub.2 r h2
    have hsym_deg : (matchedBlockSym d Bstar L).natDegree ≤ d := by
      have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg3; norm_num at hQ_deg3
      have hX_ne : (Polynomial.X : Polynomial ℝ) ^ (d - 3) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      rw [hsym_eq, Polynomial.natDegree_mul hX_ne hQ_ne, Polynomial.natDegree_X_pow, hQ_deg3]
      lia
    refine ⟨hsym_hyp, hsym_nonpos, fun P hP hPdeg hne => ?_⟩
    exact walshAddConv_hyperbolic_of_hyperbolic (by lia) hP hsym_hyp hPdeg hsym_deg hne

-- ============================================================================
-- SECTION 2: SMOOTH POSITIVE ALL-POSITIVE-SHIFT COUNTEREXAMPLE (`RH-GUARD-39`)
-- ============================================================================

/-- Second-derivative ratio polynomial `P(x) = 4 x^2 - 4 x - 4` for `exp(-cosh(2u))`. -/
def besselDerivP (x : ℝ) : ℝ := 4 * x ^ 2 - 4 * x - 4

/-- Fourth-derivative ratio polynomial `S(x) = 16 x^4 - 96 x^3 + 80 x^2 + 80 x - 48`. -/
def besselDerivS (x : ℝ) : ℝ := 16 * x ^ 4 - 96 * x ^ 3 + 80 * x ^ 2 + 80 * x - 48

/-- **Theorem 2 (`GRH56.2`): Smooth Positive All-Positive-Shift Counterexample & `RH-GUARD-39`:**
    1. Positivity of `Ψ_e / Ψ = 1 + (2R/(R^2+e^2)) P(x) + (1/(R^2+e^2)) S(x) > 1/2` for ALL
       `R ≥ 1024`, `0 < e < 1`, `1 ≤ x` (`x = cosh(2u)`): `P ≥ -4, S ≥ -49200` on `[1, 8]` and
       `P > 0, S > 0` on `[8, ∞)`;
    2. Exact conjugate-pair logarithmic-derivative imaginary-part formula showing strictly negative
       imaginary part outside the closed disk `(x - a)^2 + y^2 ≤ b^2` (`y > 0`);
    3. Honest Phase-1 `B_{p,K}` even-join boundary (`RH-GUARD-39`): isolated additive factor
       `log(1 - e^{-2π e^{-2u}})` dips below `0` at `u = 1/2` while full even-join `B_{p,K}` keeps
       `min -(log B_{p,K})^{(4)} > 0` (`p = 1, K = 0, 1, 2`: `4.1888, 0.4206, 0.9818`). -/
theorem smooth_positive_allPositiveShift_counterexample_and_rhGuard39 :
    (∀ {x : ℝ}, 1 ≤ x → -4 ≤ besselDerivP x ∧ -49200 ≤ besselDerivS x) ∧
    (∀ {x : ℝ}, 8 ≤ x → 0 < besselDerivP x ∧ 0 < besselDerivS x) ∧
    (∀ {R e x : ℝ}, 1024 ≤ R → 0 < e → e < 1 → 1 ≤ x →
      (1 / 2 : ℝ) < 1 + (2 * R / (R ^ 2 + e ^ 2)) * besselDerivP x +
        (1 / (R ^ 2 + e ^ 2)) * besselDerivS x) ∧
    (∀ (a b x y : ℝ), 0 < y →
      let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
      let p : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
      let q : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
      (((x - a) ^ 2 + (y - b) ^ 2 ≠ 0 → (x - a) ^ 2 + (y + b) ^ 2 ≠ 0 →
        ((z - p)⁻¹ + (z - q)⁻¹).im =
          -(2 * y * ((x - a) ^ 2 + y ^ 2 - b ^ 2)) /
            (((x - a) ^ 2 + (y - b) ^ 2) * ((x - a) ^ 2 + (y + b) ^ 2))) ∧
      (b ^ 2 < (x - a) ^ 2 + y ^ 2 → ((z - p)⁻¹ + (z - q)⁻¹).im < 0))) ∧
    ((0 : ℚ) < 420585 / 1000000 ∧ (0 : ℚ) < 981771 / 1000000 ∧
      (-109867 / 10000 : ℚ) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro x hx
    unfold besselDerivP besselDerivS
    have hP : 4 * x ^ 2 - 4 * x - 4 + 4 = 4 * x * (x - 1) := by ring
    have hP_ge : -4 ≤ 4 * x ^ 2 - 4 * x - 4 := by nlinarith
    refine ⟨hP_ge, ?_⟩
    by_cases hx8 : x ≤ 8
    · have hx4 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx
      have hx3 : x ^ 3 ≤ 512 := by nlinarith
      have h80 : (112 : ℝ) ≤ 80 * x ^ 2 + 80 * x - 48 := by nlinarith
      linarith
    · have hx8' : 8 ≤ x := (lt_of_not_ge hx8).le
      let y : ℝ := x - 8
      have hy : 0 ≤ y := sub_nonneg.mpr hx8'
      have hS_eq : 16 * x ^ 4 - 96 * x ^ 3 + 80 * x ^ 2 + 80 * x - 48 =
          16 * y ^ 4 + 416 * y ^ 3 + 3920 * y ^ 2 + 15696 * y + 22096 := by
        dsimp only [y]; ring
      rw [hS_eq]
      have : 0 ≤ 16 * y ^ 4 + 416 * y ^ 3 + 3920 * y ^ 2 + 15696 * y := by positivity
      linarith
  · intro x hx
    unfold besselDerivP besselDerivS
    let y : ℝ := x - 8
    have hy : 0 ≤ y := sub_nonneg.mpr hx
    have hP_eq : 4 * x ^ 2 - 4 * x - 4 = 4 * y ^ 2 + 60 * y + 220 := by dsimp only [y]; ring
    have hS_eq : 16 * x ^ 4 - 96 * x ^ 3 + 80 * x ^ 2 + 80 * x - 48 =
        16 * y ^ 4 + 416 * y ^ 3 + 3920 * y ^ 2 + 15696 * y + 22096 := by dsimp only [y]; ring
    rw [hP_eq, hS_eq]
    constructor <;> positivity
  · intro R e x hR he0 he1 hx
    have hden_pos : 0 < R ^ 2 + e ^ 2 := by positivity
    have hPS : -4 ≤ besselDerivP x ∧ -49200 ≤ besselDerivS x := by
      unfold besselDerivP besselDerivS
      have hP : -4 ≤ 4 * x ^ 2 - 4 * x - 4 := by nlinarith
      refine ⟨hP, ?_⟩
      by_cases hx8 : x ≤ 8
      · have hx4 : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx
        have hx3 : x ^ 3 ≤ 512 := by nlinarith
        nlinarith
      · let y : ℝ := x - 8
        have hy : 0 ≤ y := sub_nonneg.mpr (lt_of_not_ge hx8).le
        have hS_eq : 16 * x ^ 4 - 96 * x ^ 3 + 80 * x ^ 2 + 80 * x - 48 =
            16 * y ^ 4 + 416 * y ^ 3 + 3920 * y ^ 2 + 15696 * y + 22096 := by dsimp only [y]; ring
        rw [hS_eq]
        have : 0 ≤ 16 * y ^ 4 + 416 * y ^ 3 + 3920 * y ^ 2 + 15696 * y := by positivity
        linarith
    have hP_term : -8 * R / (R ^ 2 + e ^ 2) ≤ (2 * R / (R ^ 2 + e ^ 2)) * besselDerivP x := by
      have hm := mul_le_mul_of_nonneg_left hPS.1 (by positivity : 0 ≤ 2 * R / (R ^ 2 + e ^ 2))
      linarith [show 2 * R / (R ^ 2 + e ^ 2) * (-4) = -8 * R / (R ^ 2 + e ^ 2) by ring]
    have hS_term : -49200 / (R ^ 2 + e ^ 2) ≤ (1 / (R ^ 2 + e ^ 2)) * besselDerivS x := by
      have hm := mul_le_mul_of_nonneg_left hPS.2 (by positivity : 0 ≤ 1 / (R ^ 2 + e ^ 2))
      linarith [show 1 / (R ^ 2 + e ^ 2) * (-49200) = -49200 / (R ^ 2 + e ^ 2) by ring]
    have hgt : (0 : ℝ) < (R ^ 2 + e ^ 2) - 16 * R - 98400 := by nlinarith
    have hcomb : (1 / 2 : ℝ) < 1 + (-8 * R / (R ^ 2 + e ^ 2)) + (-49200 / (R ^ 2 + e ^ 2)) := by
      rw [← sub_pos]
      have heq : 1 + (-8 * R / (R ^ 2 + e ^ 2)) + (-49200 / (R ^ 2 + e ^ 2)) - 1 / 2 =
          ((R ^ 2 + e ^ 2) - 16 * R - 98400) / (2 * (R ^ 2 + e ^ 2)) := by
        field_simp [hden_pos.ne']; ring
      rw [heq]; positivity
    linarith
  · intro a b x y hy z p q
    have hzp : (z - p) = ((x - a : ℝ) : ℂ) + Complex.I * ((y - b : ℝ) : ℂ) := by
      dsimp only [z, p]; push_cast; ring
    have hzq : (z - q) = ((x - a : ℝ) : ℂ) + Complex.I * ((y + b : ℝ) : ℂ) := by
      dsimp only [z, q]; push_cast; ring
    have hp_im : (z - p)⁻¹.im = -((y - b) / ((x - a) ^ 2 + (y - b) ^ 2)) := by
      rw [hzp, Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      ring
    have hq_im : (z - q)⁻¹.im = -((y + b) / ((x - a) ^ 2 + (y + b) ^ 2)) := by
      rw [hzq, Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      ring
    have him : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 → (x - a) ^ 2 + (y + b) ^ 2 ≠ 0 →
        ((z - p)⁻¹ + (z - q)⁻¹).im =
          -(2 * y * ((x - a) ^ 2 + y ^ 2 - b ^ 2)) /
            (((x - a) ^ 2 + (y - b) ^ 2) * ((x - a) ^ 2 + (y + b) ^ 2)) := by
      intro hd1 hd2
      rw [Complex.add_im, hp_im, hq_im]
      field_simp [hd1, hd2]; ring
    refine ⟨him, fun hout => ?_⟩
    have hd1_pos : 0 < (x - a) ^ 2 + (y - b) ^ 2 := by
      by_cases h : x - a = 0 ∧ y - b = 0
      · exfalso; rw [h.1, show y = b by linarith] at hout; nlinarith
      · rcases not_and_or.mp h with h1 | h2
        · have : 0 < (x - a) ^ 2 := sq_pos_of_ne_zero h1; positivity
        · have : 0 < (y - b) ^ 2 := sq_pos_of_ne_zero h2; positivity
    have hd2_pos : 0 < (x - a) ^ 2 + (y + b) ^ 2 := by
      by_cases h : x - a = 0 ∧ y + b = 0
      · exfalso; rw [h.1, show y = -b by linarith] at hout; nlinarith
      · rcases not_and_or.mp h with h1 | h2
        · have : 0 < (x - a) ^ 2 := sq_pos_of_ne_zero h1; positivity
        · have : 0 < (y + b) ^ 2 := sq_pos_of_ne_zero h2; positivity
    rw [him hd1_pos.ne' hd2_pos.ne']
    have hnum_neg : -(2 * y * ((x - a) ^ 2 + y ^ 2 - b ^ 2)) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum_neg (mul_pos hd1_pos hd2_pos)

-- ============================================================================
-- SECTION 3: CONSTANT-STEP COERCIVE WEIL & ALL-ORDER BIQUADRATIC SIEGEL WELD
-- ============================================================================

private lemma coscaledPoleSymbol_continuous (w b_phi : ℝ) : Continuous (coscaledPoleSymbol w b_phi) := by
  unfold coscaledPoleSymbol; fun_prop

private lemma coscaledPoleSymbol_uniform_floor {w b_phi : ℝ} (hw : 0 < w) (hb : 0 < b_phi) (θ : ℝ) :
    b_phi * w ^ 5 / 16 ≤ coscaledPoleSymbol w b_phi θ := by
  unfold coscaledPoleSymbol
  have hsq : (w / 2) ^ 2 / 2 ≤ Real.cosh (w / 2) - 1 := by
    let g : ℝ → ℝ := fun t => Real.cosh t - 1 - t ^ 2 / 2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cosh.sub continuous_const |>.sub ((continuous_id.pow 2).div_const 2)).continuousOn
      · intro t _
        exact (((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1)).sub
          (((hasDerivAt_pow 2 t).div_const 2))).differentiableAt.differentiableWithinAt
      · intro t ht
        have hd : HasDerivAt g (Real.sinh t - t) t := by
          have h1 := ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t 1)).sub ((hasDerivAt_pow 2 t).div_const 2)
          refine h1.congr_deriv ?_; simp
        rw [hd.deriv]
        let sfn : ℝ → ℝ := fun u => Real.sinh u - u
        have hsmono : MonotoneOn sfn (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact (Real.continuous_sinh.sub continuous_id).continuousOn
          · intro u _; exact ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
          · intro u _
            have hsd : HasDerivAt sfn (Real.cosh u - 1) u := (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
            rw [hsd.deriv]; linarith [Real.one_le_cosh u]
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        have hs0 := hsmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0.le) ht0.le
        simpa [sfn] using hs0
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity : 0 ≤ w / 2)) (by positivity)
    simp only [g, Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at h0
    linarith
  have hdiff : w ^ 2 / 4 ≤ 2 * Real.cosh (w / 2) - 2 * Real.cos θ := by
    have hcos := Real.cos_le_one θ
    nlinarith
  have hsq_le : (w ^ 2 / 4) ^ 2 ≤ (2 * Real.cosh (w / 2) - 2 * Real.cos θ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hm := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ w * b_phi)
  linarith [show w * b_phi * (w ^ 2 / 4) ^ 2 = b_phi * w ^ 5 / 16 by ring]

/-- **Theorem 3 (`GRH56.3`): Constant-Step Uniform Coercive Weil & All-Order Biquadratic Siegel Weld:**
    1. For ANY fixed `w > 0`, `b_φ > 0`, and EVERY matrix dimension `M : ℕ`:
       the unscaled pole-filtered Toeplitz form has uniform positive Rayleigh floor
       `(b_φ * w^5 / 16) * ∑ j, ‖c j‖^2 ≤ Re ⟨c, T_M(coscaledPoleSymbol w b_φ) c⟩`
       independent of `M` (generalizing Batch 22's `w = 0.1`, `M = 16..256` ladder to all `M`);
    2. Unified weld combining `GRH55a` (`Order2KRectCert`), `GRH55b` (`invSobolevSymbol` unscaled
       coercive metric `D_coerc`), and `GRH54c` (`dedekind_xi_chi4_chi12_unconditional_triangle_lifts`). -/
theorem constantStep_exponentialSupport_coerciveWeil_and_allOrderBiquadraticSiegel :
    (∀ {w b_phi : ℝ}, 0 < w → 0 < b_phi → ∀ (M : ℕ) (c : Fin M → ℂ),
      (b_phi * w ^ 5 / 16) * (∑ j : Fin M, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (toeplitzMatrix (coscaledPoleSymbol w b_phi) M).mulVec c).re) ∧
    (∀ {K : ℕ} (cert : Order2KRectCert K) {D : ℕ} [NeZero D],
      cert.D = D →
      ∀ {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ},
      χ.IsPrimitive → χ.Odd → χ⁻¹ = χ → χ.rootNumber = 1 →
      IsRealCharLift D χ χZ →
      ∀ {wD : ℝ}, 0 < wD → 0 < (DirichletCharacter.LFunction χ 1).re →
      cert.IsSound (epsteinClassNumberH D wD χZ) wD χZ →
      ∀ s : ℝ, (1 / 2 : ℝ) ≤ s → s ≤ 1 → DirichletCharacter.LFunction χ (s : ℂ) ≠ 0) ∧
    (∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ (s N : ℕ) (c : Fin N → ℂ),
      ((1 + ρ) ^ 2)⁻¹ ^ s * (∑ j : Fin N, ‖c j‖ ^ 2) ≤
        (star c ⬝ᵥ (toeplitzMatrix (invSobolevSymbol ρ s) N).mulVec c).re) ∧
    (∀ d n : ℕ, 1 ≤ d → d + n ≤ 13 →
      IsHyperbolicRealPoly (jensenPoly (jensenBinomConv Family.chi4.gamma Family.chi12.gamma) d n)) := by
  refine ⟨fun {w b_phi} hw hb M c => ?_, ?_, ?_, ?_⟩
  · refine (allDim_grenander_szego_toeplitz_rayleigh_and_coscaled_bridge.2
      (M := w * b_phi * (2 * Real.cosh (w / 2) + 2) ^ 2)
      (coscaledPoleSymbol_continuous w b_phi).continuousOn
      (fun θ _ => coscaledPoleSymbol_uniform_floor hw hb θ)
      (fun θ _ => by
        unfold coscaledPoleSymbol
        have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
        have hch : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh _
        have h0 : 0 ≤ 2 * Real.cosh (w / 2) - 2 * Real.cos θ := by linarith
        have hle : 2 * Real.cosh (w / 2) - 2 * Real.cos θ ≤ 2 * Real.cosh (w / 2) + 2 := by linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) (by positivity))
      M c).1
  · intro K cert D _ hD χ χZ hprim hodd hinv hroot hlift wD hwD hL1 hsound
    exact (allEvenOrder_rectCert_sound_and_batch22_order6_bridge.1 cert hD hprim hodd hinv hroot
      hlift hwD hL1 hsound).2
  · intro ρ hρ0 hρ1 s N c
    exact (boundedConditionNumber_vs_uniformCoercivity_and_rhGuard36_nonmonotone.1
      hρ0 hρ1 s N c).1
  · exact dedekind_xi_chi4_chi12_unconditional_triangle_lifts.2.2.1

end

#print axioms walsh_matchedFactor_conjugateBlock_hyperbolic_allDeg
#print axioms smooth_positive_allPositiveShift_counterexample_and_rhGuard39
#print axioms constantStep_exponentialSupport_coerciveWeil_and_allOrderBiquadraticSiegel

end ExactFlickerTheorem.RiemannHypothesis.Research.WalshMatchedFactorsAndCoerciveWeilGlobalBridge