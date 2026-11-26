module

public import RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
public import RiemannHypothesis.Research.PolyaSchurMultipliersAndRow0GlobalEngine
public import RiemannHypothesis.Research.PolarDerivAndSzegoEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.MaloSchurPolyaMultipliersEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CenteredAbsorberAndHermitePoulainOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.EulerLaguerreDifferentialMultipliers
open ExactFlickerTheorem.RiemannHypothesis.Research.PolarDerivAndSzegoEngine

@[expose] public section

/-!
# `GRH35` (Lane S4 Part 2): Schur, Malo & Pólya–Schur Multipliers (`1/k!`, `1/(2k)!`, `k!/(2k)!`)

Builds cleanly on `PolarDerivAndSzegoEngine`:
1. Schur factorial composition `schurComp A B = ∑ k! a_k b_k X^k` (`schurComp_hyperbolic_of_allNeg`,
   `schurComp_hyperbolic_of_allPos`) via rescaled Szegő Hurwitz limit;
2. Exact `(hermitePoulainStep (-1))^[N] (X^N)` kernel proving the Pólya–Schur `1 / k!` multiplier
   (`invFactorial_preserves_hyperbolic`);
3. Malo Hadamard composition `maloComp A B = ∑ a_k b_k X^k` (`maloComp_hyperbolic_of_allNeg`,
   `maloComp_hyperbolic_of_allPos`) from `schurComp` + `1 / k!`;
4. Algebraic cosine-type polynomial `evenCosPoly N` (`(1 + z/(2N))^{2N} + (1 - z/(2N))^{2N}`)
   proving all-degree Pólya–Schur multipliers `1 / (2k)!` and `k! / (2k)!`
   (`polyaSchur_invDoubleFact_and_factRatio_hyperbolic`).
-/

-- ============================================================================
-- SECTION 1: SCHUR, MALO, EVEN-COSINE KERNEL & ASYMPTOTIC HELPERS
-- ============================================================================

/-- Schur factorial composition `∑ k! A_k B_k X^k`. -/
noncomputable def schurComp (A B : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (min A.natDegree B.natDegree + 1),
    Polynomial.C ((Nat.factorial k : ℝ) * A.coeff k * B.coeff k) * Polynomial.X ^ k

/-- Malo Hadamard composition `∑ A_k B_k X^k`. -/
noncomputable def maloComp (A B : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (min A.natDegree B.natDegree + 1),
    Polynomial.C (A.coeff k * B.coeff k) * Polynomial.X ^ k

/-- Algebraic even-cosine polynomial `∑_{k=0}^N C(2N, 2k) / (2N)^{2k} X^k` satisfying
    `2 * evenCosPoly N (z^2) = (1 + z/(2N))^{2N} + (1 - z/(2N))^{2N}`. -/
noncomputable def evenCosPoly (N : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.C ((Nat.choose (2 * N) (2 * k) : ℝ) / ((2 * (N : ℝ)) ^ (2 * k))) * Polynomial.X ^ k

theorem schurComp_coeff (A B : Polynomial ℝ) (k : ℕ) :
    (schurComp A B).coeff k =
      if k ≤ min A.natDegree B.natDegree then (Nat.factorial k : ℝ) * A.coeff k * B.coeff k else 0 := by
  unfold schurComp; rw [sum_range_coeff_X_pow]; simp only [Nat.lt_succ_iff]

theorem schurComp_coeff_eq (A B : Polynomial ℝ) (k : ℕ) :
    (schurComp A B).coeff k = (Nat.factorial k : ℝ) * A.coeff k * B.coeff k := by
  rw [schurComp_coeff]; split_ifs with hk
  · rfl
  · rw [not_le, min_lt_iff] at hk
    rcases hk with hA | hB
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hA, mul_zero, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hB, mul_zero]

theorem maloComp_coeff (A B : Polynomial ℝ) (k : ℕ) :
    (maloComp A B).coeff k =
      if k ≤ min A.natDegree B.natDegree then A.coeff k * B.coeff k else 0 := by
  unfold maloComp; rw [sum_range_coeff_X_pow]; simp only [Nat.lt_succ_iff]

theorem maloComp_coeff_eq (A B : Polynomial ℝ) (k : ℕ) :
    (maloComp A B).coeff k = A.coeff k * B.coeff k := by
  rw [maloComp_coeff]; split_ifs with hk
  · rfl
  · rw [not_le, min_lt_iff] at hk
    rcases hk with hA | hB
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hA, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hB, mul_zero]

theorem maloComp_comm (A B : Polynomial ℝ) : maloComp A B = maloComp B A := by
  ext k; rw [maloComp_coeff_eq, maloComp_coeff_eq, mul_comm]

theorem schurComp_comm (A B : Polynomial ℝ) : schurComp A B = schurComp B A := by
  ext k; rw [schurComp_coeff_eq, schurComp_coeff_eq]; ring

theorem evenCosPoly_coeff (N k : ℕ) :
    (evenCosPoly N).coeff k =
      if k ≤ N then (Nat.choose (2 * N) (2 * k) : ℝ) / ((2 * (N : ℝ)) ^ (2 * k)) else 0 := by
  unfold evenCosPoly; rw [sum_range_coeff_X_pow]; simp only [Nat.lt_succ_iff]

theorem comp_C_mul_X_hyperbolic {P : Polynomial ℝ} {c : ℝ} (hc : c ≠ 0) (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (P.comp (Polynomial.C c * Polynomial.X)) := by
  intro z hz
  rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  have him := hP ((c : ℂ) * z) hz
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  exact (mul_eq_zero.mp him).resolve_left hc

theorem C_mul_hyperbolic {P : Polynomial ℝ} {c : ℝ} (hc : c ≠ 0) (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (Polynomial.C c * P) := by
  intro z hz
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] at hz
  exact hP z ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc))

private theorem descFactorial_div_pow_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinv_lim : Tendsto (fun N : ℕ => 1 - (k : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    have hprod := hinv_lim.mul ih; rw [mul_one] at hprod; refine hprod.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨max k 1, fun N hN => ?_⟩
    have hkN : k ≤ N := le_trans (le_max_left k 1) hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (le_trans (le_max_right k 1) hN))
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkN, pow_succ']
    field_simp [hN0]

-- ============================================================================
-- SECTION 2: EVEN-COSINE POLYNOMIAL (`evenCosPoly`) ROOTS & HYPERBOLICITY
-- ============================================================================

private theorem sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N + 1), f j =
      (∑ k ∈ Finset.range (N + 1), f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => f (2 * k)) (n + 1),
      Finset.sum_range_succ (fun k => f (2 * k + 1)) n]
    simp only [show 2 * n + 1 + 1 = 2 * (n + 1) from by ring]
    abel

theorem evenCosPoly_eval_sq {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    2 * Polynomial.aeval (z ^ 2) (evenCosPoly N) =
      (1 + z / (2 * (N : ℂ))) ^ (2 * N) + (1 - z / (2 * (N : ℂ))) ^ (2 * N) := by
  let w : ℂ := z / (2 * (N : ℂ))
  have h1 : (1 + w) ^ (2 * N) + (1 - w) ^ (2 * N) =
      ∑ j ∈ Finset.range (2 * N + 1), (Nat.choose (2 * N) j : ℂ) * (w ^ j + (-w) ^ j) := by
    rw [add_comm 1 w, sub_eq_add_neg, add_comm 1 (-w), add_pow, add_pow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; simp only [one_pow, mul_one]; ring
  rw [h1, sum_range_two_mul_add_one]
  have hodd : ∑ k ∈ Finset.range N, (Nat.choose (2 * N) (2 * k + 1) : ℂ) * (w ^ (2 * k + 1) + (-w) ^ (2 * k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      have hp : (-w) ^ (2 * k + 1) = -(w ^ (2 * k + 1)) := by
        rw [neg_pow, pow_add, pow_mul]; norm_num
      rw [hp, add_neg_cancel, mul_zero]
  rw [hodd, add_zero]
  unfold evenCosPoly; rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hev : (-w) ^ (2 * k) = w ^ (2 * k) := by rw [neg_pow, pow_mul]; norm_num
  rw [hev]
  have hN0 : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN))
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow]
  have hw2k : w ^ (2 * k) = (z ^ 2) ^ k / (2 * (N : ℂ)) ^ (2 * k) := by
    dsimp only [w]; rw [div_pow, pow_mul]
  rw [hw2k]; push_cast; ring

theorem evenCosPoly_allNegRoots {N : ℕ} (hN : 1 ≤ N) :
    IsHyperbolicRealPoly (evenCosPoly N) ∧
    (evenCosPoly N).natDegree = N ∧
    (∀ r : ℝ, (evenCosPoly N).eval r = 0 → r < 0) ∧
    (∀ k ≤ N, 0 < (evenCosPoly N).coeff k) := by
  have hpos_coeff : ∀ k ≤ N, 0 < (evenCosPoly N).coeff k := fun k hk => by
    rw [evenCosPoly_coeff]; simp only [hk, ↓reduceIte]
    have hch : (0 : ℝ) < (Nat.choose (2 * N) (2 * k) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.mul_le_mul_left 2 hk))
    have hpow : (0 : ℝ) < (2 * (N : ℝ)) ^ (2 * k) :=
      pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hN)) _
    exact div_pos hch hpow
  have hdeg : (evenCosPoly N).natDegree = N := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [evenCosPoly_coeff]; simp only [not_le.mpr hm, ↓reduceIte])
    (Polynomial.le_natDegree_of_ne_zero (hpos_coeff N le_rfl).ne')
  have hroot_im_re : ∀ r : ℂ, Polynomial.aeval r (evenCosPoly N) = 0 → r.im = 0 ∧ r.re < 0 := fun r hr => by
    have hr0 : r ≠ 0 := fun h0 => by
      subst h0
      have h0' : Polynomial.aeval (0 : ℂ) (evenCosPoly N) = ((evenCosPoly N).coeff 0 : ℂ) := by
        change (evenCosPoly N).eval₂ Complex.ofRealHom 0 = _
        rw [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]; rfl
      rw [h0', evenCosPoly_coeff] at hr
      simp only [Nat.zero_le N, ↓reduceIte,
        mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one, Complex.ofReal_one] at hr
      exact one_ne_zero hr
    have hdeg_p : (Polynomial.X ^ 2 - Polynomial.C r).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) r]; norm_num
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C r) hdeg_p
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hz
    have hz0 : z ≠ 0 := fun h0 => hr0 (by rw [← hz, h0, zero_pow (by norm_num)])
    have hev2 := evenCosPoly_eval_sq hN z
    rw [hz, hr, mul_zero] at hev2
    let w : ℂ := z / (2 * (N : ℂ))
    have hw_pow : (1 + w) ^ (2 * N) = -((1 - w) ^ (2 * N)) := by
      dsimp only [w]; linear_combination -hev2
    have hnorm_pow : ‖1 + w‖ ^ (2 * N) = ‖1 - w‖ ^ (2 * N) := by
      have := congrArg norm hw_pow; simpa only [norm_pow, norm_neg] using this
    have hnorm_eq : ‖1 + w‖ = ‖1 - w‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by positivity : 2 * N ≠ 0)).mp hnorm_pow
    have hsq_eq : Complex.normSq (1 + w) = Complex.normSq (1 - w) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm_eq]
    rw [Complex.normSq_apply, Complex.normSq_apply] at hsq_eq
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      zero_add, zero_sub, mul_neg] at hsq_eq
    have hw_re : w.re = 0 := by linarith
    have hN0 : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN))
    have hzw : z = ((2 * (N : ℝ) : ℝ) : ℂ) * w := by
      dsimp only [w]; rw [show ((2 * (N : ℝ) : ℝ) : ℂ) = 2 * (N : ℂ) by push_cast; rfl, mul_div_cancel₀ _ hN0]
    have hz_re : z.re = 0 := by
      rw [hzw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hw_re, mul_zero]
    have hz_im0 : z.im ≠ 0 := fun him => hz0 (Complex.ext hz_re him)
    rw [← hz, pow_two]
    refine ⟨by simp [Complex.mul_im, hz_re], ?_⟩
    rw [Complex.mul_re, hz_re]; nlinarith [mul_self_pos.mpr hz_im0]
  refine ⟨fun z hz => (hroot_im_re z hz).1, hdeg, fun r hr => ?_, hpos_coeff⟩
  have hcr : Polynomial.aeval (r : ℂ) (evenCosPoly N) = 0 := by
    change (evenCosPoly N).eval₂ Complex.ofRealHom (Complex.ofRealHom r) = 0
    nth_rw 1 [← RingHom.comp_id Complex.ofRealHom]
    rw [← Polynomial.hom_eval₂]; exact congrArg Complex.ofRealHom hr
  simpa using (hroot_im_re (r : ℂ) hcr).2

-- ============================================================================
-- SECTION 3: UNIVERSAL ALL-DEGREE SCHUR FACTORIAL COMPOSITION
-- ============================================================================

/-- **Universal All-Degree Schur Factorial Composition (`allNeg`):** -/
theorem schurComp_hyperbolic_of_allNeg {A B : Polynomial ℝ}
    (hA_hyp : IsHyperbolicRealPoly A) (hB_hyp : IsHyperbolicRealPoly B)
    (hA_neg : ∀ r : ℝ, A.eval r = 0 → r ≤ 0) (hne : schurComp A B ≠ 0) :
    IsHyperbolicRealPoly (schurComp A B) := by
  let m := min A.natDegree B.natDegree
  let d₀ := max A.natDegree B.natDegree + 1
  let d : ℕ → ℕ := fun N => N + d₀
  let P_seq : ℕ → Polynomial ℝ := fun N =>
    (szegoComp (d N) A B).comp (Polynomial.C (d N : ℝ) * Polynomial.X)
  have hAd : ∀ N, A.natDegree ≤ d N := fun N =>
    le_trans (le_max_left _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left d₀ N))
  have hBd : ∀ N, B.natDegree ≤ d N := fun N =>
    le_trans (le_max_right _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left d₀ N))
  have hmd : ∀ N, m ≤ d N := fun N => le_trans (min_le_left _ _) (hAd N)
  have hP_deg : ∀ N : ℕ, (P_seq N).natDegree ≤ m := fun N => by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    dsimp only [P_seq]; rw [Polynomial.comp_C_mul_X_coeff, szegoComp_coeff]
    split_ifs with hkd
    · rcases min_lt_iff.mp hk with hA | hB
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hA, zero_mul, zero_div, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hB, mul_zero, zero_div, zero_mul]
    · rw [zero_mul]
  have hschur_deg : (schurComp A B).natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [schurComp_coeff]; dsimp only [m] at hk; simp only [not_le.mpr hk, ↓reduceIte]
  have hnonzero_k : ∃ k₀ ≤ m, A.coeff k₀ ≠ 0 ∧ B.coeff k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext k; rw [schurComp_coeff]
    split_ifs with hk
    · by_cases hA0 : A.coeff k = 0
      · simp [hA0]
      · rw [hall k hk hA0, mul_zero, Polynomial.coeff_zero]
    · rfl
  obtain ⟨k₀, hk₀m, hk₀A, hk₀B⟩ := hnonzero_k
  have hP_hyp : ∀ N : ℕ, IsHyperbolicRealPoly (P_seq N) := fun N => by
    have hd_pos : (d N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [d, d₀]; positivity)
    have hk₀d : k₀ ≤ d N := le_trans hk₀m (hmd N)
    have hsz_ne : szegoComp (d N) A B ≠ 0 := fun h0 => by
      have hc0 := congrArg (fun T : Polynomial ℝ => T.coeff k₀) h0
      rw [szegoComp_coeff] at hc0; simp only [hk₀d, ↓reduceIte, Polynomial.coeff_zero] at hc0
      exact div_ne_zero (mul_ne_zero hk₀A hk₀B) (Nat.cast_ne_zero.mpr (Nat.choose_pos hk₀d).ne') hc0
    exact comp_C_mul_X_hyperbolic hd_pos
      (szegoComp_hyperbolic_of_allNeg hA_hyp hB_hyp (hAd N) (hBd N) hA_neg hsz_ne)
  have hcoeff_lim : ∀ k ≤ m, Tendsto (fun N => (P_seq N).coeff k) atTop (𝓝 ((schurComp A B).coeff k)) := by
    intro k hk
    have hk' : k ≤ min A.natDegree B.natDegree := hk
    rw [schurComp_coeff]; simp only [hk', ↓reduceIte]
    have hd_atTop : Tendsto d atTop atTop := tendsto_add_atTop_nat d₀
    have hdesc_inv : Tendsto (fun N : ℕ => ((Nat.descFactorial (d N) k : ℝ) / (d N : ℝ) ^ k)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, inv_one] using ((descFactorial_div_pow_tendsto k).comp hd_atTop).inv₀ one_ne_zero
    have hfac_lim : Tendsto (fun N : ℕ => (Nat.factorial k : ℝ) *
        ((Nat.descFactorial (d N) k : ℝ) / (d N : ℝ) ^ k)⁻¹ * (A.coeff k * B.coeff k))
        atTop (𝓝 ((Nat.factorial k : ℝ) * A.coeff k * B.coeff k)) := by
      simpa only [mul_one, mul_assoc] using
        ((hdesc_inv.const_mul (Nat.factorial k : ℝ)).mul_const (A.coeff k * B.coeff k))
    refine hfac_lim.congr' (Eventually.of_forall fun N => ?_)
    have hkd : k ≤ d N := le_trans hk (hmd N)
    dsimp only [P_seq]
    rw [Polynomial.comp_C_mul_X_coeff, szegoComp_coeff]
    simp only [hkd, ↓reduceIte]
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hch0 : (Nat.choose (d N) k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkd).ne'
    have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hd0' : (d N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [d, d₀]; positivity)
    field_simp [hch0, hk0, hd0']
  exact hurwitz_poly_of_coeff_tendsto hP_deg hschur_deg hne hcoeff_lim (Eventually.of_forall hP_hyp)

/-- **Universal All-Degree Schur Factorial Composition (`allPos`):** -/
theorem schurComp_hyperbolic_of_allPos {A B : Polynomial ℝ}
    (hA_hyp : IsHyperbolicRealPoly A) (hB_hyp : IsHyperbolicRealPoly B)
    (hA_pos : ∀ r : ℝ, A.eval r = 0 → 0 ≤ r) (hne : schurComp A B ≠ 0) :
    IsHyperbolicRealPoly (schurComp A B) := by
  have hcomp_eq : schurComp (A.comp (-Polynomial.X)) B = (schurComp A B).comp (-Polynomial.X) := by
    ext k; rw [schurComp_coeff_eq, comp_neg_X_coeff, comp_neg_X_coeff, schurComp_coeff_eq]; ring
  have hA'_neg : ∀ r : ℝ, (A.comp (-Polynomial.X)).eval r = 0 → r ≤ 0 := fun r hr => by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hr; linarith [hA_pos (-r) hr]
  have hid : ∀ P : Polynomial ℝ, (P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := fun P => by
    ext k; rw [comp_neg_X_coeff, comp_neg_X_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hne' : schurComp (A.comp (-Polynomial.X)) B ≠ 0 := fun h0 => hne (by
    rw [hcomp_eq] at h0; have := congrArg (fun T : Polynomial ℝ => T.comp (-Polynomial.X)) h0
    rwa [hid, Polynomial.zero_comp] at this)
  have hres := schurComp_hyperbolic_of_allNeg (comp_neg_X_hyperbolic hA_hyp) hB_hyp hA'_neg hne'
  rw [hcomp_eq] at hres; rw [← hid (schurComp A B)]; exact comp_neg_X_hyperbolic hres

-- ============================================================================
-- SECTION 4: EXACT `1 / k!` PÓLYA–SCHUR MULTIPLIER & MALO COMPOSITION
-- ============================================================================

private theorem iter_hermitePoulainStep_neg_one (n : ℕ) (P : Polynomial ℝ) :
    (hermitePoulainStep (-1))^[n] P =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℝ) * (Polynomial.derivative^[j] P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep : ∀ Q : Polynomial ℝ, hermitePoulainStep (-1) Q = Q + Q.derivative := fun Q => by
      unfold hermitePoulainStep; rw [Polynomial.C_neg, neg_mul, sub_neg_eq_add, Polynomial.C_1, one_mul]
    rw [hstep, Polynomial.derivative_sum]
    have hderiv_sum : ∑ j ∈ Finset.range (n + 1),
        (Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j] P).derivative =
        ∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j + 1] P := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_C_mul, Function.iterate_succ_apply']
    rw [hderiv_sum]
    have hrhs : ∑ j ∈ Finset.range (n + 2), Polynomial.C (Nat.choose (n + 1) j : ℝ) * Polynomial.derivative^[j] P =
        (∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j + 1] P) +
          ∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j] P := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      have hsplit : ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose (n + 1) (j + 1) : ℝ) * Polynomial.derivative^[j + 1] P =
          (∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j + 1] P) +
            ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n (j + 1) : ℝ) * Polynomial.derivative^[j + 1] P := by
        have hch : ∑ j ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose (n + 1) (j + 1) : ℝ) * Polynomial.derivative^[j + 1] P =
            ∑ j ∈ Finset.range (n + 1),
              (Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j + 1] P +
                Polynomial.C (Nat.choose n (j + 1) : ℝ) * Polynomial.derivative^[j + 1] P) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Nat.choose_succ_succ, Nat.cast_add, Polynomial.C_add, add_mul]
        rw [hch, Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_range_succ _ n, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero, Polynomial.C_0, zero_mul, add_zero]
      have h0 : Polynomial.C (Nat.choose (n + 1) 0 : ℝ) * Polynomial.derivative^[0] P =
          Polynomial.C (Nat.choose n 0 : ℝ) * Polynomial.derivative^[0] P := by simp
      rw [hsplit, h0, add_assoc]; congr 1
      exact (Finset.sum_range_succ' (fun j => Polynomial.C (Nat.choose n j : ℝ) * Polynomial.derivative^[j] P) n).symm
    rw [hrhs]; abel

private theorem iter_deriv_X_pow (N j : ℕ) :
    (Polynomial.derivative^[j] (Polynomial.X ^ N : Polynomial ℝ)) =
      if j ≤ N then Polynomial.C (Nat.descFactorial N j : ℝ) * Polynomial.X ^ (N - j) else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hjn : j + 1 ≤ N
    · have hj : j ≤ N := Nat.le_of_lt hjn
      simp only [hjn, hj, ↓reduceIte, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rw [← mul_assoc, ← Polynomial.C_mul, ← Nat.cast_mul, mul_comm (Nat.descFactorial N j),
        ← Nat.descFactorial_succ, Nat.sub_sub]
    · by_cases hj : j ≤ N
      · have heq : j = N := Nat.le_antisymm hj (Nat.lt_succ_iff.mp (not_le.mp hjn))
        subst heq; simp only [le_rfl, hjn, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C]
      · simp [hj, hjn]

/-- **Universal All-Degree `1 / k!` Pólya–Schur Multiplier:**
    For EVERY hyperbolic real polynomial `P`, `∑ (P_k / k!) X^k` is hyperbolic of the same degree. -/
theorem invFactorial_preserves_hyperbolic {P : Polynomial ℝ} (hP : IsHyperbolicRealPoly P) :
    IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / (Nat.factorial k : ℝ)) P) ∧
    (polyApplySeq (fun k => 1 / (Nat.factorial k : ℝ)) P).natDegree = P.natDegree ∧
    polyApplySeq (fun k => 1 / (Nat.factorial k : ℝ)) P ≠ 0 := by
  have hP0 := hyperbolic_ne_zero hP
  have hdeg_eq := polyApplySeq_natDegree_eq hP0
    (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero P.natDegree))) (w := fun k => 1 / (Nat.factorial k : ℝ))
  let N := P.natDegree
  let K : Polynomial ℝ := (hermitePoulainStep (-1))^[N] (Polynomial.X ^ N)
  have hX_hyp : IsHyperbolicRealPoly (Polynomial.X ^ N) := fun z hz => by
    rcases Nat.eq_zero_or_pos N with hN0 | _
    · rw [hN0, pow_zero, map_one] at hz; exact absurd hz one_ne_zero
    · rw [map_pow, Polynomial.aeval_X] at hz
      rw [eq_zero_of_pow_eq_zero hz, Complex.zero_im]
  have hK_hyp : IsHyperbolicRealPoly K := by
    dsimp only [K]
    have hstep : ∀ n : ℕ, IsHyperbolicRealPoly ((hermitePoulainStep (-1))^[n] (Polynomial.X ^ N)) := fun n => by
      induction n with
      | zero => exact hX_hyp
      | succ n ih => rw [Function.iterate_succ_apply']; exact hermitePoulainStep_preserves_hyperbolic (by norm_num) ih
    exact hstep N
  have hK_coeff : ∀ k : ℕ, K.coeff k =
      if k ≤ N then (Nat.factorial N : ℝ) * (Nat.choose N k : ℝ) / (Nat.factorial k : ℝ) else 0 := fun k => by
    dsimp only [K]; rw [iter_hermitePoulainStep_neg_one]
    change Polynomial.lcoeff ℝ k _ = _
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (N + 1), Polynomial.lcoeff ℝ k
        (Polynomial.C (Nat.choose N j : ℝ) * Polynomial.derivative^[j] (Polynomial.X ^ N)) =
        if j = N - k ∧ k ≤ N then (Nat.choose N j : ℝ) * (Nat.descFactorial N j : ℝ) else 0 := fun j hj => by
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.lcoeff_apply, iter_deriv_X_pow]
      have h1 : Polynomial.C (Nat.choose N j : ℝ) *
          (if j ≤ N then Polynomial.C (Nat.descFactorial N j : ℝ) * Polynomial.X ^ (N - j) else 0) =
          Polynomial.C ((Nat.choose N j : ℝ) * (Nat.descFactorial N j : ℝ)) * Polynomial.X ^ (N - j) := by
        split_ifs
        rw [← mul_assoc, ← Polynomial.C_mul]
      rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · ring
      · exfalso; rename_i hk1 hk2; exact hk2 ⟨by rw [hk1, Nat.sub_sub_self hjN], hk1 ▸ Nat.sub_le N j⟩
      · exfalso; rename_i hk1 hk2; exact hk1 (by rw [hk2.1, Nat.sub_sub_self hk2.2])
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hkn : k ≤ N
    · simp only [hkn, ↓reduceIte]
      rw [Finset.sum_eq_single (N - k)
        (fun b _ hb => by split_ifs with hcond; exact absurd hcond.1 hb; rfl)
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le N k))) h)]
      split_ifs with hcond
      · rw [Nat.choose_symm hkn]
        have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hdesc : (Nat.descFactorial N (N - k) : ℝ) * (Nat.factorial k : ℝ) = (Nat.factorial N : ℝ) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hkn]
          have hm := Nat.choose_mul_factorial_mul_factorial hkn
          exact_mod_cast (by linarith [hm] : (N - k).factorial * N.choose k * k.factorial = N.factorial)
        field_simp [hk0]; linear_combination (Nat.choose N k : ℝ) * hdesc
      · exfalso; exact hcond ⟨rfl, trivial⟩
    · simp only [hkn, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ => by
        split_ifs with hcond
        · exact hcond.2.elim
        · rfl
  have hK_deg : K.natDegree = N := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
      rw [hK_coeff]; simp only [not_le.mpr hm, ↓reduceIte])
    (Polynomial.le_natDegree_of_ne_zero fun h0 => by
      rw [hK_coeff] at h0
      simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one] at h0
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))] at h0
      exact one_ne_zero h0)
  have hK_neg : ∀ r : ℝ, K.eval r = 0 → r ≤ 0 := by
    refine nonneg_ratio_hyperbolic_allNegRoots hK_hyp fun k => ?_
    have hK_lc : K.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hK_deg, hK_coeff]
      simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
    rw [hK_lc, div_one, hK_coeff]
    split_ifs <;> positivity
  have hsz_eq : szegoComp N K P =
      Polynomial.C (Nat.factorial N : ℝ) * polyApplySeq (fun k => 1 / (Nat.factorial k : ℝ)) P := by
    ext k; rw [szegoComp_coeff, Polynomial.coeff_C_mul, polyApplySeq_coeff]
    by_cases hkn : k ≤ N
    · simp only [hkn, ↓reduceIte, hK_coeff]
      have hch0 : (Nat.choose N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hch0, hk0]
    · simp only [hkn, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hkn), mul_zero, mul_zero]
  have hN0 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hsz_ne : szegoComp N K P ≠ 0 := by rw [hsz_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hN0) hdeg_eq.1
  have hsz_hyp := szegoComp_hyperbolic_of_allNeg hK_hyp hP hK_deg.le le_rfl hK_neg hsz_ne
  rw [hsz_eq] at hsz_hyp
  exact ⟨by simpa only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hN0, Polynomial.C_1, one_mul] using
    C_mul_hyperbolic (inv_ne_zero hN0) hsz_hyp, hdeg_eq.2, hdeg_eq.1⟩

/-- **Universal All-Degree Malo Hadamard Composition (`allNeg`):** -/
theorem maloComp_hyperbolic_of_allNeg {A B : Polynomial ℝ}
    (hA_hyp : IsHyperbolicRealPoly A) (hB_hyp : IsHyperbolicRealPoly B)
    (hA_neg : ∀ r : ℝ, A.eval r = 0 → r ≤ 0) (hne : maloComp A B ≠ 0) :
    IsHyperbolicRealPoly (maloComp A B) := by
  let B_inv := polyApplySeq (fun k => 1 / (Nat.factorial k : ℝ)) B
  have hBinv_hyp := (invFactorial_preserves_hyperbolic hB_hyp).1
  have heq : maloComp A B = schurComp A B_inv := by
    ext k; rw [maloComp_coeff_eq, schurComp_coeff_eq, polyApplySeq_coeff]
    have hk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk0]
  rw [heq]; exact schurComp_hyperbolic_of_allNeg hA_hyp hBinv_hyp hA_neg (heq ▸ hne)

/-- **Universal All-Degree Malo Hadamard Composition (`allPos`):** -/
theorem maloComp_hyperbolic_of_allPos {A B : Polynomial ℝ}
    (hA_hyp : IsHyperbolicRealPoly A) (hB_hyp : IsHyperbolicRealPoly B)
    (hA_pos : ∀ r : ℝ, A.eval r = 0 → 0 ≤ r) (hne : maloComp A B ≠ 0) :
    IsHyperbolicRealPoly (maloComp A B) := by
  have hcomp_eq : maloComp (A.comp (-Polynomial.X)) B = (maloComp A B).comp (-Polynomial.X) := by
    ext k; rw [maloComp_coeff_eq, comp_neg_X_coeff, comp_neg_X_coeff, maloComp_coeff_eq]; ring
  have hA'_neg : ∀ r : ℝ, (A.comp (-Polynomial.X)).eval r = 0 → r ≤ 0 := fun r hr => by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hr; linarith [hA_pos (-r) hr]
  have hid : ∀ P : Polynomial ℝ, (P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := fun P => by
    ext k; rw [comp_neg_X_coeff, comp_neg_X_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hne' : maloComp (A.comp (-Polynomial.X)) B ≠ 0 := fun h0 => hne (by
    rw [hcomp_eq] at h0; have := congrArg (fun T : Polynomial ℝ => T.comp (-Polynomial.X)) h0
    rwa [hid, Polynomial.zero_comp] at this)
  have hres := maloComp_hyperbolic_of_allNeg (comp_neg_X_hyperbolic hA_hyp) hB_hyp hA'_neg hne'
  rw [hcomp_eq] at hres; rw [← hid (maloComp A B)]; exact comp_neg_X_hyperbolic hres

-- ============================================================================
-- SECTION 5: PÓLYA–SCHUR MULTIPLIERS `1 / (2k)!` AND `k! / (2k)!`
-- ============================================================================

private theorem evenCosPoly_coeff_tendsto (c k : ℕ) (hc : max k 1 ≤ c) :
    Tendsto (fun N : ℕ => (evenCosPoly (N + c)).coeff k) atTop
      (𝓝 (1 / (Nat.factorial (2 * k) : ℝ))) := by
  have hlim : Tendsto (fun N : ℕ =>
      ((Nat.descFactorial (2 * (N + c)) (2 * k) : ℝ) / ((2 * (N + c) : ℕ) : ℝ) ^ (2 * k)) /
        (Nat.factorial (2 * k) : ℝ)) atTop (𝓝 (1 / (Nat.factorial (2 * k) : ℝ))) := by
    have h2N : Tendsto (fun N : ℕ => 2 * (N + c)) atTop atTop :=
      Filter.tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left _ (by norm_num)) (tendsto_add_atTop_nat c)
    exact ((descFactorial_div_pow_tendsto (2 * k)).comp h2N).div_const _
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  have hkN : k ≤ N + c := le_trans (le_trans (le_max_left k 1) hc) (Nat.le_add_left _ N)
  dsimp only; rw [evenCosPoly_coeff]; simp only [hkN, ↓reduceIte]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have h2k0 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  push_cast; field_simp [h2k0]

/-- **Universal All-Degree `1 / (2k)!` and `k! / (2k)!` Pólya–Schur Multipliers:**
    For EVERY hyperbolic real polynomial `P`, both `∑ (P_k / (2k)!) X^k` and
    `∑ (k! / (2k)!) P_k X^k` remain hyperbolic of the same degree `P.natDegree`. -/
theorem polyaSchur_invDoubleFact_and_factRatio_hyperbolic {P : Polynomial ℝ}
    (hP : IsHyperbolicRealPoly P) :
    (IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / (Nat.factorial (2 * k) : ℝ)) P) ∧
     (polyApplySeq (fun k => 1 / (Nat.factorial (2 * k) : ℝ)) P).natDegree = P.natDegree ∧
     polyApplySeq (fun k => 1 / (Nat.factorial (2 * k) : ℝ)) P ≠ 0) ∧
    (IsHyperbolicRealPoly (polyApplySeq (fun k => (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) P) ∧
     (polyApplySeq (fun k => (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) P).natDegree = P.natDegree ∧
     polyApplySeq (fun k => (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) P ≠ 0) := by
  have hP0 := hyperbolic_ne_zero hP
  have hQ1_deg := polyApplySeq_natDegree_eq hP0
    (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * P.natDegree))))
    (w := fun k => 1 / (Nat.factorial (2 * k) : ℝ))
  have hQ2_deg := polyApplySeq_natDegree_eq hP0
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero P.natDegree))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * P.natDegree))))
    (w := fun k => (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ))
  let m := P.natDegree
  let c := max m 1
  let d : ℕ → ℕ := fun N => N + c
  have hcos_props : ∀ N : ℕ, IsHyperbolicRealPoly (evenCosPoly (d N)) ∧
      (∀ r : ℝ, (evenCosPoly (d N)).eval r = 0 → r ≤ 0) ∧
      (∀ k ≤ m, 0 < (evenCosPoly (d N)).coeff k) := fun N => by
    have hd1 : 1 ≤ d N := le_trans (le_max_right m 1) (Nat.le_add_left _ N)
    have hcos := evenCosPoly_allNegRoots hd1
    exact ⟨hcos.1, fun r hr => (hcos.2.2.1 r hr).le,
      fun k hk => hcos.2.2.2 k (le_trans hk (le_trans (le_max_left m 1) (Nat.le_add_left _ N)))⟩
  have hQ1_hyp : IsHyperbolicRealPoly (polyApplySeq (fun k => 1 / (Nat.factorial (2 * k) : ℝ)) P) := by
    let S₁ : ℕ → Polynomial ℝ := fun N => maloComp (evenCosPoly (d N)) P
    have hS_deg : ∀ N, (S₁ N).natDegree ≤ m := fun N =>
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [maloComp_coeff_eq, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    have hS_hyp : ∀ N, IsHyperbolicRealPoly (S₁ N) := fun N => by
      have hneN : S₁ N ≠ 0 := fun h0 => by
        have hc0 := congrArg (fun T : Polynomial ℝ => T.coeff m) h0
        rw [maloComp_coeff_eq, Polynomial.coeff_zero] at hc0
        exact mul_ne_zero ((hcos_props N).2.2 m le_rfl).ne' (Polynomial.leadingCoeff_ne_zero.mpr hP0) hc0
      exact maloComp_hyperbolic_of_allNeg (hcos_props N).1 hP (hcos_props N).2.1 hneN
    have hS_lim : ∀ k ≤ m, Tendsto (fun N => (S₁ N).coeff k) atTop
        (𝓝 ((polyApplySeq (fun j => 1 / (Nat.factorial (2 * j) : ℝ)) P).coeff k)) := fun k hk => by
      have hc_le : max k 1 ≤ c := max_le_max hk le_rfl
      simp_rw [S₁, maloComp_coeff_eq, polyApplySeq_coeff]
      exact (evenCosPoly_coeff_tendsto c k hc_le).mul_const (P.coeff k)
    exact hurwitz_poly_of_coeff_tendsto hS_deg hQ1_deg.2.le hQ1_deg.1 hS_lim (Eventually.of_forall hS_hyp)
  have hQ2_hyp : IsHyperbolicRealPoly (polyApplySeq (fun k => (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) P) := by
    let S₂ : ℕ → Polynomial ℝ := fun N => schurComp (evenCosPoly (d N)) P
    have hS_deg : ∀ N, (S₂ N).natDegree ≤ m := fun N =>
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [schurComp_coeff_eq, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    have hS_hyp : ∀ N, IsHyperbolicRealPoly (S₂ N) := fun N => by
      have hneN : S₂ N ≠ 0 := fun h0 => by
        have hc0 := congrArg (fun T : Polynomial ℝ => T.coeff m) h0
        rw [schurComp_coeff_eq, Polynomial.coeff_zero] at hc0
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
          ((hcos_props N).2.2 m le_rfl).ne') (Polynomial.leadingCoeff_ne_zero.mpr hP0) hc0
      exact schurComp_hyperbolic_of_allNeg (hcos_props N).1 hP (hcos_props N).2.1 hneN
    have hS_lim : ∀ k ≤ m, Tendsto (fun N => (S₂ N).coeff k) atTop
        (𝓝 ((polyApplySeq (fun j => (Nat.factorial j : ℝ) / (Nat.factorial (2 * j) : ℝ)) P).coeff k)) := fun k hk => by
      have hc_le : max k 1 ≤ c := max_le_max hk le_rfl
      simpa only [S₂, schurComp_coeff_eq, polyApplySeq_coeff, d, div_eq_mul_inv, one_mul, mul_one, mul_assoc] using
        ((evenCosPoly_coeff_tendsto c k hc_le).const_mul (Nat.factorial k : ℝ)).mul_const (P.coeff k)
    exact hurwitz_poly_of_coeff_tendsto hS_deg hQ2_deg.2.le hQ2_deg.1 hS_lim (Eventually.of_forall hS_hyp)
  exact ⟨⟨hQ1_hyp, hQ1_deg.2, hQ1_deg.1⟩, ⟨hQ2_hyp, hQ2_deg.2, hQ2_deg.1⟩⟩

end

#print axioms evenCosPoly_allNegRoots
#print axioms schurComp_hyperbolic_of_allNeg
#print axioms schurComp_hyperbolic_of_allPos
#print axioms invFactorial_preserves_hyperbolic
#print axioms maloComp_hyperbolic_of_allNeg
#print axioms maloComp_hyperbolic_of_allPos
#print axioms polyaSchur_invDoubleFact_and_factRatio_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.MaloSchurPolyaMultipliersEngine
