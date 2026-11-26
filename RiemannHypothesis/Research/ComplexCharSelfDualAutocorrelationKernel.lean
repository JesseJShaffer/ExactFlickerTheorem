module

public import RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
public import RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge

@[expose] public section

/-!
# `GRH22a.2` — Complex Non-Real Self-Dual Autocorrelation Kernel `Ψ_{χ ⊕ χ̄}` & Exact Bessel-`K₀` Series
For ANY conductor `q ≥ 2` and ANY primitive complex Dirichlet character `χ : DirichletCharacter ℂ q`
(real OR non-real): arithmetic divisor trace `a_k = Re(∑_{d ∣ k} χ(d) χ⁻¹(k / d))`, exact single-term
Bessel-`K₀` convolution, log-theta modularity, and exact Fubini–Tonelli Bessel-`K₀` autocorrelation identity.
-/

-- ============================================================================
-- SECTION 1: DEFINITIONS & SHARED ELEMENTARY SUMMABILITY HELPERS
-- ============================================================================

/-- Real self-dual divisor-pair trace `a_k(χ ⊕ χ⁻¹) = Re(∑_{d ∣ k} χ(d) χ⁻¹(k / d))`. -/
noncomputable def complexCharDivisorCoeff (q : ℕ) (χ : DirichletCharacter ℂ q) (k : ℕ) : ℝ :=
  (∑ d ∈ k.divisors, χ (d : ZMod q) * χ⁻¹ ((k / d : ℕ) : ZMod q)).re

/-- Log-time theta kernel `K_χ(v) = exp((1/2 + a) v) * Θ_χ(exp(2 v))` for any complex `χ`. -/
noncomputable def complexCharLogTheta (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) : ℂ :=
  ((Real.exp ((if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * v) : ℝ) : ℂ) *
    complexParityThetaKernel q χ (Real.exp (2 * v))

/-- Self-dual real Bessel-`K₀` autocorrelation kernel `Ψ_{χ ⊕ χ⁻¹}(u)` for ANY complex primitive
    character `χ : DirichletCharacter ℂ q` (`q ≥ 2`, real OR non-real!). -/
noncomputable def complexCharSelfDualKernel (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) : ℝ :=
  8 * Real.exp ((if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * u) *
    ∑' k : ℕ, complexCharDivisorCoeff q χ (k + 1) *
      ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
      besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)

/-- Exact Pólya–Jensen coefficient sequence `γ_n(χ ⊕ χ⁻¹)` of the self-dual pair `χ ⊕ χ⁻¹`. -/
noncomputable def complexCharSelfDualGamma (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * complexCharSelfDualKernel q χ u

private theorem inv_even_iff_even_q {q : ℕ} (χ : DirichletCharacter ℂ q) : χ⁻¹.Even ↔ χ.Even := by
  have hneg : χ⁻¹ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  rcases χ.even_or_odd with he | ho
  · have h1 : χ (-1 : ZMod q) = 1 := he; rw [h1, mul_one] at hneg; exact ⟨fun _ => he, fun _ => hneg⟩
  · have h1 : χ (-1 : ZMod q) = -1 := ho; rw [h1, mul_neg_one] at hneg
    have hinv : χ⁻¹ (-1 : ZMod q) = -1 := by linear_combination -hneg
    exact ⟨fun h => by change χ⁻¹ (-1 : ZMod q) = 1 at h; rw [hinv] at h; norm_num at h,
      fun he => (χ.not_even_and_odd ⟨he, ho⟩).elim⟩

private theorem theta_term_le_geo {a : ℕ} (ha : a ≤ 1) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ a * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
      (1 + 2 / t) * Real.exp (-(t / 2)) * (Real.exp (-(t / 2))) ^ m := by
  set x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hsplit : Real.exp (-t * x ^ 2) = Real.exp (-(t / 2) * x ^ 2) * Real.exp (-(t / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have ha_bd : x ^ a * Real.exp (-(t / 2) * x ^ 2) ≤ 1 + 2 / t := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · rw [pow_zero, one_mul]
      linarith [Real.exp_le_one_iff.mpr (show -(t / 2) * x ^ 2 ≤ 0 by nlinarith), (by positivity : 0 < 2 / t)]
    · rw [pow_one]
      have hx2 : x ≤ x ^ 2 := by dsimp only [x]; push_cast; nlinarith
      have hf := pow_mul_exp_neg_le_fact 1 (half_pos ht) (sq_nonneg x)
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hf
      have hdiv : 1 / (t / 2) = 2 / t := by field_simp [ht.ne']
      rw [hdiv] at hf
      linarith [(mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le).trans hf]
  have hgeo_step : Real.exp (-(t / 2) * x ^ 2) ≤ Real.exp (-(t / 2)) * (Real.exp (-(t / 2))) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : (m : ℝ) + 1 ≤ x ^ 2 := by dsimp only [x]; push_cast; nlinarith
    nlinarith
  rw [hsplit, ← mul_assoc, mul_assoc (1 + 2 / t)]
  exact mul_le_mul ha_bd hgeo_step (Real.exp_pos _).le (by positivity)

private theorem theta_abs_summable_and_bound {a : ℕ} (ha : a ≤ 1) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ a * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) ∧
    (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ a * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
      (1 + 2 / t) ^ 2 * Real.exp (-(t / 2)) := by
  have hgeo : Summable (fun m : ℕ => (Real.exp (-(t / 2))) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hts : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ a * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (theta_term_le_geo ha ht) (hgeo.mul_left _)
  refine ⟨hts, ?_⟩
  have hsum_le : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ a * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2)) ≤
      (1 + 2 / t) * Real.exp (-(t / 2)) * (1 - Real.exp (-(t / 2)))⁻¹ :=
    (Summable.tsum_le_tsum (theta_term_le_geo ha ht) hts (hgeo.mul_left _)).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))])
  have hinv_le : (1 - Real.exp (-(t / 2)))⁻¹ ≤ 1 + 2 / t := by
    have he_neg : Real.exp (-(t / 2)) ≤ 1 / (1 + t / 2) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (t / 2)])
    have hsub : (t / 2) / (1 + t / 2) ≤ 1 - Real.exp (-(t / 2)) := by
      have : 1 - 1 / (1 + t / 2) = (t / 2) / (1 + t / 2) := by field_simp [(by linarith : 1 + t / 2 ≠ 0)]; ring
      linarith
    have h2' : ((t / 2) / (1 + t / 2))⁻¹ = 1 + 2 / t := by field_simp [ht.ne']; ring
    linarith [inv_anti₀ (by positivity : 0 < (t / 2) / (1 + t / 2)) hsub]
  calc (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ a * Real.exp (-t * ((m + 1 : ℕ) : ℝ) ^ 2))
      ≤ (1 + 2 / t) * Real.exp (-(t / 2)) * (1 + 2 / t) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    _ = (1 + 2 / t) ^ 2 * Real.exp (-(t / 2)) := by ring

private theorem summable_pow_mul_exp_geo (d : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (Real.exp (-z₀)) ^ k) := by
  have hg : Summable (fun k : ℕ => (Real.exp (-(z₀ / 2))) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (hg.mul_left (((Nat.factorial d : ℝ) / (z₀ / 2) ^ d) * Real.exp (z₀ / 2)))
  have h1 := pow_mul_exp_neg_le_fact d (half_pos hz₀) (Nat.cast_nonneg (k + 1))
  have hrew : (Real.exp (-z₀)) ^ k = Real.exp (-(z₀ / 2) * ((k + 1 : ℕ) : ℝ)) *
      Real.exp (z₀ / 2) * (Real.exp (-(z₀ / 2))) ^ k := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hrew, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)

-- ============================================================================
-- SECTION 2: ARITHMETIC DIVISOR TRACE & SINGLE-TERM BESSEL CONVOLUTION
-- ============================================================================

/-- Exact arithmetic properties of `complexCharDivisorCoeff`:
    `a_1 = 1`, `|a_k| ≤ k`, and `(a_k : ℂ) = ∑_{d ∣ k} χ(d) χ⁻¹(k / d)` (zero imaginary part!). -/
theorem complexCharDivisorCoeff_props (q : ℕ) (χ : DirichletCharacter ℂ q) :
    complexCharDivisorCoeff q χ 1 = 1 ∧
    (∀ k : ℕ, |complexCharDivisorCoeff q χ k| ≤ (k : ℝ)) ∧
    (∀ k : ℕ, (complexCharDivisorCoeff q χ k : ℂ) =
      ∑ d ∈ k.divisors, χ (d : ZMod q) * χ⁻¹ ((k / d : ℕ) : ZMod q)) := by
  have h1 : complexCharDivisorCoeff q χ 1 = 1 := by unfold complexCharDivisorCoeff; simp
  have hbd : ∀ k : ℕ, |complexCharDivisorCoeff q χ k| ≤ (k : ℝ) := fun k => by
    unfold complexCharDivisorCoeff
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hcard : k.divisors.card ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · calc k.divisors.card ≤ (Finset.Icc 1 k).card := Finset.card_le_card fun d hd => by
              have ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hk, Nat.le_of_dvd hk hdvd⟩
          _ = k := by simp [Nat.card_Icc]
    calc ∑ d ∈ k.divisors, ‖χ (d : ZMod q) * χ⁻¹ ((k / d : ℕ) : ZMod q)‖
        ≤ ∑ _d ∈ k.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
          rw [norm_mul]; nlinarith [χ.norm_le_one (d : ZMod q), χ⁻¹.norm_le_one ((k / d : ℕ) : ZMod q),
            norm_nonneg (χ (d : ZMod q)), norm_nonneg (χ⁻¹ ((k / d : ℕ) : ZMod q))]
      _ = (k.divisors.card : ℝ) := by simp
      _ ≤ (k : ℝ) := by exact_mod_cast hcard
  have hreal : ∀ k : ℕ, (complexCharDivisorCoeff q χ k : ℂ) =
      ∑ d ∈ k.divisors, χ (d : ZMod q) * χ⁻¹ ((k / d : ℕ) : ZMod q) := fun k => by
    set S : ℂ := ∑ d ∈ k.divisors, χ (d : ZMod q) * χ⁻¹ ((k / d : ℕ) : ZMod q)
    have hdiv_mem : ∀ {d : ℕ}, d ∈ k.divisors → k / d ∈ k.divisors := fun hd =>
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), (Nat.mem_divisors.mp hd).2⟩
    have hconj : starRingEnd ℂ S = S := by
      dsimp only [S]; rw [map_sum]
      refine Finset.sum_bij (fun d _ => k / d) (fun _ hd => hdiv_mem hd) ?_ ?_ ?_
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
        have h2' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
        have hd_pos : 0 < k / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd₁).2)
          (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
        exact Nat.eq_of_mul_eq_mul_right hd_pos (by rw [h1', heq, h2'])
      · intro b hb
        exact ⟨k / b, hdiv_mem hb, Nat.div_div_self (Nat.dvd_of_mem_divisors hb) (Nat.mem_divisors.mp hb).2⟩
      · intro d hd
        rw [map_mul, ← char_inv_eq_conj χ d, char_inv_eq_conj χ (k / d), Complex.conj_conj,
          Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2, mul_comm]
    have him : S.im = 0 := by
      have h := congrArg Complex.im hconj; simp only [Complex.conj_im] at h; linarith
    unfold complexCharDivisorCoeff
    apply Complex.ext <;> simp [S, him]
  exact ⟨h1, hbd, hreal⟩

private theorem integral_affine_two_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (f : ℝ → E) :
    (∫ v : ℝ, f (2 * v + b)) = (1 / 2 : ℝ) • ∫ t : ℝ, f t := by
  have himg : (fun v : ℝ => 2 * v + b) '' (Set.univ : Set ℝ) = Set.univ := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨(t - b) / 2, by ring⟩
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := fun v : ℝ => 2 * v + b)
    (f' := fun _ => (2 : ℝ)) (g := f) MeasurableSet.univ
    (fun v _ => (((hasDerivAt_id v).const_mul 2).add_const b).congr_deriv (by ring) |>.hasDerivWithinAt)
    (fun _ _ _ _ hxy => by linarith)
  rw [himg, setIntegral_univ, setIntegral_univ] at h
  have h2 : (∫ v : ℝ, (2 : ℝ) • f (2 * v + b)) = ∫ t : ℝ, f t := by
    rw [h]; exact integral_congr_ae (Eventually.of_forall fun _ => by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  rw [integral_smul] at h2; rw [← h2, smul_smul]; norm_num

private theorem integral_even_eq_two_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (heven : ∀ t : ℝ, f (-t) = f t) :
    (∫ t : ℝ, f t) = (2 : ℝ) • ∫ t in Set.Ioi (0 : ℝ), f t := by
  have himg : (fun t : ℝ => -t) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun ⟨_, ht, hx⟩ => by linarith, fun hx => ⟨-x, by linarith, by ring⟩⟩
  have hIio : (∫ t in Set.Iio (0 : ℝ), f t) = ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun _ => (-1 : ℝ))
      measurableSet_Ioi (fun t _ => (hasDerivAt_neg t).hasDerivWithinAt) (fun _ _ _ _ hxy => by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [heven t]
  have hcompl : (∫ t : ℝ, f t) = ∫ t in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), f t := by
    have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [show (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) = {(0 : ℝ)}ᶜ by
        ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_singleton_iff, ne_iff_lt_or_gt]]
      exact MeasureTheory.ae_eq_univ.mpr (by simp)
    rw [← setIntegral_univ, setIntegral_congr_set hae.symm]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) := Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm h1 h2
  by_cases hint : IntegrableOn f (Set.Ioi 0)
  · have hint_iio : IntegrableOn f (Set.Iio 0) := by
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Iio 0)
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_zero]
      rw [hpre] at hcomp
      exact hcomp.mp (hint.congr_fun (fun t _ => (heven t).symm) measurableSet_Ioi)
    rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_iio hint, hIio, two_smul]
  · rw [integral_undef (fun hf => hint hf.integrableOn), integral_undef hint, smul_zero]

/-- **Exact Single-Term Bessel `K₀` Convolution Identity:** -/
theorem single_exp_besselK0_conv {c : ℝ} (hc : 0 < c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u : ℝ) :
    (∫ v : ℝ, Real.exp (-c * (m : ℝ) ^ 2 * Real.exp (2 * v) - c * (n : ℝ) ^ 2 * Real.exp (2 * (u - v)))) =
      besselK0 (2 * c * (m : ℝ) * (n : ℝ) * Real.exp u) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  set z : ℝ := 2 * c * (m : ℝ) * (n : ℝ) * Real.exp u
  set b : ℝ := -u + Real.log ((m : ℝ) / (n : ℝ))
  have hrewrite : ∀ v : ℝ,
      -c * (m : ℝ) ^ 2 * Real.exp (2 * v) - c * (n : ℝ) ^ 2 * Real.exp (2 * (u - v)) =
        -z * Real.cosh (2 * v + b) := fun v => by
    have hexp_pos : Real.exp (2 * v + b) = Real.exp (2 * v - u) * ((m : ℝ) / (n : ℝ)) := by
      dsimp only [b]
      rw [show 2 * v + (-u + Real.log ((m : ℝ) / (n : ℝ))) = (2 * v - u) + Real.log ((m : ℝ) / (n : ℝ)) by ring,
        Real.exp_add, Real.exp_log (div_pos hm_pos hn_pos)]
    have hexp_neg : Real.exp (-(2 * v + b)) = Real.exp (u - 2 * v) / ((m : ℝ) / (n : ℝ)) := by
      dsimp only [b]
      rw [show -(2 * v + (-u + Real.log ((m : ℝ) / (n : ℝ)))) = (u - 2 * v) - Real.log ((m : ℝ) / (n : ℝ)) by ring,
        Real.exp_sub, Real.exp_log (div_pos hm_pos hn_pos)]
    have he1 : Real.exp u * Real.exp (2 * v - u) = Real.exp (2 * v) := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp u * Real.exp (u - 2 * v) = Real.exp (2 * (u - v)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [z]
    rw [Real.cosh_eq, hexp_pos, hexp_neg]
    have ht1 : (2 * c * (m : ℝ) * (n : ℝ) * Real.exp u) * (Real.exp (2 * v - u) * ((m : ℝ) / (n : ℝ))) / 2 =
        c * (m : ℝ) ^ 2 * Real.exp (2 * v) := by
      rw [show (2 * c * (m : ℝ) * (n : ℝ) * Real.exp u) * (Real.exp (2 * v - u) * ((m : ℝ) / (n : ℝ))) / 2 =
        ((2 * c * (m : ℝ) * (n : ℝ)) * ((m : ℝ) / (n : ℝ)) / 2) * (Real.exp u * Real.exp (2 * v - u)) by ring,
        he1, show (2 * c * (m : ℝ) * (n : ℝ)) * ((m : ℝ) / (n : ℝ)) / 2 = c * (m : ℝ) ^ 2 by field_simp [hn_pos.ne']]
    have ht2 : (2 * c * (m : ℝ) * (n : ℝ) * Real.exp u) * (Real.exp (u - 2 * v) / ((m : ℝ) / (n : ℝ))) / 2 =
        c * (n : ℝ) ^ 2 * Real.exp (2 * (u - v)) := by
      rw [show (2 * c * (m : ℝ) * (n : ℝ) * Real.exp u) * (Real.exp (u - 2 * v) / ((m : ℝ) / (n : ℝ))) / 2 =
        ((2 * c * (m : ℝ) * (n : ℝ)) / ((m : ℝ) / (n : ℝ)) / 2) * (Real.exp u * Real.exp (u - 2 * v)) by ring,
        he2, show (2 * c * (m : ℝ) * (n : ℝ)) / ((m : ℝ) / (n : ℝ)) / 2 = c * (n : ℝ) ^ 2 by field_simp [hm_pos.ne', hn_pos.ne']]
    linear_combination ht1 + ht2
  simp_rw [hrewrite]
  rw [integral_affine_two_add b (fun t => Real.exp (-z * Real.cosh t)),
    integral_even_eq_two_Ioi (fun t => by rw [Real.cosh_neg]), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  rfl

-- ============================================================================
-- SECTION 3: LOG-THETA MODULARITY & EXACT BESSEL-`K₀` AUTOCORRELATION KERNEL
-- ============================================================================

private theorem complexParityThetaKernel_eq_two_tsum_nat {q : ℕ} (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) {t : ℝ} (ht : 0 < t) :
    complexParityThetaKernel q χ t =
      2 * ∑' m : ℕ, χ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) := by
  have hχ0 : χ (0 : ZMod q) = 0 := χ.map_zero' (by lia)
  set c_t : ℝ := Real.pi * t / (q : ℝ)
  have hct_pos : 0 < c_t := by dsimp only [c_t]; positivity
  have hfold : ∀ (f : ℤ → ℂ), f 0 = 0 → (∀ n : ℤ, f (-n) = f n) →
      Summable (fun m : ℕ => f (m + 1 : ℕ)) →
      (∑' n : ℤ, f n) = 2 * ∑' m : ℕ, f (m + 1 : ℕ) := fun f hf0 hfev hsm => by
    have hsumZ : Summable f := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable (fun n : ℕ => f (n : ℤ)) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add] using hsm)
      exact ⟨hnat, hnat.congr fun n => (hfev (n : ℤ)).symm⟩
    rw [tsum_int_eq_zero_add_tsum_pnat hsumZ, hf0, zero_add]
    have hneg_eq : (∑' n : ℕ+, f (-(n : ℤ))) = ∑' n : ℕ+, f (n : ℤ) := tsum_congr fun n => hfev (n : ℤ)
    rw [hneg_eq, ← two_mul]
    congr 1; exact (Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ => f (n : ℤ))).symm
  rcases χ.even_or_odd with he | ho
  · unfold complexParityThetaKernel; simp only [he, ↓reduceIte, pow_zero, mul_one]
    have hres := hfold (fun n : ℤ => χ (n : ZMod q) *
        Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))))
      (by simp [hχ0]) (fun n => by
        have hne : χ ((-n : ℤ) : ZMod q) = χ (n : ZMod q) := by
          rw [Int.cast_neg, show -(n : ZMod q) = (-1 : ZMod q) * (n : ZMod q) by ring, map_mul, (he : χ (-1 : ZMod q) = 1), one_mul]
        rw [hne]; push_cast; ring_nf)
      (Summable.of_norm_bounded (theta_abs_summable_and_bound (a := 0) (by norm_num) hct_pos).1 fun m => by
        rw [norm_mul, Complex.norm_exp, pow_zero, one_mul,
          show -((Real.pi : ℂ) * (((m + 1 : ℕ) : ℤ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) =
            ((-c_t * ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by dsimp only [c_t]; push_cast; ring, Complex.ofReal_re]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (χ.norm_le_one _))
    rw [hres]; congr 1; exact tsum_congr fun m => by push_cast; ring
  · unfold complexParityThetaKernel; simp only [ho.not_even, ↓reduceIte, pow_one]
    have hres := hfold (fun n : ℤ => χ (n : ZMod q) * (n : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))))
      (by simp [hχ0]) (fun n => by
        have hno : χ ((-n : ℤ) : ZMod q) = -χ (n : ZMod q) := by
          rw [Int.cast_neg, show -(n : ZMod q) = (-1 : ZMod q) * (n : ZMod q) by ring, map_mul, (ho : χ (-1 : ZMod q) = -1), neg_one_mul]
        rw [hno]; push_cast; ring_nf)
      (Summable.of_norm_bounded (theta_abs_summable_and_bound (a := 1) le_rfl hct_pos).1 fun m => by
        rw [norm_mul, norm_mul, Complex.norm_exp, pow_one,
          show -((Real.pi : ℂ) * (((m + 1 : ℕ) : ℤ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) =
            ((-c_t * ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by dsimp only [c_t]; push_cast; ring,
          Complex.ofReal_re, Complex.norm_intCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (χ.norm_le_one _)) (Real.exp_pos _).le)
    rw [hres]; congr 1; exact tsum_congr fun m => by push_cast; ring

private theorem tsum_prod_eq_tsum_divisors {g : ℕ × ℕ → ℂ} (hg : Summable (fun p : ℕ × ℕ => ‖g p‖)) :
    (∑' p : ℕ × ℕ, g p) = ∑' k : ℕ, ∑ d ∈ (k + 1).divisors, g (d - 1, (k + 1) / d - 1) := by
  let S : ℕ → ℂ := fun k => ∑ d ∈ (k + 1).divisors, g (d - 1, (k + 1) / d - 1)
  have hbi_eq : ∀ {α : Type} [AddCommMonoid α] (f : ℕ × ℕ → α) (N : ℕ),
      ∑ k ∈ Finset.range N, ∑ d ∈ (k + 1).divisors, f (d - 1, (k + 1) / d - 1) =
        ∑ p ∈ (Finset.range N).biUnion (fun k => (k + 1).divisors.image fun d => (d - 1, (k + 1) / d - 1)), f p := fun f N => by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image]
      intro d₁ hd₁ d₂ hd₂ hpair
      have h1 : d₁ - 1 = d₂ - 1 := congrArg Prod.fst hpair
      have := Nat.pos_of_mem_divisors hd₁; have := Nat.pos_of_mem_divisors hd₂; lia
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨d₂, hd₂, hpair⟩ := Finset.mem_image.mp hp2
      have hfst : d₂ - 1 = d₁ - 1 := congrArg Prod.fst hpair
      have hsnd : (k₂ + 1) / d₂ - 1 = (k₁ + 1) / d₁ - 1 := congrArg Prod.snd hpair
      have hp1' := Nat.pos_of_mem_divisors hd₁; have hp2' := Nat.pos_of_mem_divisors hd₂
      have hq1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k₁) (Nat.dvd_of_mem_divisors hd₁)) hp1'
      have hq2 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k₂) (Nat.dvd_of_mem_divisors hd₂)) hp2'
      have hm1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have hm2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hd_eq : d₁ = d₂ := by lia
      have hq_eq : (k₁ + 1) / d₁ = (k₂ + 1) / d₂ := by lia
      rw [hq_eq, hd_eq] at hm1; lia
  have hS_norm : Summable (fun k : ℕ => ‖S k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sum_le _ _)
      (summable_of_sum_range_le (c := ∑' p : ℕ × ℕ, ‖g p‖)
        (fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun N => by
          rw [hbi_eq (fun p => ‖g p‖) N]; exact hg.sum_le_tsum _ (fun _ _ => norm_nonneg _))
  have hS_hasSum : HasSum S (∑' p : ℕ × ℕ, g p) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hS_norm, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hg.hasSum (ε / 2) (half_pos hε))
    refine ⟨F₀.sup (fun p => (p.1 + 1) * (p.2 + 1)), fun N hN => ?_⟩
    set F_N := (Finset.range N).biUnion (fun k => (k + 1).divisors.image fun d => (d - 1, (k + 1) / d - 1))
    have hF₀_sub : F₀ ⊆ F_N := fun p hp => by
      have hle : (p.1 + 1) * (p.2 + 1) ≤ N := le_trans (Finset.le_sup (f := fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1)) hp) hN
      have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := by nlinarith
      refine Finset.mem_biUnion.mpr ⟨(p.1 + 1) * (p.2 + 1) - 1, Finset.mem_range.mpr (by lia), ?_⟩
      refine Finset.mem_image.mpr ⟨p.1 + 1, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hpos]; exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, by lia⟩
      · rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel_left _ (Nat.succ_pos p.1)]; ext <;> simp
    rw [show ∑ k ∈ Finset.range N, S k = ∑ p ∈ F_N, g p from hbi_eq g N, dist_eq_norm]
    have htsum_diff : (∑ p ∈ F_N, g p) - (∑' p : ℕ × ℕ, g p) = -(∑' p : ↑(↑F_N : Set (ℕ × ℕ))ᶜ, g p.1) := by
      linear_combination (Summable.of_norm hg).sum_add_tsum_compl (s := F_N)
    rw [htsum_diff, norm_neg]
    have hle1 := norm_tsum_le_tsum_norm (hg.comp_injective (Subtype.val_injective (p := fun x : ℕ × ℕ => x ∈ (↑F_N : Set (ℕ × ℕ))ᶜ)))
    have hnorm_sp := hg.sum_add_tsum_compl (s := F_N)
    have hdist_F := hF₀ F_N hF₀_sub
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hg.sum_le_tsum F_N (fun _ _ => norm_nonneg _)]), neg_sub] at hdist_F
    linarith
  exact hS_hasSum.tsum_eq.symm

private theorem theta_complex_term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) {t : ℝ} (m : ℕ) :
    ‖χ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((t : ℝ) : ℂ) / (q : ℂ)))‖ ≤
      ((m + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        Real.exp (-(Real.pi * t / (q : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [norm_mul, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),
    show -((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) =
      ((-(Real.pi * t / (q : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)) (Real.exp_pos _).le

private theorem divisor_bessel_term_le {q : ℕ} (hq2 : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    {z₀ u : ℝ} (hz₀ : 0 < z₀) (hz_ge : z₀ ≤ 2 * (Real.pi / (q : ℝ)) * Real.exp u) (k : ℕ) :
    |complexCharDivisorCoeff q χ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)| ≤
      besselK0 (2 * (Real.pi / (q : ℝ)) * Real.exp u) * (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ k) := by
  set z : ℝ := 2 * (Real.pi / (q : ℝ)) * Real.exp u
  have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hz_ge
  have harg_pos : 0 < 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia); positivity
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) by positivity),
    abs_of_pos (besselK0_pos_and_derivs harg_pos).1]
  have ha_pow : ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    split_ifs
    · rw [pow_zero]; push_cast; linarith
    · rw [pow_one]
  have hsc := (besselK0_scale_ratio_bounds (a := ((k + 1 : ℕ) : ℝ)) (z := z) (by push_cast; linarith) hz_pos).1
  rw [show ((k + 1 : ℕ) : ℝ) * z = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u by dsimp only [z]; ring] at hsc
  have hek : Real.exp (-(((k + 1 : ℕ) : ℝ) - 1) * z) ≤ (Real.exp (-z₀)) ^ k := by
    rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
    rw [show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod_c : |complexCharDivisorCoeff q χ (k + 1)| * ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul ((complexCharDivisorCoeff_props q χ).2.1 (k + 1)) ha_pow (by positivity) (by positivity)
  calc |complexCharDivisorCoeff q χ (k + 1)| * ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)
      ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * ((Real.exp (-z₀)) ^ k * besselK0 z) :=
        mul_le_mul hprod_c (hsc.trans (mul_le_mul_of_nonneg_right hek (besselK0_pos_and_derivs hz_pos).1.le))
          (besselK0_pos_and_derivs harg_pos).1.le (by positivity)
    _ = besselK0 z * (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ k) := by ring

/-- Modularity, Schwarz conjugation, continuity, and super-exponential decay of `complexCharLogTheta`. -/
theorem complexCharLogTheta_feq_and_bound {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    (∀ v : ℝ, complexCharLogTheta q χ (-v) = χ.rootNumber * complexCharLogTheta q χ⁻¹ v) ∧
    (∀ v : ℝ, starRingEnd ℂ (complexCharLogTheta q χ v) = complexCharLogTheta q χ⁻¹ v) ∧
    Continuous (complexCharLogTheta q χ) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ,
      ‖complexCharLogTheta q χ v‖ ≤
        C * Real.exp ((3 / 2 : ℝ) * |v| - (Real.pi / (2 * (q : ℝ))) * Real.exp (2 * |v|))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia)
  have hinv_ev := inv_even_iff_even_q χ
  have hfeq : ∀ v : ℝ, complexCharLogTheta q χ (-v) = χ.rootNumber * complexCharLogTheta q χ⁻¹ v := fun v => by
    unfold complexCharLogTheta; simp only [hinv_ev]
    have hfe := (complexParityThetaKernel_feq_and_rootNumber_norm hprim).1 (t := Real.exp (2 * v)) (Real.exp_pos _)
    have hexp_inv : 1 / Real.exp (2 * v) = Real.exp (2 * -v) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
    rw [hexp_inv] at hfe; rw [hfe]
    have hpow : (Real.exp (2 * v)) ^ (if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) =
        Real.exp ((if χ.Even then (1 : ℝ) else 3) * v) := by
      rw [← Real.exp_mul]; split_ifs <;> congr 1 <;> ring
    rw [hpow]
    have hmulC : ((Real.exp ((if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * -v) : ℝ) : ℂ) *
        ((Real.exp ((if χ.Even then (1 : ℝ) else 3) * v) : ℝ) : ℂ) =
        ((Real.exp ((if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * v) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; split_ifs <;> ring
    linear_combination χ.rootNumber * complexParityThetaKernel q χ⁻¹ (Real.exp (2 * v)) * hmulC
  have hconj : ∀ v : ℝ, starRingEnd ℂ (complexCharLogTheta q χ v) = complexCharLogTheta q χ⁻¹ v := fun v => by
    unfold complexCharLogTheta; simp only [hinv_ev, map_mul, Complex.conj_ofReal]; congr 1
    rw [complexParityThetaKernel_eq_two_tsum_nat hq2 χ (Real.exp_pos _),
      complexParityThetaKernel_eq_two_tsum_nat hq2 χ⁻¹ (Real.exp_pos _)]
    simp only [hinv_ev, map_mul, map_ofNat]; congr 1
    set t : ℝ := Real.pi * Real.exp (2 * v) / (q : ℝ)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have hsm : Summable (fun m : ℕ => χ ((m + 1 : ℕ) : ZMod q) *
        (((m + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((Real.exp (2 * v) : ℝ) : ℂ) / (q : ℂ)))) :=
      Summable.of_norm_bounded (theta_abs_summable_and_bound (a := if χ.Even then 0 else 1) (by split_ifs <;> norm_num) ht_pos).1
        (theta_complex_term_norm_le χ)
    have hmap := (hsm.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
    change (starRingEnd ℂ).toAddMonoidHom _ = _
    rw [← hmap]
    refine tsum_congr fun m => ?_
    change starRingEnd ℂ _ = _
    rw [map_mul, map_mul, ← char_inv_eq_conj χ (m + 1), map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [show -((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((Real.exp (2 * v) : ℝ) : ℂ) / (q : ℂ)) =
      ((-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) / (q : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      Complex.conj_ofReal]
  have hbd_nn : ∀ (ψ : DirichletCharacter ℂ q) (v : ℝ), 0 ≤ v →
      ‖complexCharLogTheta q ψ v‖ ≤
        2 * (1 + 2 * (q : ℝ) / Real.pi) ^ 2 *
          Real.exp ((3 / 2 : ℝ) * v - (Real.pi / (2 * (q : ℝ))) * Real.exp (2 * v)) := fun ψ v hv => by
    unfold complexCharLogTheta
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      complexParityThetaKernel_eq_two_tsum_nat hq2 ψ (Real.exp_pos _), norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    set t : ℝ := Real.pi * Real.exp (2 * v) / (q : ℝ)
    have ht_ge : Real.pi / (q : ℝ) ≤ t := by
      dsimp only [t]; rw [div_le_div_iff_of_pos_right hq_pos]; nlinarith [Real.pi_pos, Real.one_le_exp (show 0 ≤ 2 * v by linarith)]
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
    have hsm_abs := theta_abs_summable_and_bound (a := if ψ.Even then 0 else 1) (by split_ifs <;> norm_num) ht_pos
    have hsm_n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (theta_complex_term_norm_le ψ) hsm_abs.1
    have hnorm_ts : ‖∑' m : ℕ, ψ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ (if ψ.Even then 0 else 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((Real.exp (2 * v) : ℝ) : ℂ) / (q : ℂ)))‖ ≤
        (1 + 2 / t) ^ 2 * Real.exp (-(t / 2)) :=
      ((norm_tsum_le_tsum_norm hsm_n).trans (Summable.tsum_le_tsum (theta_complex_term_norm_le ψ) hsm_n hsm_abs.1)).trans hsm_abs.2
    have h2t : 1 + 2 / t ≤ 1 + 2 * (q : ℝ) / Real.pi := by
      have hdiv : 2 / t ≤ 2 / (Real.pi / (q : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) ht_ge
      have heq : 2 / (Real.pi / (q : ℝ)) = 2 * (q : ℝ) / Real.pi := by field_simp [hq_pos.ne', Real.pi_pos.ne']
      linarith
    have ha_exp : Real.exp ((if ψ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * v) ≤ Real.exp ((3 / 2 : ℝ) * v) :=
      Real.exp_le_exp.mpr (by split_ifs <;> nlinarith)
    have hsq_le : (1 + 2 / t) ^ 2 ≤ (1 + 2 * (q : ℝ) / Real.pi) ^ 2 := by nlinarith [show 0 ≤ 1 + 2 / t by positivity]
    have hmul_exp : Real.exp ((3 / 2 : ℝ) * v) * Real.exp (-(t / 2)) =
        Real.exp ((3 / 2 : ℝ) * v - (Real.pi / (2 * (q : ℝ))) * Real.exp (2 * v)) := by
      rw [← Real.exp_add]; dsimp only [t]; congr 1; ring
    calc Real.exp ((if ψ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * v) * (2 * _)
        ≤ Real.exp ((3 / 2 : ℝ) * v) * (2 * ((1 + 2 / t) ^ 2 * Real.exp (-(t / 2)))) := by gcongr
      _ ≤ Real.exp ((3 / 2 : ℝ) * v) * (2 * ((1 + 2 * (q : ℝ) / Real.pi) ^ 2 * Real.exp (-(t / 2)))) := by gcongr
      _ = 2 * (1 + 2 * (q : ℝ) / Real.pi) ^ 2 * (Real.exp ((3 / 2 : ℝ) * v) * Real.exp (-(t / 2))) := by ring
      _ = _ := by rw [hmul_exp]
  have hcont : Continuous (complexCharLogTheta q χ) := by
    refine continuous_iff_continuousAt.mpr fun v₀ => ?_
    unfold complexCharLogTheta
    refine ContinuousAt.mul (by fun_prop) ?_
    rw [show (fun v => complexParityThetaKernel q χ (Real.exp (2 * v))) =
        fun v => 2 * ∑' m : ℕ, χ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ (if χ.Even then 0 else 1) : ℂ) *
          Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((Real.exp (2 * v) : ℝ) : ℂ) / (q : ℂ))) from
      funext fun v => complexParityThetaKernel_eq_two_tsum_nat hq2 χ (Real.exp_pos _)]
    refine ContinuousAt.mul continuousAt_const ?_
    set t₀ : ℝ := Real.pi * Real.exp (2 * (v₀ - 1)) / (q : ℝ)
    have ht₀ : 0 < t₀ := by dsimp only [t₀]; positivity
    have hcont_on : ContinuousOn (fun v : ℝ => ∑' m : ℕ, χ ((m + 1 : ℕ) : ZMod q) *
        (((m + 1 : ℕ) : ℝ) ^ (if χ.Even then 0 else 1) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((Real.exp (2 * v) : ℝ) : ℂ) / (q : ℂ))))
        (Metric.ball v₀ 1) := by
      refine continuousOn_tsum (u := fun m : ℕ => ((1 + 2 / t₀) * Real.exp (-(t₀ / 2))) * (Real.exp (-(t₀ / 2))) ^ m)
        (fun m => (by fun_prop : Continuous _).continuousOn)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _)
        (fun m v hv => ?_)
      have hv_ge : v₀ - 1 ≤ v := by linarith [(abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hv)).1]
      have ht_ge : t₀ ≤ Real.pi * Real.exp (2 * v) / (q : ℝ) := by dsimp only [t₀]; gcongr
      exact (theta_complex_term_norm_le χ m).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)])) (by positivity)).trans
        (theta_term_le_geo (by split_ifs <;> norm_num) ht₀ m))
    exact hcont_on.continuousAt (Metric.ball_mem_nhds v₀ zero_lt_one)
  refine ⟨hfeq, hconj, hcont, 2 * (1 + 2 * (q : ℝ) / Real.pi) ^ 2, by positivity, fun v => ?_⟩
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]; exact hbd_nn χ v hv
  · rw [abs_of_nonpos hv]
    have hnorm := congrArg norm (hfeq (-v))
    rw [neg_neg, norm_mul, (complexParityThetaKernel_feq_and_rootNumber_norm hprim).2.2.2.1, one_mul] at hnorm
    rw [hnorm]; exact hbd_nn χ⁻¹ (-v) (by linarith)

/-- **`GRH22a.2a` (Exact Bessel-`K₀` Autocorrelation Identity, Evenness, Continuity & Decay):** -/
theorem complexCharSelfDualKernel_eq_conv_and_even {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    (∀ u : ℝ, 2 * (∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) =
      (complexCharSelfDualKernel q χ u : ℂ)) ∧
    (∀ u : ℝ, complexCharSelfDualKernel q χ (-u) = complexCharSelfDualKernel q χ u) ∧
    Continuous (complexCharSelfDualKernel q χ) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      |complexCharSelfDualKernel q χ u| ≤ C * Real.exp ((3 / 2 : ℝ) * u - (Real.pi / (q : ℝ)) * Real.exp u)) := by
  have hinv_ev := inv_even_iff_even_q χ
  set aN : ℕ := if χ.Even then 0 else 1
  set aR : ℝ := if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)
  set c : ℝ := Real.pi / (q : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have ha_le : aN ≤ 1 := by dsimp only [aN]; split_ifs <;> norm_num
  have hconv : ∀ u : ℝ, 2 * (∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) =
      (complexCharSelfDualKernel q χ u : ℂ) := by
    intro u
    let term : ℕ × ℕ → ℝ → ℂ := fun p v =>
      χ ((p.1 + 1 : ℕ) : ZMod q) * χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q) *
        ((((p.1 + 1 : ℕ) : ℝ) ^ aN * ((p.2 + 1 : ℕ) : ℝ) ^ aN : ℝ) : ℂ) *
        ((Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) -
          c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ)
    let bound : ℕ × ℕ → ℝ → ℝ := fun p v =>
      (((p.1 + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v))) *
      (((p.2 + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))))
    have hbound_sum : ∀ v : ℝ, Summable (fun p : ℕ × ℕ => bound p v) ∧
        (∑' p : ℕ × ℕ, bound p v) =
          (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v))) *
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)))) := fun v => by
      have hs : ∀ w : ℝ, Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w))) := fun w =>
        (theta_abs_summable_and_bound ha_le (t := c * Real.exp (2 * w)) (by positivity)).1.congr fun _ => by congr 2; ring
      exact ⟨(hs v).mul_of_nonneg (hs (u - v)) (fun _ => by positivity) (fun _ => by positivity),
        (tsum_mul_tsum_of_summable_norm ((hs v).congr fun _ => (Real.norm_of_nonneg (by positivity)).symm)
          ((hs (u - v)).congr fun _ => (Real.norm_of_nonneg (by positivity)).symm)).symm⟩
    have hbound_int : Integrable (fun v : ℝ => ∑' p : ℕ × ℕ, bound p v) := by
      set c_u : ℝ := min (c / 2) ((c / 2) * Real.exp (2 * u))
      have hcu_pos : 0 < c_u := by dsimp only [c_u]; positivity
      obtain ⟨M, _, hM_bd⟩ := double_exp_dom_exp hcu_pos 8
      set K_u : ℝ := (1 + 2 / c) ^ 2 * (1 + 2 / (c * Real.exp (2 * u))) ^ 2 * M
      have hdom_int : Integrable (fun v : ℝ => K_u * Real.exp (-|v|)) := by
        simpa using (integrable_and_integral_abs_pow_exp_neg 0 zero_lt_one).2.2.1.const_mul K_u
      refine hdom_int.mono' (AEStronglyMeasurable.tsum fun p => (by fun_prop : Continuous (bound p)).aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_)
      rw [(hbound_sum v).2, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tsum_nonneg fun _ => by positivity) (tsum_nonneg fun _ => by positivity))]
      have h1 := (theta_abs_summable_and_bound ha_le (t := c * Real.exp (2 * v)) (by positivity)).2
      have h2 := (theta_abs_summable_and_bound ha_le (t := c * Real.exp (2 * (u - v))) (by positivity)).2
      have hrew_s : ∀ w : ℝ, (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w))) =
          ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ aN * Real.exp (-(c * Real.exp (2 * w)) * ((m + 1 : ℕ) : ℝ) ^ 2) := fun _ =>
        tsum_congr fun _ => by congr 2; ring
      rw [hrew_s v, hrew_s (u - v)]
      have hmul_b : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ aN * Real.exp (-(c * Real.exp (2 * v)) * ((m + 1 : ℕ) : ℝ) ^ 2)) *
            (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ aN * Real.exp (-(c * Real.exp (2 * (u - v))) * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
          (1 + 2 / (c * Real.exp (2 * v))) ^ 2 * (1 + 2 / (c * Real.exp (2 * (u - v)))) ^ 2 *
            Real.exp (-(c / 2) * Real.exp (2 * v) - (c / 2) * Real.exp (2 * (u - v))) :=
        (mul_le_mul h1 h2 (tsum_nonneg fun _ => by positivity) (by positivity)).trans_eq (by
          have hexp : Real.exp (-(c * Real.exp (2 * v) / 2)) * Real.exp (-(c * Real.exp (2 * (u - v)) / 2)) =
              Real.exp (-(c / 2) * Real.exp (2 * v) - (c / 2) * Real.exp (2 * (u - v))) := by rw [← Real.exp_add]; congr 1; ring
          rw [← hexp]; ring)
      refine hmul_b.trans ?_
      have hsq_b : ∀ {a x : ℝ}, 0 < a → (1 + 2 / (a * Real.exp x)) ^ 2 ≤ (1 + 2 / a) ^ 2 * Real.exp (2 * |x|) := fun {a x} ha => by
        have h1' : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
        have h2' : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [neg_le_abs x])
        have hdiv : 2 / (a * Real.exp x) = (2 / a) * Real.exp (-x) := by
          rw [Real.exp_neg]; field_simp [ha.ne', (Real.exp_pos x).ne']
        have hb : 1 + 2 / (a * Real.exp x) ≤ (1 + 2 / a) * Real.exp |x| := by rw [hdiv]; nlinarith [show 0 < 2 / a by positivity]
        have h := sq_le_sq' (by nlinarith [show 0 ≤ 1 + 2 / (a * Real.exp x) by positivity]) hb
        rw [mul_pow, ← Real.exp_natCast_mul] at h; simpa using h
      have hsq1 : (1 + 2 / (c * Real.exp (2 * v))) ^ 2 ≤ (1 + 2 / c) ^ 2 * Real.exp (4 * |v|) := by
        simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc, show (2 : ℝ) * (2 * |v|) = 4 * |v| by ring] using
          hsq_b hc_pos (x := 2 * v)
      have hsq2 : (1 + 2 / (c * Real.exp (2 * (u - v)))) ^ 2 ≤ (1 + 2 / (c * Real.exp (2 * u))) ^ 2 * Real.exp (4 * |v|) := by
        have hr : c * Real.exp (2 * (u - v)) = (c * Real.exp (2 * u)) * Real.exp (-(2 * v)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hr]
        simpa [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) * (2 * |v|) = 4 * |v| by ring] using
          hsq_b (by positivity : 0 < c * Real.exp (2 * u)) (x := -(2 * v))
      have hexp_le : Real.exp (-(c / 2) * Real.exp (2 * v) - (c / 2) * Real.exp (2 * (u - v))) ≤
          Real.exp (-c_u * Real.exp (2 * |v|)) := by
        refine Real.exp_le_exp.mpr ?_
        rcases le_total 0 v with hv | hv
        · rw [abs_of_nonneg hv]; nlinarith [min_le_left (c / 2) ((c / 2) * Real.exp (2 * u)), Real.exp_pos (2 * v), Real.exp_pos (2 * (u - v))]
        · rw [abs_of_nonpos hv]
          have heq : (c / 2) * Real.exp (2 * (u - v)) = ((c / 2) * Real.exp (2 * u)) * Real.exp (2 * -v) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [heq]; nlinarith [min_le_right (c / 2) ((c / 2) * Real.exp (2 * u)), Real.exp_pos (2 * v), Real.exp_pos (2 * -v)]
      have hcomb := mul_le_mul (mul_le_mul hsq1 hsq2 (by positivity) (by positivity)) hexp_le (by positivity) (by positivity)
      refine hcomb.trans ?_
      have he8 : Real.exp (4 * |v|) * Real.exp (4 * |v|) * Real.exp (-c_u * Real.exp (2 * |v|)) =
          Real.exp (8 * |v| - c_u * Real.exp (2 * |v|)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (1 + 2 / c) ^ 2 * Real.exp (4 * |v|) * ((1 + 2 / (c * Real.exp (2 * u))) ^ 2 * Real.exp (4 * |v|)) *
            Real.exp (-c_u * Real.exp (2 * |v|))
          = (1 + 2 / c) ^ 2 * (1 + 2 / (c * Real.exp (2 * u))) ^ 2 *
            Real.exp (8 * |v| - c_u * Real.exp (2 * |v|)) := by rw [← he8]; ring
        _ ≤ (1 + 2 / c) ^ 2 * (1 + 2 / (c * Real.exp (2 * u))) ^ 2 * (M * Real.exp (-|v|)) :=
            mul_le_mul_of_nonneg_left (hM_bd |v| (abs_nonneg v)) (by positivity)
        _ = K_u * Real.exp (-|v|) := by dsimp only [K_u]; ring
    have hpt_sum : ∀ v : ℝ, HasSum (fun p : ℕ × ℕ => term p v)
        ((1 / 4 : ℂ) * ((Real.exp (-(aR * u)) : ℝ) : ℂ) *
          (complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v))) := fun v => by
      let f1 : ℕ → ℂ := fun m => χ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ aN : ℂ) *
          ((Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) : ℝ) : ℂ)
      let f2 : ℕ → ℂ := fun n => χ⁻¹ ((n + 1 : ℕ) : ZMod q) * (((n + 1 : ℕ) : ℝ) ^ aN : ℂ) *
          ((Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ)
      have hs_fn : ∀ (ψ : DirichletCharacter ℂ q) (w : ℝ),
          Summable (fun m : ℕ => ‖ψ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ aN : ℂ) *
            ((Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w)) : ℝ) : ℂ)‖) := fun ψ w => by
        have hdom : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ aN * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w))) :=
          (theta_abs_summable_and_bound ha_le (t := c * Real.exp (2 * w)) (by positivity)).1.congr fun _ => by congr 2; ring
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)) (Real.exp_pos _).le
      have hs1_n : Summable (fun m : ℕ => ‖f1 m‖) := hs_fn χ v
      have hs2_n : Summable (fun n : ℕ => ‖f2 n‖) := hs_fn χ⁻¹ (u - v)
      have hprod_sum : Summable (fun p : ℕ × ℕ => f1 p.1 * f2 p.2) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_mul_le _ _)
          (hs1_n.mul_of_nonneg hs2_n (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)))
      have hprod : HasSum (fun p : ℕ × ℕ => f1 p.1 * f2 p.2) ((∑' m, f1 m) * (∑' n, f2 n)) := by
        rw [tsum_mul_tsum_of_summable_norm hs1_n hs2_n]; exact hprod_sum.hasSum
      have hval : (∑' m : ℕ, f1 m) * (∑' n : ℕ, f2 n) =
          (1 / 4 : ℂ) * ((Real.exp (-(aR * u)) : ℝ) : ℂ) *
            (complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) := by
        dsimp only [f1, f2]; unfold complexCharLogTheta
        rw [complexParityThetaKernel_eq_two_tsum_nat hq2 χ (Real.exp_pos _),
          complexParityThetaKernel_eq_two_tsum_nat hq2 χ⁻¹ (Real.exp_pos _)]
        simp only [hinv_ev]
        have he_rew : ∀ (w : ℝ) (m : ℕ), Complex.exp (-((Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) ^ 2 * ((Real.exp (2 * w) : ℝ) : ℂ) / (q : ℂ))) =
            ((Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w)) : ℝ) : ℂ) := fun w m => by
          rw [show ((Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w)) : ℝ) : ℂ) =
            Complex.exp ((-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * w) : ℝ) : ℂ) from Complex.ofReal_exp _]
          congr 1; dsimp only [c]; push_cast; ring
        simp_rw [he_rew]
        have hexp_cancel : ((Real.exp (-(aR * u)) : ℝ) : ℂ) * ((Real.exp (aR * v) : ℝ) : ℂ) *
            ((Real.exp (aR * (u - v)) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
            show -(aR * u) + aR * v + aR * (u - v) = 0 by ring, Real.exp_zero, Complex.ofReal_one]
        change _ = (1 / 4 : ℂ) * ((Real.exp (-(aR * u)) : ℝ) : ℂ) *
          (((Real.exp (aR * v) : ℝ) : ℂ) * (2 * _) * (((Real.exp (aR * (u - v)) : ℝ) : ℂ) * (2 * _)))
        linear_combination -(∑' m : ℕ, χ ((m + 1 : ℕ) : ZMod q) * (((m + 1 : ℕ) : ℝ) ^ aN : ℂ) *
            ((Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) : ℝ) : ℂ)) *
          (∑' n : ℕ, χ⁻¹ ((n + 1 : ℕ) : ZMod q) * (((n + 1 : ℕ) : ℝ) ^ aN : ℂ) *
            ((Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ)) * hexp_cancel
      rw [← hval]
      refine hprod.congr_fun fun p => ?_
      dsimp only [term, f1, f2]
      have hexp : ((Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) -
            c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ) =
          ((Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) : ℝ) : ℂ) *
            ((Real.exp (-c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, hexp]; ring
    have hhs := hasSum_integral_of_dominated_convergence (F := term) bound
      (fun p => (by dsimp only [term]; fun_prop : Continuous (term p)).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun v => by
        dsimp only [term, bound]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          show -c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) - c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) =
            (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) + (-c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) by ring,
          Real.exp_add]
        have h1 : ‖χ ((p.1 + 1 : ℕ) : ZMod q)‖ * ‖χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q)‖ ≤ 1 := by
          nlinarith [χ.norm_le_one ((p.1 + 1 : ℕ) : ZMod q), χ⁻¹.norm_le_one ((p.2 + 1 : ℕ) : ZMod q),
            norm_nonneg (χ ((p.1 + 1 : ℕ) : ZMod q)), norm_nonneg (χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q))]
        nlinarith [show 0 ≤ ((p.1 + 1 : ℕ) : ℝ) ^ aN * ((p.2 + 1 : ℕ) : ℝ) ^ aN *
          (Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) *
           Real.exp (-c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)))) by positivity])
      (Eventually.of_forall fun v => (hbound_sum v).1) hbound_int (Eventually.of_forall hpt_sum)
    have hterm_int : ∀ p : ℕ × ℕ, ∫ v : ℝ, term p v =
        χ ((p.1 + 1 : ℕ) : ZMod q) * χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q) *
          ((((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ) : ℕ) : ℝ) ^ aN : ℂ) *
          ((besselK0 (2 * c * (((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ) : ℕ) : ℝ) * Real.exp u) : ℝ) : ℂ) := fun p => by
      dsimp only [term]
      rw [integral_const_mul]
      have hre_int : Integrable (fun v : ℝ => Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) -
          c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)))) := by
        refine hbound_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) -
            c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) ≤ bound p v := by
          dsimp only [bound]
          have hge1 : 1 ≤ ((p.1 + 1 : ℕ) : ℝ) ^ aN := one_le_pow₀ (by push_cast; linarith)
          have hge2 : 1 ≤ ((p.2 + 1 : ℕ) : ℝ) ^ aN := one_le_pow₀ (by push_cast; linarith)
          rw [show -c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) - c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v)) =
            (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) + (-c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) by ring,
            Real.exp_add]
          exact mul_le_mul (le_mul_of_one_le_left (Real.exp_pos _).le hge1)
            (le_mul_of_one_le_left (Real.exp_pos _).le hge2) (Real.exp_pos _).le (by positivity)
        exact h1.trans (Summable.le_tsum (hbound_sum v).1 p (fun _ _ => by dsimp only [bound]; positivity))
      have hcomm : (∫ v : ℝ, ((Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) -
          c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ)) =
          ((∫ v : ℝ, Real.exp (-c * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) -
            c * ((p.2 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (u - v))) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hre_int
      rw [hcomm, single_exp_besselK0_conv hc_pos (Nat.succ_pos p.1) (Nat.succ_pos p.2) u]
      simp only [Nat.cast_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    have hnorm_bessel : Summable (fun p : ℕ × ℕ => ‖∫ v : ℝ, term p v‖) := by
      set z₀ : ℝ := 2 * c * Real.exp u
      have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
      have hs_exp := summable_pow_mul_exp_geo aN hz₀
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        ((hs_exp.mul_of_nonneg hs_exp (fun _ => by positivity) (fun _ => by positivity)).mul_left (besselK0 z₀))
      have hp_pos : (0 : ℝ) < (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
      rw [hterm_int p, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp_pos.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (besselK0_pos_and_derivs (by positivity)).1]
      have hsc := (besselK0_scale_ratio_bounds (a := (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ)) (z := z₀)
        (by exact_mod_cast (by nlinarith : 1 ≤ (p.1 + 1) * (p.2 + 1))) hz₀).1
      rw [show (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * z₀ =
          2 * c * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * Real.exp u by dsimp only [z₀]; ring] at hsc
      have hexp_mn : Real.exp (-((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) - 1) * z₀) ≤
          (Real.exp (-z₀)) ^ p.1 * (Real.exp (-z₀)) ^ p.2 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hle : (p.1 : ℝ) + (p.2 : ℝ) ≤ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) - 1 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
        nlinarith
      have hχ1 : ‖χ ((p.1 + 1 : ℕ) : ZMod q)‖ * ‖χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q)‖ ≤ 1 := by
        nlinarith [χ.norm_le_one ((p.1 + 1 : ℕ) : ZMod q), χ⁻¹.norm_le_one ((p.2 + 1 : ℕ) : ZMod q),
          norm_nonneg (χ ((p.1 + 1 : ℕ) : ZMod q)), norm_nonneg (χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q))]
      have hK0_nn : 0 ≤ besselK0 z₀ := (besselK0_pos_and_derivs hz₀).1.le
      have hKarg_nn : 0 ≤ besselK0 (2 * c * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * Real.exp u) :=
        (besselK0_pos_and_derivs (by positivity)).1.le
      calc ‖χ ((p.1 + 1 : ℕ) : ZMod q)‖ * ‖χ⁻¹ ((p.2 + 1 : ℕ) : ZMod q)‖ *
            (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ aN *
            besselK0 (2 * c * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * Real.exp u)
          ≤ 1 * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ aN *
            (Real.exp (-((((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) - 1) * z₀) * besselK0 z₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hχ1 (by positivity)) hsc hKarg_nn (by positivity)
        _ ≤ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) ^ aN * (((Real.exp (-z₀)) ^ p.1 * (Real.exp (-z₀)) ^ p.2) * besselK0 z₀) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_mn hK0_nn) (by positivity)
        _ = besselK0 z₀ * ((((p.1 + 1 : ℕ) : ℝ) ^ aN * (Real.exp (-z₀)) ^ p.1) *
            (((p.2 + 1 : ℕ) : ℝ) ^ aN * (Real.exp (-z₀)) ^ p.2)) := by rw [Nat.cast_mul, mul_pow]; ring
    have hts_eq := hhs.tsum_eq
    rw [integral_const_mul] at hts_eq
    have hgroup := tsum_prod_eq_tsum_divisors hnorm_bessel
    rw [hts_eq] at hgroup
    have hmul_out : 2 * (∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) =
        8 * ((Real.exp (aR * u) : ℝ) : ℂ) *
          ∑' k : ℕ, ∑ d ∈ (k + 1).divisors, ∫ v : ℝ, term (d - 1, (k + 1) / d - 1) v := by
      rw [← hgroup]
      have he_c : ((Real.exp (aR * u) : ℝ) : ℂ) * ((Real.exp (-(aR * u)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      linear_combination -2 * (∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (u - v)) * he_c
    rw [hmul_out]; unfold complexCharSelfDualKernel
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun k => ?_
    have hk_eq : ∀ d ∈ (k + 1).divisors,
        ∫ v : ℝ, term (d - 1, (k + 1) / d - 1) v =
          (χ (d : ZMod q) * χ⁻¹ (((k + 1) / d : ℕ) : ZMod q)) *
            ((((k + 1 : ℕ) : ℝ) ^ aN : ℂ) *
              ((besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u) : ℝ) : ℂ)) := fun d hd => by
      rw [hterm_int (d - 1, (k + 1) / d - 1)]
      have hd1 := Nat.pos_of_mem_divisors hd
      have hq1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) (Nat.dvd_of_mem_divisors hd)) hd1
      simp only [Nat.sub_add_cancel hd1, Nat.sub_add_cancel hq1, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      rw [show 2 * c * ((k + 1 : ℕ) : ℝ) * Real.exp u = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u by dsimp only [c]; ring]
      ring
    rw [Finset.sum_congr rfl hk_eq, ← Finset.sum_mul, ← (complexCharDivisorCoeff_props q χ).2.2 (k + 1)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc, aN]
  have heven : ∀ u : ℝ, complexCharSelfDualKernel q χ (-u) = complexCharSelfDualKernel q χ u := fun u => by
    have hfe := (complexCharLogTheta_feq_and_bound hq2 hprim).1
    have hfei := (complexCharLogTheta_feq_and_bound hq2 hprim.inv).1
    have hroot_mul := (complexParityThetaKernel_feq_and_rootNumber_norm hprim).2.2.1
    refine Complex.ofReal_injective ?_
    rw [← hconv (-u), ← hconv u]; congr 1
    have hneg_i : (∫ v : ℝ, complexCharLogTheta q χ (-v) * complexCharLogTheta q χ⁻¹ (-u - -v)) =
        ∫ v : ℝ, complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (-u - v) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ => complexCharLogTheta q χ v * complexCharLogTheta q χ⁻¹ (-u - v))
    rw [← hneg_i]
    have hrew : ∀ v : ℝ, complexCharLogTheta q χ (-v) * complexCharLogTheta q χ⁻¹ (-u - -v) =
        complexCharLogTheta q χ (u - v) * complexCharLogTheta q χ⁻¹ v := fun v => by
      rw [show -u - -v = -(u - v) by ring, hfe v, hfei (u - v), inv_inv]
      calc χ.rootNumber * complexCharLogTheta q χ⁻¹ v * (χ⁻¹.rootNumber * complexCharLogTheta q χ (u - v))
          = (χ.rootNumber * χ⁻¹.rootNumber) * (complexCharLogTheta q χ (u - v) * complexCharLogTheta q χ⁻¹ v) := by ring
        _ = _ := by rw [hroot_mul, one_mul]
    simp_rw [hrew]
    simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
      (fun w : ℝ => complexCharLogTheta q χ w * complexCharLogTheta q χ⁻¹ (u - w)) volume u
  have hbd_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      |complexCharSelfDualKernel q χ u| ≤ C * Real.exp ((3 / 2 : ℝ) * u - c * Real.exp u) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia)
    set z₀ : ℝ := 2 * c
    have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
    have hK0_bd : ∀ z : ℝ, 0 < z → besselK0 z ≤ (4 / z) * Real.exp (-(z / 2)) := fun z hz => by
      have h1 : besselK0 z ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(z / 2)) * Real.exp (-(z / 4) * t) := by
        unfold besselK0
        refine setIntegral_mono_on (by simpa using besselK0_cosh_pow_integrableOn 0 hz)
          ((integrableOn_and_integral_exp_neg_Ioi (c := z / 4) (by positivity)).1.const_mul _) measurableSet_Ioi fun t _ => ?_
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have ht2 : t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
        nlinarith [Real.one_le_cosh t]
      rw [integral_const_mul, (integrableOn_and_integral_exp_neg_Ioi (c := z / 4) (by positivity)).2] at h1
      have hrew : Real.exp (-(z / 2)) * (1 / (z / 4)) = (4 / z) * Real.exp (-(z / 2)) := by field_simp [hz.ne']
      linarith
    have hs_geo := summable_pow_mul_exp_geo 2 hz₀
    set S_geo : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ k
    have hS_nn : 0 ≤ S_geo := tsum_nonneg fun _ => by positivity
    refine ⟨8 * (4 / z₀) * S_geo, by positivity, fun u hu => ?_⟩
    set z : ℝ := z₀ * Real.exp u
    have hz_ge : z₀ ≤ z := by dsimp only [z]; nlinarith [Real.one_le_exp hu]
    have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hz_ge
    unfold complexCharSelfDualKernel
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (Real.exp_pos _)]
    have hterm_le : ∀ k : ℕ, |complexCharDivisorCoeff q χ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ aN *
        besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)| ≤
        ((4 / z₀) * Real.exp (-c * Real.exp u)) * (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ k) := fun k => by
      have hK_le : besselK0 z ≤ (4 / z₀) * Real.exp (-c * Real.exp u) := by
        have h1 := hK0_bd z hz_pos
        rw [show -(z / 2) = -c * Real.exp u by dsimp only [z, z₀]; ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hz₀ hz_ge) (Real.exp_pos _).le)
      exact (divisor_bessel_term_le hq2 χ hz₀ hz_ge k).trans
        (mul_le_mul_of_nonneg_right hK_le (by positivity))
    have hsm_k : Summable (fun k : ℕ => ‖complexCharDivisorCoeff q χ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ aN *
        besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hterm_le k) (hs_geo.mul_left _)
    have hts_le : |∑' k : ℕ, complexCharDivisorCoeff q χ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ aN *
        besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)| ≤
        (4 / z₀) * Real.exp (-c * Real.exp u) * S_geo := by
      have h1 := norm_tsum_le_tsum_norm hsm_k; rw [Real.norm_eq_abs] at h1
      exact h1.trans ((Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hterm_le k) hsm_k (hs_geo.mul_left _)).trans_eq tsum_mul_left)
    have ha_le' : Real.exp (aR * u) ≤ Real.exp ((3 / 2 : ℝ) * u) :=
      Real.exp_le_exp.mpr (by dsimp only [aR]; split_ifs <;> nlinarith)
    have hexp_comb : Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-c * Real.exp u) =
        Real.exp ((3 / 2 : ℝ) * u - c * Real.exp u) := by rw [← Real.exp_add]; congr 1; ring
    calc 8 * Real.exp (aR * u) * |∑' k : ℕ, complexCharDivisorCoeff q χ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ aN *
            besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u)|
        ≤ 8 * Real.exp ((3 / 2 : ℝ) * u) * ((4 / z₀) * Real.exp (-c * Real.exp u) * S_geo) := by gcongr
      _ = 8 * (4 / z₀) * S_geo * (Real.exp ((3 / 2 : ℝ) * u) * Real.exp (-c * Real.exp u)) := by ring
      _ = _ := by rw [hexp_comb]
  have hcont : Continuous (complexCharSelfDualKernel q χ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia)
    refine continuous_iff_continuousAt.mpr fun u₀ => ?_
    unfold complexCharSelfDualKernel
    refine ContinuousAt.mul (by fun_prop) ?_
    set z₀ : ℝ := 2 * c * Real.exp (u₀ - 1)
    have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
    have hcont_on : ContinuousOn (fun u : ℝ => ∑' k : ℕ, complexCharDivisorCoeff q χ (k + 1) *
        ((k + 1 : ℕ) : ℝ) ^ aN * besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp u))
        (Metric.ball u₀ 1) := by
      refine continuousOn_tsum (u := fun k => besselK0 z₀ * (((k + 1 : ℕ) : ℝ) ^ 2 * (Real.exp (-z₀)) ^ k))
        (fun k => ContinuousOn.mul continuousOn_const
          (continuousOn_of_forall_continuousAt fun u _ =>
            ((besselK0_pos_and_derivs (by positivity)).2.2.2.2.1.continuousAt).comp
              (by fun_prop : Continuous (fun t : ℝ => 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp t)).continuousAt))
        ((summable_pow_mul_exp_geo 2 hz₀).mul_left (besselK0 z₀)) fun k u hu => ?_
      have hu_ge : u₀ - 1 ≤ u := by linarith [(abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).1]
      have hz_ge : z₀ ≤ 2 * c * Real.exp u := by dsimp only [z₀]; gcongr
      rw [Real.norm_eq_abs]
      have hK_mono : besselK0 (2 * c * Real.exp u) ≤ besselK0 z₀ := by
        have hsc := (besselK0_scale_ratio_bounds (a := 2 * c * Real.exp u / z₀) (z := z₀) ((one_le_div hz₀).mpr hz_ge) hz₀).1
        rw [div_mul_cancel₀ _ hz₀.ne'] at hsc
        exact hsc.trans (mul_le_of_le_one_left (besselK0_pos_and_derivs hz₀).1.le
          (Real.exp_le_one_iff.mpr (by nlinarith [(one_le_div hz₀).mpr hz_ge])))
      exact (divisor_bessel_term_le hq2 χ hz₀ hz_ge k).trans
        (mul_le_mul_of_nonneg_right hK_mono (by positivity))
    exact hcont_on.continuousAt (Metric.ball_mem_nhds u₀ zero_lt_one)
  exact ⟨hconv, heven, hcont, hbd_tail⟩

end

#print axioms complexCharDivisorCoeff_props
#print axioms single_exp_besselK0_conv
#print axioms complexCharLogTheta_feq_and_bound
#print axioms complexCharSelfDualKernel_eq_conv_and_even

end ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
