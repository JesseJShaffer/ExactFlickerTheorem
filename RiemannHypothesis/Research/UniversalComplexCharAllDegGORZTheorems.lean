module

public import RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
public import RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.BesselK0LogConcaveTailEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharPolyaGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.TailLogConcavePerturbationGORZEngine

@[expose] public section

/-!
# `GRH22c.1` — Universal All-Degree GORZ for ALL Complex Primitive Dirichlet Characters (`χ ⊕ χ̄`)

Proves unconditionally for **EVERY** conductor `q ≥ 2`, **EVERY** primitive complex Dirichlet
character `χ : DirichletCharacter ℂ q` (real **OR** complex non-real!), and **EVERY** degree
`d ≥ 1`:
  `∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d n)`.

Instantiates the theorem concretely on the genuinely complex non-real order-4 Dirichlet character
`chi5Order4 : DirichletCharacter ℂ 5` (`1 ↦ 1, 2 ↦ I, 3 ↦ -I, 4 ↦ -1`), proving primitivity,
non-reality (`chi5Order4⁻¹ ≠ chi5Order4`), all-degree GORZ, and the Pólya–Jensen GRH bridge.
-/

-- ============================================================================
-- SECTION 1: GEOMETRIC-SCALING HYPERBOLICITY & HALF-SCALE MOMENT IDENTITY
-- ============================================================================

/-- Positive geometric rescaling `γ'(n) = c * λ^n * γ(n)` (`c > 0, λ > 0`) preserves
    hyperbolicity of every Jensen polynomial `jensenPoly γ d n`. -/
theorem jensenPoly_hyperbolic_of_geom_scale {γ γ' : ℕ → ℝ} {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hscale : ∀ n : ℕ, γ' n = c * lam ^ n * γ n) {d n : ℕ}
    (hhyp : IsHyperbolicRealPoly (jensenPoly γ d n)) :
    IsHyperbolicRealPoly (jensenPoly γ' d n) := by
  intro z hz
  have haev : Polynomial.aeval z (jensenPoly γ' d n) =
      ((c * lam ^ n : ℝ) : ℂ) * Polynomial.aeval ((lam : ℂ) * z) (jensenPoly γ d n) := by
    unfold jensenPoly
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Complex.coe_algebraMap,
      hscale (n + k), pow_add, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [haev] at hz
  have hpre : ((c * lam ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc (pow_pos hlam n)).ne'
  have h0 : Polynomial.aeval ((lam : ℂ) * z) (jensenPoly γ d n) = 0 := (mul_eq_zero.mp hz).resolve_left hpre
  have him : ((lam : ℂ) * z).im = 0 := hhyp ((lam : ℂ) * z) h0
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  exact (mul_eq_zero.mp him).resolve_left hlam.ne'

/-- Half-scale change of variables `u = 2 w` on `(0, ∞)` scales the `2n`-th even moment by `2 * 4^n`. -/
theorem half_scale_even_moment_eq (Φ : ℝ → ℝ) (n : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) =
      2 * (4 : ℝ) ^ n * ∫ w in Set.Ioi (0 : ℝ), w ^ (2 * n) * Φ (2 * w) := by
  have himg : (fun w : ℝ => 2 * w) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨w, hw, hu⟩ => by linarith, fun hu => ⟨u / 2, by linarith, by ring⟩⟩
  have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
    (f := fun w : ℝ => 2 * w) (f' := fun _ => (2 : ℝ)) (g := fun u : ℝ => u ^ (2 * n) * Φ u)
    measurableSet_Ioi (fun w _ => ((hasDerivAt_id w).const_mul 2 |>.congr_deriv (by ring)).hasDerivWithinAt)
    (fun _ _ _ _ hxy => by linarith)
  rw [himg] at h1; rw [h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul, mul_pow, pow_mul (2 : ℝ) 2 n,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  ring

-- ============================================================================
-- SECTION 2: BESSEL `k ≥ 2` TAIL DERIVATIVES & UNIFORM BOUNDS (`z(w) ≥ 18`)
-- ============================================================================

private theorem succ_le_two_pow (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]; push_cast at ih ⊢
    linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem k2_pow4_le_sixteen_pow (k : ℕ) : ((k + 2 : ℕ) : ℝ) ^ 4 ≤ 16 * (16 : ℝ) ^ k := by
  have h1 : ((k + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have hk := succ_le_two_pow k
    have h2 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have h4 := pow_le_pow_left₀ (Nat.cast_nonneg (k + 2)) h1 4
  rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, ← pow_mul, mul_comm k 4, pow_mul,
    show (2 : ℝ) ^ 4 = 16 by norm_num] at h4
  exact h4

private theorem exp_neg_le_fact9_div {z : ℝ} (hz : 0 < z) :
    Real.exp (-z) ≤ 362880 / z ^ 9 := by
  have hsum := Real.sum_le_exp_of_nonneg hz.le 10
  have h9 : z ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp z :=
    (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hz.le j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by norm_num : 9 < 10))).trans hsum
  have hfac : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hfac] at h9
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hz 9)]
  have h1 : z ^ 9 ≤ 362880 * Real.exp z := by linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 362880)).mp h9]
  calc (Real.exp z)⁻¹ * z ^ 9 ≤ (Real.exp z)⁻¹ * (362880 * Real.exp z) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos z).le)
    _ = 362880 := by field_simp [(Real.exp_pos z).ne']

private theorem tsum_k2_pow4_exp_le {z : ℝ} (hz : 18 ≤ z) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) ∧
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z)) ≤ 32 * Real.exp (-z) := by
  have hz_pos : 0 < z := by linarith
  have he_lt : 16 * Real.exp (-z) ≤ 1 / 2 := by
    have h1 := exp_neg_le_fact9_div hz_pos
    have hpow : (18 : ℝ) ^ 9 ≤ z ^ 9 := pow_le_pow_left₀ (by norm_num) hz 9
    have h2 : 362880 / z ^ 9 ≤ 362880 / (18 : ℝ) ^ 9 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    have h3 : 16 * (362880 / (18 : ℝ) ^ 9) ≤ 1 / 2 := by norm_num
    linarith
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hpt : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z) ≤
      (16 * Real.exp (-z)) * (1 / 2 : ℝ) ^ k := fun k => by
    have hexp : Real.exp (-(((k + 1 : ℕ) : ℝ)) * z) = Real.exp (-z) * (Real.exp (-z)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hpow_le : (16 : ℝ) ^ k * (Real.exp (-z)) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) he_lt k
    rw [hexp]
    calc ((k + 2 : ℕ) : ℝ) ^ 4 * (Real.exp (-z) * (Real.exp (-z)) ^ k)
        ≤ (16 * (16 : ℝ) ^ k) * (Real.exp (-z) * (Real.exp (-z)) ^ k) :=
          mul_le_mul_of_nonneg_right (k2_pow4_le_sixteen_pow k) (by positivity)
      _ = (16 * Real.exp (-z)) * ((16 : ℝ) ^ k * (Real.exp (-z)) ^ k) := by ring
      _ ≤ (16 * Real.exp (-z)) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsm := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hgeo.mul_left _)
  refine ⟨hsm, (Summable.tsum_le_tsum hpt hsm (hgeo.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private noncomputable def besselTailZ (q : ℕ) (w : ℝ) : ℝ :=
  2 * (Real.pi / (q : ℝ)) * Real.exp (2 * w)

private theorem besselTailZ_add (q : ℕ) (w δ : ℝ) :
    besselTailZ q (w + δ) = besselTailZ q w * Real.exp (2 * δ) := by
  unfold besselTailZ
  rw [show 2 * (w + δ) = 2 * w + 2 * δ by ring, Real.exp_add]; ring

private noncomputable def besselTailS0 (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ) : ℝ :=
  ∑' k : ℕ, complexCharDivisorCoeff q χ (k + 2) *
    ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
    besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q w)

private noncomputable def besselTailS1 (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ) : ℝ :=
  ∑' k : ℕ, complexCharDivisorCoeff q χ (k + 2) *
    ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
    (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q w) * besselK0Deriv1 (((k + 2 : ℕ) : ℝ) * besselTailZ q w))

private noncomputable def besselTailS2 (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ) : ℝ :=
  ∑' k : ℕ, complexCharDivisorCoeff q χ (k + 2) *
    ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
    (4 * (((k + 2 : ℕ) : ℝ) * besselTailZ q w) ^ 2 * besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q w))

private theorem besselTail_term_bds {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 18 ≤ besselTailZ q t) (k : ℕ) :
    |complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q t)| ≤
      (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) * besselK0 (besselTailZ q t) ∧
    |complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) * besselK0Deriv1 (((k + 2 : ℕ) : ℝ) * besselTailZ q t))| ≤
      (4 * besselTailZ q t * besselK0 (besselTailZ q t)) *
        (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) ∧
    |complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        (4 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) ^ 2 * besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q t))| ≤
      (4 * besselTailZ q t ^ 2 * besselK0 (besselTailZ q t)) *
        (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) := by
  have hz_pos : 0 < besselTailZ q t := by linarith
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by dsimp only [m]; push_cast; linarith
  have hm_sub : m - 1 = ((k + 1 : ℕ) : ℝ) := by dsimp only [m]; push_cast; ring
  have ha_pow : m ^ (if χ.Even then (0 : ℕ) else 1) ≤ m := by
    split_ifs
    · rw [pow_zero]; exact hm1
    · rw [pow_one]
  have hc2 : |complexCharDivisorCoeff q χ (k + 2)| * m ^ (if χ.Even then (0 : ℕ) else 1) ≤ m ^ 2 := by
    rw [sq]; exact mul_le_mul ((complexCharDivisorCoeff_props q χ).2.1 (k + 2)) ha_pow (by positivity) (by positivity)
  have hsc := besselK0_scale_ratio_bounds hm1 hz_pos
  have hsc1 := (hsc.2 (by nlinarith)).1
  have hsc0 := hsc.1
  rw [hm_sub] at hsc0 hsc1
  have hm2_le4 : m ^ 2 ≤ m ^ 4 := by
    have h1 : 1 ≤ m ^ 2 := by nlinarith
    nlinarith [sq_nonneg m]
  have hm3_le4 : m ^ 3 ≤ m ^ 4 := by nlinarith [sq_nonneg m]
  have hK_nn : 0 ≤ besselK0 (besselTailZ q t) := (besselK0_pos_and_derivs hz_pos).1.le
  have hKm_pos : 0 < besselK0 (m * besselTailZ q t) := (besselK0_pos_and_derivs (by nlinarith)).1
  have ha_nn : 0 ≤ m ^ (if χ.Even then (0 : ℕ) else 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_pos hKm_pos]
    calc |complexCharDivisorCoeff q χ (k + 2)| * m ^ (if χ.Even then (0 : ℕ) else 1) * besselK0 (m * besselTailZ q t)
        ≤ m ^ 2 * (Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t) * besselK0 (besselTailZ q t)) :=
          mul_le_mul hc2 hsc0 hKm_pos.le (by positivity)
      _ ≤ m ^ 4 * (Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t) * besselK0 (besselTailZ q t)) :=
          mul_le_mul_of_nonneg_right hm2_le4 (by positivity)
      _ = (m ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) * besselK0 (besselTailZ q t) := by ring
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_pos (by nlinarith : 0 < 2 * (m * besselTailZ q t))]
    calc |complexCharDivisorCoeff q χ (k + 2)| * m ^ (if χ.Even then (0 : ℕ) else 1) *
          (2 * (m * besselTailZ q t) * |besselK0Deriv1 (m * besselTailZ q t)|)
        ≤ m ^ 2 * (2 * (m * besselTailZ q t) *
            (2 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t) * besselK0 (besselTailZ q t))) :=
          mul_le_mul hc2 (mul_le_mul_of_nonneg_left hsc1 (by positivity)) (by positivity) (by positivity)
      _ = (4 * besselTailZ q t * besselK0 (besselTailZ q t)) *
            (m ^ 3 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) := by ring
      _ ≤ (4 * besselTailZ q t * besselK0 (besselTailZ q t)) *
            (m ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm3_le4 (Real.exp_pos _).le) (by positivity)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha_nn,
      abs_of_pos (by positivity : 0 < 4 * (m * besselTailZ q t) ^ 2), abs_of_pos hKm_pos]
    calc |complexCharDivisorCoeff q χ (k + 2)| * m ^ (if χ.Even then (0 : ℕ) else 1) *
          (4 * (m * besselTailZ q t) ^ 2 * besselK0 (m * besselTailZ q t))
        ≤ m ^ 2 * (4 * (m * besselTailZ q t) ^ 2 *
            (Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t) * besselK0 (besselTailZ q t))) :=
          mul_le_mul hc2 (mul_le_mul_of_nonneg_left hsc0 (by positivity)) (by positivity) (by positivity)
      _ = (4 * besselTailZ q t ^ 2 * besselK0 (besselTailZ q t)) *
            (m ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t)) := by ring

private theorem complexCharSelfDualKernel_two_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 18 ≤ besselTailZ q t) :
    complexCharSelfDualKernel q χ (2 * t) =
      8 * besselMainProfile (Real.pi / (q : ℝ)) (if χ.Even then (1 : ℝ) else 3) t *
        (1 + besselTailS0 q χ t / besselK0 (besselTailZ q t)) ∧
    |besselTailS0 q χ t| ≤ 32 * Real.exp (-besselTailZ q t) * besselK0 (besselTailZ q t) := by
  have hz_pos : 0 < besselTailZ q t := by linarith
  have hK_pos := (besselK0_pos_and_derivs hz_pos).1
  have hsum_t := tsum_k2_pow4_exp_le ht
  have hsm_tail : Summable (fun k : ℕ => ‖complexCharDivisorCoeff q χ (k + 2) *
      ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) * besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ ht k).1)
      (hsum_t.1.mul_right (besselK0 (besselTailZ q t)))
  have hbd : |besselTailS0 q χ t| ≤ 32 * Real.exp (-besselTailZ q t) * besselK0 (besselTailZ q t) := by
    unfold besselTailS0
    have h1 := norm_tsum_le_tsum_norm hsm_tail; rw [Real.norm_eq_abs] at h1
    refine h1.trans ((Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ ht k).1)
      hsm_tail (hsum_t.1.mul_right _)).trans ?_)
    rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hsum_t.2 hK_pos.le
  have hsum_k : Summable (fun k : ℕ => complexCharDivisorCoeff q χ (k + 1) *
      ((k + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
      besselK0 (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp (2 * t))) := by
    rw [← summable_nat_add_iff 1]
    refine (Summable.of_norm hsm_tail).congr fun k => ?_
    rw [show k + 1 + 1 = k + 2 by ring,
      show 2 * Real.pi * ((k + 2 : ℕ) : ℝ) / (q : ℝ) * Real.exp (2 * t) =
        ((k + 2 : ℕ) : ℝ) * besselTailZ q t by dsimp only [besselTailZ]; ring]
  refine ⟨?_, hbd⟩
  unfold complexCharSelfDualKernel
  rw [hsum_k.tsum_eq_zero_add]
  have h0_t : complexCharDivisorCoeff q χ (0 + 1) * ((0 + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
      besselK0 (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp (2 * t)) = besselK0 (besselTailZ q t) := by
    simp only [zero_add, Nat.cast_one, one_pow, mul_one, (complexCharDivisorCoeff_props q χ).1, one_mul]
    unfold besselTailZ; congr 1; ring
  have htl : (∑' k : ℕ, complexCharDivisorCoeff q χ (k + 1 + 1) *
      ((k + 1 + 1 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
      besselK0 (2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) / (q : ℝ) * Real.exp (2 * t))) = besselTailS0 q χ t := by
    unfold besselTailS0; refine tsum_congr fun k => ?_
    rw [show k + 1 + 1 = k + 2 by ring,
      show 2 * Real.pi * ((k + 2 : ℕ) : ℝ) / (q : ℝ) * Real.exp (2 * t) =
        ((k + 2 : ℕ) : ℝ) * besselTailZ q t by unfold besselTailZ; ring]
  rw [h0_t, htl, show (if χ.Even then (1 / 2 : ℝ) else (3 / 2 : ℝ)) * (2 * t) =
      (if χ.Even then (1 : ℝ) else 3) * t by split_ifs <;> ring]
  unfold besselMainProfile
  rw [show 2 * (Real.pi / (q : ℝ)) * Real.exp (2 * t) = besselTailZ q t from rfl]
  field_simp [hK_pos.ne']

private theorem besselTail_derivs_and_bounds {q : ℕ} (hq2 : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    {w : ℝ} (hzw : 20 ≤ besselTailZ q w) :
    HasDerivAt (besselTailS0 q χ) (besselTailS1 q χ w) w ∧
    HasDerivAt (besselTailS1 q χ) (besselTailS2 q χ w) w ∧
    |besselTailS0 q χ w| ≤ 32 * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) ∧
    |besselTailS1 q χ w| ≤ 128 * besselTailZ q w * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) ∧
    |besselTailS2 q χ w| ≤ 128 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia)
  have hz_pos : ∀ t : ℝ, 0 < besselTailZ q t := fun t => by unfold besselTailZ; positivity
  have hz_d : ∀ t : ℝ, HasDerivAt (besselTailZ q) (2 * besselTailZ q t) t := fun t => by
    unfold besselTailZ
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact (h1.exp.const_mul (2 * (Real.pi / (q : ℝ)))).congr_deriv (by ring)
  have he_lo : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  have he_hi : Real.exp (1 / 10 : ℝ) ≤ 2 := by
    have h1 : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by rw [← Real.exp_neg]; exact he_lo
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 10) h1
    rw [inv_inv] at h2; linarith
  have hz_lo_eq : besselTailZ q (w - 1 / 20) = besselTailZ q w * Real.exp (-(1 / 10 : ℝ)) := by
    rw [show w - 1 / 20 = w + (-(1 / 20 : ℝ)) by ring, besselTailZ_add]; congr 2; ring
  have hz_hi_eq : besselTailZ q (w + 1 / 20) = besselTailZ q w * Real.exp (1 / 10 : ℝ) := by
    rw [besselTailZ_add]; congr 2; ring
  set z_lo : ℝ := besselTailZ q (w - 1 / 20)
  have hz_lo_18 : 18 ≤ z_lo := by dsimp only [z_lo]; nlinarith [hz_lo_eq, he_lo]
  have hball_z : ∀ t ∈ Metric.ball w (1 / 20 : ℝ), 18 ≤ besselTailZ q t ∧ besselTailZ q t ≤ 2 * besselTailZ q w ∧
      z_lo ≤ besselTailZ q t := fun t ht => by
    have hlt := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hge : z_lo ≤ besselTailZ q t := by dsimp only [z_lo, besselTailZ]; gcongr; linarith
    have hle : besselTailZ q t ≤ besselTailZ q (w + 1 / 20) := by unfold besselTailZ; gcongr; linarith
    exact ⟨by linarith, by nlinarith [hz_hi_eq, he_hi], hge⟩
  have hK_mono : ∀ t ∈ Metric.ball w (1 / 20 : ℝ), besselK0 (besselTailZ q t) ≤ besselK0 z_lo := fun t ht => by
    have hge := (hball_z t ht).2.2
    have hsc := (besselK0_scale_ratio_bounds (a := besselTailZ q t / z_lo) (z := z_lo)
      ((one_le_div (by linarith)).mpr hge) (by linarith)).1
    rw [div_mul_cancel₀ _ (by linarith : z_lo ≠ 0)] at hsc
    exact hsc.trans (mul_le_of_le_one_left (besselK0_pos_and_derivs (by linarith)).1.le
      (Real.exp_le_one_iff.mpr (by nlinarith [(one_le_div (by linarith : 0 < z_lo)).mpr hge])))
  have hsum_base := (tsum_k2_pow4_exp_le hz_lo_18).1
  have hsum_w := tsum_k2_pow4_exp_le (by linarith : 18 ≤ besselTailZ q w)
  have hsm0_w : Summable (fun k : ℕ => complexCharDivisorCoeff q χ (k + 2) *
      ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) * besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q w)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ (by linarith) k).1)
      (hsum_w.1.mul_right (besselK0 (besselTailZ q w))))
  have hsm1_w : Summable (fun k : ℕ => complexCharDivisorCoeff q χ (k + 2) *
      ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
      (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q w) * besselK0Deriv1 (((k + 2 : ℕ) : ℝ) * besselTailZ q w))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ (by linarith) k).2.1)
      (hsum_w.1.mul_left _))
  have hd0 : HasDerivAt (besselTailS0 q χ) (besselTailS1 q χ w) w := by
    unfold besselTailS0 besselTailS1
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k t => complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q t))
      (g' := fun k t => complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) * besselK0Deriv1 (((k + 2 : ℕ) : ℝ) * besselTailZ q t)))
      (u := fun k => (8 * besselTailZ q w * besselK0 z_lo) *
        (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z_lo)))
      (hsum_base.mul_left _) Metric.isOpen_ball (convex_ball w (1 / 20 : ℝ)).isPreconnected
      (fun k t _ => by
        have hK := (besselK0_pos_and_derivs (by have := hz_pos t; positivity : 0 < ((k + 2 : ℕ) : ℝ) * besselTailZ q t)).2.2.2.2.1
        exact ((hK.comp t ((hz_d t).const_mul ((k + 2 : ℕ) : ℝ))).const_mul
          (complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1))).congr_deriv (by ring))
      (fun k t ht => by
        rw [Real.norm_eq_abs]
        have ⟨h18, h2w, hge⟩ := hball_z t ht
        refine (besselTail_term_bds χ h18 k).2.1.trans ?_
        have h1 : 4 * besselTailZ q t * besselK0 (besselTailZ q t) ≤ 8 * besselTailZ q w * besselK0 z_lo :=
          mul_le_mul (by linarith) (hK_mono t ht) (besselK0_pos_and_derivs (hz_pos t)).1.le (by linarith)
        have h2 : Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ)) * z_lo) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          (mul_nonneg (by linarith) (besselK0_pos_and_derivs (by linarith)).1.le))
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20)) hsm0_w
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
  have hd1 : HasDerivAt (besselTailS1 q χ) (besselTailS2 q χ w) w := by
    unfold besselTailS1 besselTailS2
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k t => complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) * besselK0Deriv1 (((k + 2 : ℕ) : ℝ) * besselTailZ q t)))
      (g' := fun k t => complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1) *
        (4 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) ^ 2 * besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q t)))
      (u := fun k => (16 * besselTailZ q w ^ 2 * besselK0 z_lo) *
        (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * z_lo)))
      (hsum_base.mul_left _) Metric.isOpen_ball (convex_ball w (1 / 20 : ℝ)).isPreconnected
      (fun k t _ => by
        have hx_pos : 0 < ((k + 2 : ℕ) : ℝ) * besselTailZ q t := mul_pos (by positivity) (hz_pos t)
        have hx_d : HasDerivAt (fun s => ((k + 2 : ℕ) : ℝ) * besselTailZ q s) (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t)) t :=
          ((hz_d t).const_mul _).congr_deriv (by ring)
        have hK := besselK0_pos_and_derivs hx_pos
        have hode := besselK0_exact_ode_and_ratio_sandwich.1 hx_pos
        have hprod := ((hx_d.const_mul 2).mul (hK.2.2.2.2.2.comp t hx_d)).const_mul
          (complexCharDivisorCoeff q χ (k + 2) * ((k + 2 : ℕ) : ℝ) ^ (if χ.Even then (0 : ℕ) else 1))
        refine hprod.congr_deriv ?_
        have hode4 : 2 * (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t)) * besselK0Deriv1 (((k + 2 : ℕ) : ℝ) * besselTailZ q t) +
            2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) *
              (besselK0Deriv2 (((k + 2 : ℕ) : ℝ) * besselTailZ q t) * (2 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t))) =
            4 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) ^ 2 * besselK0 (((k + 2 : ℕ) : ℝ) * besselTailZ q t) := by
          linear_combination 4 * (((k + 2 : ℕ) : ℝ) * besselTailZ q t) * hode
        simp only [Function.comp_apply]; rw [hode4])
      (fun k t ht => by
        rw [Real.norm_eq_abs]
        have ⟨h18, h2w, hge⟩ := hball_z t ht
        refine (besselTail_term_bds χ h18 k).2.2.trans ?_
        have h1 : 4 * besselTailZ q t ^ 2 * besselK0 (besselTailZ q t) ≤ 16 * besselTailZ q w ^ 2 * besselK0 z_lo :=
          mul_le_mul (by nlinarith [hz_pos t]) (hK_mono t ht) (besselK0_pos_and_derivs (hz_pos t)).1.le (by positivity)
        have h2 : Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q t) ≤ Real.exp (-(((k + 1 : ℕ) : ℝ)) * z_lo) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          (mul_nonneg (by positivity) (besselK0_pos_and_derivs (by linarith)).1.le))
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20)) hsm1_w
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
  have hb0 := (complexCharSelfDualKernel_two_split χ (by linarith : 18 ≤ besselTailZ q w)).2
  have hb1 : |besselTailS1 q χ w| ≤ 128 * besselTailZ q w * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) := by
    have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ (by linarith) k).2.1) (hsum_w.1.mul_left _)
    have h1 := norm_tsum_le_tsum_norm hsm; rw [Real.norm_eq_abs] at h1
    refine h1.trans ((Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ (by linarith) k).2.1)
      hsm (hsum_w.1.mul_left _)).trans ?_)
    rw [tsum_mul_left]
    have hK_nn := (besselK0_pos_and_derivs (hz_pos w)).1.le
    calc 4 * besselTailZ q w * besselK0 (besselTailZ q w) *
            ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q w)
        ≤ 4 * besselTailZ q w * besselK0 (besselTailZ q w) * (32 * Real.exp (-besselTailZ q w)) :=
          mul_le_mul_of_nonneg_left hsum_w.2 (by positivity)
      _ = 128 * besselTailZ q w * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) := by ring
  have hb2 : |besselTailS2 q χ w| ≤ 128 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) := by
    have hsm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ (by linarith) k).2.2) (hsum_w.1.mul_left _)
    have h1 := norm_tsum_le_tsum_norm hsm; rw [Real.norm_eq_abs] at h1
    refine h1.trans ((Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact (besselTail_term_bds χ (by linarith) k).2.2)
      hsm (hsum_w.1.mul_left _)).trans ?_)
    rw [tsum_mul_left]
    have hK_nn := (besselK0_pos_and_derivs (hz_pos w)).1.le
    calc 4 * besselTailZ q w ^ 2 * besselK0 (besselTailZ q w) *
            ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(((k + 1 : ℕ) : ℝ)) * besselTailZ q w)
        ≤ 4 * besselTailZ q w ^ 2 * besselK0 (besselTailZ q w) * (32 * Real.exp (-besselTailZ q w)) :=
          mul_le_mul_of_nonneg_left hsum_w.2 (by positivity)
      _ = 128 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) * besselK0 (besselTailZ q w) := by ring
  exact ⟨hd0, hd1, hb0, hb1, hb2⟩

-- ============================================================================
-- SECTION 3: UNIVERSAL ALL-DEGREE GORZ FOR ALL COMPLEX PRIMITIVE CHARACTERS
-- ============================================================================

private noncomputable def besselTailR0 (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ) : ℝ :=
  besselTailS0 q χ w / besselK0 (besselTailZ q w)

private noncomputable def besselTailH (q : ℕ) (w : ℝ) : ℝ :=
  2 * besselTailZ q w * besselK0Ratio (besselTailZ q w)

private noncomputable def besselTailR1 (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ) : ℝ :=
  besselTailS1 q χ w / besselK0 (besselTailZ q w) + besselTailH q w * besselTailR0 q χ w

private noncomputable def besselTailR2 (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ) : ℝ :=
  besselTailS2 q χ w / besselK0 (besselTailZ q w) +
    2 * besselTailH q w * (besselTailS1 q χ w / besselK0 (besselTailZ q w)) +
    (4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) + besselTailH q w ^ 2) *
      besselTailR0 q χ w

private theorem besselTail_ratio_derivs_and_bounds {q : ℕ} (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) {w : ℝ} (hzw : 20 ≤ besselTailZ q w) :
    HasDerivAt (besselTailR0 q χ) (besselTailR1 q χ w) w ∧
    HasDerivAt (besselTailR1 q χ) (besselTailR2 q χ w) w ∧
    |besselTailR0 q χ w| ≤ 1 / 1000 ∧ |besselTailR1 q χ w| ≤ 1 / 100 ∧ |besselTailR2 q χ w| ≤ 1 / 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia)
  set c : ℝ := Real.pi / (q : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hM0 := besselMainProfile_log_derivs_and_bounds (α := 0) hc_pos
  have hz_pos : 0 < besselTailZ q w := by linarith
  have hK := besselK0_pos_and_derivs hz_pos
  have hK_ne : besselK0 (besselTailZ q w) ≠ 0 := hK.1.ne'
  have htail := besselTail_derivs_and_bounds hq2 χ hzw
  have hz_d : HasDerivAt (besselTailZ q) (2 * besselTailZ q w) w := by
    unfold besselTailZ
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 w := by simpa using (hasDerivAt_id w).const_mul 2
    exact (h1.exp.const_mul _).congr_deriv (by ring)
  have hKz_d : HasDerivAt (fun t => besselK0 (besselTailZ q t)) (-besselTailH q w * besselK0 (besselTailZ q w)) w := by
    refine (hK.2.2.2.2.1.comp w hz_d).congr_deriv ?_
    unfold besselTailH besselK0Ratio; field_simp [hK_ne]
  have hhh_d : HasDerivAt (besselTailH q) (4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1)) w := by
    have h0 := (hM0.2.2.1 w).const_mul (-1 : ℝ)
    have hfun : (fun t => (-1 : ℝ) * (0 - 2 * (2 * c * Real.exp (2 * t)) * besselK0Ratio (2 * c * Real.exp (2 * t)))) =
        besselTailH q := by
      funext t; unfold besselTailH besselTailZ; dsimp only [c]; ring
    rw [hfun] at h0; exact h0.congr_deriv (by unfold besselTailZ; dsimp only [c]; ring)
  have hR0_d : HasDerivAt (besselTailR0 q χ) (besselTailR1 q χ w) w := by
    unfold besselTailR0 besselTailR1
    refine (htail.1.div hKz_d hK_ne).congr_deriv ?_
    unfold besselTailR0; field_simp [hK_ne]; ring
  have hS1K_d : HasDerivAt (fun t => besselTailS1 q χ t / besselK0 (besselTailZ q t))
      (besselTailS2 q χ w / besselK0 (besselTailZ q w) +
        besselTailH q w * (besselTailS1 q χ w / besselK0 (besselTailZ q w))) w := by
    refine (htail.2.1.div hKz_d hK_ne).congr_deriv ?_
    field_simp [hK_ne]; ring
  have hR1_d : HasDerivAt (besselTailR1 q χ) (besselTailR2 q χ w) w := by
    unfold besselTailR1 besselTailR2
    refine (hS1K_d.add (hhh_d.mul hR0_d)).congr_deriv ?_
    unfold besselTailR1; ring
  have hR0_le : |besselTailR0 q χ w| ≤ 32 * Real.exp (-besselTailZ q w) := by
    unfold besselTailR0; rw [abs_div, abs_of_pos hK.1, div_le_iff₀ hK.1]; exact htail.2.2.1
  have hS1K_le : |besselTailS1 q χ w / besselK0 (besselTailZ q w)| ≤ 128 * besselTailZ q w * Real.exp (-besselTailZ q w) := by
    rw [abs_div, abs_of_pos hK.1, div_le_iff₀ hK.1]; exact htail.2.2.2.1
  have hS2K_le : |besselTailS2 q χ w / besselK0 (besselTailZ q w)| ≤ 128 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) := by
    rw [abs_div, abs_of_pos hK.1, div_le_iff₀ hK.1]; exact htail.2.2.2.2
  have hhh_pos : 0 ≤ besselTailH q w := by unfold besselTailH; have := hK.2.2.2.1; nlinarith
  have hhh_le : besselTailH q w ≤ 4 * besselTailZ q w := by
    have hr2 : besselK0Ratio (besselTailZ q w) ≤ 2 := by
      have h1 := besselK0_exact_ode_and_ratio_sandwich.2.1 (by linarith : 1 ≤ besselTailZ q w)
      have h2 : 2 * besselTailZ q w / (2 * besselTailZ q w - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    unfold besselTailH; nlinarith
  have hcurv_le : 0 ≤ 4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) ∧
      4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) ≤ 5 * besselTailZ q w := by
    have hb := hM0.2.2.2 le_rfl (by norm_num) w (by unfold besselTailZ at hzw; dsimp only [c]; exact hzw)
    dsimp only at hb; rw [show 2 * c * Real.exp (2 * w) = besselTailZ q w from rfl] at hb
    constructor <;> linarith
  have hexp9 := exp_neg_le_fact9_div hz_pos
  have he0_bd : Real.exp (-besselTailZ q w) ≤ 362880 / (20 : ℝ) ^ 9 :=
    hexp9.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hzw 9))
  have he1_bd : besselTailZ q w * Real.exp (-besselTailZ q w) ≤ 362880 / (20 : ℝ) ^ 8 := by
    have h1 : besselTailZ q w * (362880 / besselTailZ q w ^ 9) = 362880 / besselTailZ q w ^ 8 := by
      field_simp [hz_pos.ne']
    calc besselTailZ q w * Real.exp (-besselTailZ q w) ≤ besselTailZ q w * (362880 / besselTailZ q w ^ 9) :=
          mul_le_mul_of_nonneg_left hexp9 hz_pos.le
      _ = 362880 / besselTailZ q w ^ 8 := h1
      _ ≤ 362880 / (20 : ℝ) ^ 8 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hzw 8)
  have he2_bd : besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) ≤ 362880 / (20 : ℝ) ^ 7 := by
    have h1 : besselTailZ q w ^ 2 * (362880 / besselTailZ q w ^ 9) = 362880 / besselTailZ q w ^ 7 := by
      field_simp [hz_pos.ne']
    calc besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) ≤ besselTailZ q w ^ 2 * (362880 / besselTailZ q w ^ 9) :=
          mul_le_mul_of_nonneg_left hexp9 (sq_nonneg _)
      _ = 362880 / besselTailZ q w ^ 7 := h1
      _ ≤ 362880 / (20 : ℝ) ^ 7 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hzw 7)
  have hbR0 : |besselTailR0 q χ w| ≤ 1 / 1000 := by
    have hnum : 32 * (362880 / (20 : ℝ) ^ 9) ≤ 1 / 1000 := by norm_num
    linarith
  have hbR1 : |besselTailR1 q χ w| ≤ 1 / 100 := by
    have htri : |besselTailR1 q χ w| ≤ |besselTailS1 q χ w / besselK0 (besselTailZ q w)| + besselTailH q w * |besselTailR0 q χ w| := by
      unfold besselTailR1
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hhh_pos])
    have h2 : besselTailH q w * |besselTailR0 q χ w| ≤ 128 * besselTailZ q w * Real.exp (-besselTailZ q w) := by
      calc besselTailH q w * |besselTailR0 q χ w| ≤ (4 * besselTailZ q w) * (32 * Real.exp (-besselTailZ q w)) :=
            mul_le_mul hhh_le hR0_le (abs_nonneg _) (by positivity)
        _ = 128 * besselTailZ q w * Real.exp (-besselTailZ q w) := by ring
    have hnum : 256 * (362880 / (20 : ℝ) ^ 8) ≤ 1 / 100 := by norm_num
    linarith
  have hbR2 : |besselTailR2 q χ w| ≤ 1 / 2 := by
    have htri : |besselTailR2 q χ w| ≤ |besselTailS2 q χ w / besselK0 (besselTailZ q w)| +
        2 * besselTailH q w * |besselTailS1 q χ w / besselK0 (besselTailZ q w)| +
        (4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) + besselTailH q w ^ 2) * |besselTailR0 q χ w| := by
      unfold besselTailR2
      refine (abs_add_le _ _).trans ?_
      have h1 := abs_add_le (besselTailS2 q χ w / besselK0 (besselTailZ q w))
        (2 * besselTailH q w * (besselTailS1 q χ w / besselK0 (besselTailZ q w)))
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * besselTailH q w)] at h1
      rw [abs_mul, abs_of_nonneg (add_nonneg hcurv_le.1 (sq_nonneg _))]
      linarith
    have hterm2 : 2 * besselTailH q w * |besselTailS1 q χ w / besselK0 (besselTailZ q w)| ≤
        1024 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) := by
      calc 2 * besselTailH q w * |besselTailS1 q χ w / besselK0 (besselTailZ q w)|
          ≤ (8 * besselTailZ q w) * (128 * besselTailZ q w * Real.exp (-besselTailZ q w)) :=
            mul_le_mul (by linarith) hS1K_le (abs_nonneg _) (by positivity)
        _ = 1024 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) := by ring
    have hterm3 : (4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) + besselTailH q w ^ 2) *
        |besselTailR0 q χ w| ≤ 544 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) := by
      have hsum_c : 4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) + besselTailH q w ^ 2 ≤
          17 * besselTailZ q w ^ 2 := by nlinarith [hhh_le, hcurv_le.2, hzw]
      calc _ ≤ (17 * besselTailZ q w ^ 2) * (32 * Real.exp (-besselTailZ q w)) :=
            mul_le_mul hsum_c hR0_le (abs_nonneg _) (by positivity)
        _ = 544 * besselTailZ q w ^ 2 * Real.exp (-besselTailZ q w) := by ring
    have hnum : 1696 * (362880 / (20 : ℝ) ^ 7) ≤ 1 / 2 := by norm_num
    linarith
  exact ⟨hR0_d, hR1_d, hbR0, hbR1, hbR2⟩

private theorem complexCharSelfDualKernel_tail_log_bounds {q : ℕ} (hq2 : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) :
    let Φ : ℝ → ℝ := fun w => complexCharSelfDualKernel q χ (2 * w)
    let w₁ : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (10 * (q : ℝ) / Real.pi)) + 1
    let c : ℝ := Real.pi / (q : ℝ)
    1 ≤ w₁ ∧ 0 < c ∧
    (∀ w : ℝ, w₁ ≤ w → 0 < Φ w) ∧
    (∀ w : ℝ, w₁ ≤ w → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) w) w) ∧
    (∀ w : ℝ, w₁ ≤ w → HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) w) w) ∧
    (∀ w : ℝ, w₁ ≤ w → deriv (fun t => Real.log (Φ t)) w ≤ 0) ∧
    (∀ w : ℝ, w₁ ≤ w → (37 / 10 : ℝ) * (2 * c) * Real.exp (2 * w) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) w) ∧
    (∀ w : ℝ, w₁ ≤ w → -deriv (fun t => Real.log (Φ t)) w ≤ (21 / 10 : ℝ) * (2 * c) * Real.exp (2 * w)) ∧
    (∀ w : ℝ, w₁ ≤ w → -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ≤ (43 / 10 : ℝ) * (2 * c) * Real.exp (2 * w)) ∧
    ((1 / 3 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) w₁) ≤ -deriv (fun t => Real.log (Φ t)) w₁) ∧
    (-deriv (fun t => Real.log (Φ t)) w₁ ≤ (3 / 5 : ℝ) * (-iteratedDeriv 2 (fun t => Real.log (Φ t)) w₁)) := by
  intro Φ w₁ c
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by lia)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set α : ℝ := if χ.Even then (1 : ℝ) else 3
  have hα0 : 0 ≤ α := by dsimp only [α]; split_ifs <;> norm_num
  have hα3 : α ≤ 3 := by dsimp only [α]; split_ifs <;> norm_num
  set w₀ : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (10 * (q : ℝ) / Real.pi))
  have hw₀1 : 1 ≤ w₀ := le_max_left _ _
  have hw₁_eq : w₁ = w₀ + 1 := rfl
  have hw₁1 : 1 ≤ w₁ := by linarith
  have hzw_ge : ∀ w : ℝ, w₀ ≤ w → 20 ≤ besselTailZ q w := fun w hw => by
    have hge : (1 / 2 : ℝ) * Real.log (10 * (q : ℝ) / Real.pi) ≤ w := le_trans (le_max_right _ _) hw
    have hexp : 10 * (q : ℝ) / Real.pi ≤ Real.exp (2 * w) := by
      have h1 := Real.exp_le_exp.mpr (show Real.log (10 * (q : ℝ) / Real.pi) ≤ 2 * w by linarith)
      rwa [Real.exp_log (by positivity)] at h1
    dsimp only [besselTailZ]
    have hmul : 2 * (Real.pi / (q : ℝ)) * (10 * (q : ℝ) / Real.pi) = 20 := by
      field_simp [hq_pos.ne', Real.pi_ne_zero]; ring
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * (Real.pi / (q : ℝ)))]
  have hM := besselMainProfile_log_derivs_and_bounds (α := α) hc_pos
  let L1 : ℝ → ℝ := fun w => (α - besselTailH q w) + besselTailR1 q χ w / (1 + besselTailR0 q χ w)
  let L2 : ℝ → ℝ := fun w => -4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1) +
    (besselTailR2 q χ w * (1 + besselTailR0 q χ w) - besselTailR1 q χ w ^ 2) / (1 + besselTailR0 q χ w) ^ 2
  have hpos_tail : ∀ w : ℝ, w₀ ≤ w → 0 < Φ w := fun w hw => by
    dsimp only [Φ]
    rw [(complexCharSelfDualKernel_two_split χ (by linarith [hzw_ge w hw])).1]
    have h1 := (abs_le.mp (besselTail_ratio_derivs_and_bounds hq2 χ (hzw_ge w hw)).2.2.1).1
    exact mul_pos (mul_pos (by norm_num) (hM.1 w)) (by unfold besselTailR0 at h1; linarith)
  have hlog_d1 : ∀ w : ℝ, w₀ ≤ w → HasDerivAt (fun t => Real.log (Φ t)) (L1 w) w := fun w hw => by
    have hzw := hzw_ge w hw
    have hR := besselTail_ratio_derivs_and_bounds hq2 χ hzw
    have h1R_pos : 0 < 1 + besselTailR0 q χ w := by linarith [(abs_le.mp hR.2.2.1).1]
    have hlogM : HasDerivAt (fun t => Real.log (8 * besselMainProfile c α t)) (α - besselTailH q w) w := by
      have hfun : (fun t => Real.log (8 * besselMainProfile c α t)) =
          fun t => Real.log 8 + Real.log (besselMainProfile c α t) := funext fun t =>
        Real.log_mul (by norm_num) (hM.1 t).ne'
      rw [hfun]; simpa [besselTailH, besselTailZ, c] using (hM.2.1 w).const_add (Real.log 8)
    have hlogR : HasDerivAt (fun t => Real.log (1 + besselTailR0 q χ t))
        (besselTailR1 q χ w / (1 + besselTailR0 q χ w)) w :=
      (hR.1.const_add 1).log h1R_pos.ne'
    have hev : (fun t => Real.log (Φ t)) =ᶠ[𝓝 w] fun t =>
        Real.log (8 * besselMainProfile c α t) + Real.log (1 + besselTailR0 q χ t) := by
      filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 20)] with t ht
      have hlt := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
      have he_lo : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      have hz_lo_eq : besselTailZ q (w - 1 / 20) = besselTailZ q w * Real.exp (-(1 / 10 : ℝ)) := by
        rw [show w - 1 / 20 = w + (-(1 / 20 : ℝ)) by ring, besselTailZ_add]; congr 2; ring
      have hz_18 : 18 ≤ besselTailZ q t := by
        have h1 : besselTailZ q (w - 1 / 20) ≤ besselTailZ q t := by unfold besselTailZ; gcongr; linarith
        nlinarith [hz_lo_eq, he_lo]
      have hsp := complexCharSelfDualKernel_two_split χ hz_18
      have hK_t := (besselK0_pos_and_derivs (by linarith : 0 < besselTailZ q t)).1
      have hR0_t : |besselTailR0 q χ t| ≤ 32 * Real.exp (-besselTailZ q t) := by
        unfold besselTailR0; rw [abs_div, abs_of_pos hK_t, div_le_iff₀ hK_t]; exact hsp.2
      have he18 : Real.exp (-besselTailZ q t) ≤ 362880 / (18 : ℝ) ^ 9 :=
        (exp_neg_le_fact9_div (by linarith)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hz_18 9))
      have h1Rt : 0 < 1 + besselTailR0 q χ t := by
        have hnum : 32 * (362880 / (18 : ℝ) ^ 9) ≤ 1 / 2 := by norm_num
        linarith [(abs_le.mp hR0_t).1]
      dsimp only [Φ]
      rw [hsp.1]
      exact Real.log_mul (mul_pos (by norm_num) (hM.1 t)).ne' h1Rt.ne'
    exact (hlogM.add hlogR).congr_of_eventuallyEq hev
  have hderiv_eq_L1 : ∀ w : ℝ, w₀ ≤ w → deriv (fun t => Real.log (Φ t)) w = L1 w :=
    fun w hw => (hlog_d1 w hw).deriv
  have hlog_d2 : ∀ w : ℝ, w₁ ≤ w → HasDerivAt (deriv (fun t => Real.log (Φ t))) (L2 w) w := fun w hw => by
    have hw_gt : w₀ < w := by linarith only [hw, hw₁_eq]
    have hev : deriv (fun t => Real.log (Φ t)) =ᶠ[𝓝 w] L1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hw_gt) fun t ht => hderiv_eq_L1 t ht.le
    have hR := besselTail_ratio_derivs_and_bounds hq2 χ (hzw_ge w hw_gt.le)
    have h1R_ne : 1 + besselTailR0 q χ w ≠ 0 := by linarith [(abs_le.mp hR.2.2.1).1]
    have hM_d2 : HasDerivAt (fun t => α - besselTailH q t)
        (-4 * besselTailZ q w ^ 2 * (besselK0Ratio (besselTailZ q w) ^ 2 - 1)) w := by
      simpa [besselTailH, besselTailZ, c] using hM.2.2.1 w
    have hq_d : HasDerivAt (fun t => besselTailR1 q χ t / (1 + besselTailR0 q χ t))
        ((besselTailR2 q χ w * (1 + besselTailR0 q χ w) - besselTailR1 q χ w ^ 2) /
          (1 + besselTailR0 q χ w) ^ 2) w :=
      (hR.2.1.div (hR.1.const_add 1) h1R_ne).congr_deriv (by ring)
    exact (hM_d2.add hq_d).congr_of_eventuallyEq hev
  have hbounds_w : ∀ w : ℝ, w₁ ≤ w →
      (9 / 5 : ℝ) * besselTailZ q w ≤ -deriv (fun t => Real.log (Φ t)) w ∧
      -deriv (fun t => Real.log (Φ t)) w ≤ (21 / 10 : ℝ) * besselTailZ q w ∧
      (37 / 10 : ℝ) * besselTailZ q w ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ∧
      -iteratedDeriv 2 (fun t => Real.log (Φ t)) w ≤ (43 / 10 : ℝ) * besselTailZ q w := fun w hw => by
    have hw0 : w₀ ≤ w := by linarith only [hw, hw₁_eq]
    have hzw := hzw_ge w hw0
    have hR := besselTail_ratio_derivs_and_bounds hq2 χ hzw
    have hMb := hM.2.2.2 hα0 hα3 w (by dsimp only [besselTailZ, c] at hzw ⊢; exact hzw)
    dsimp only at hMb
    rw [show 2 * c * Real.exp (2 * w) = besselTailZ q w from rfl] at hMb
    have h1R_lo : (999 / 1000 : ℝ) ≤ 1 + besselTailR0 q χ w := by linarith [(abs_le.mp hR.2.2.1).1]
    have h1R_hi : 1 + besselTailR0 q χ w ≤ 1001 / 1000 := by linarith [(abs_le.mp hR.2.2.1).2]
    have hR1_div : |besselTailR1 q χ w / (1 + besselTailR0 q χ w)| ≤ 1 / 50 := by
      rw [abs_div, abs_of_pos (show 0 < 1 + besselTailR0 q χ w by linarith), div_le_iff₀ (by linarith)]
      linarith [hR.2.2.2.1]
    have hR2_div : |(besselTailR2 q χ w * (1 + besselTailR0 q χ w) - besselTailR1 q χ w ^ 2) /
        (1 + besselTailR0 q χ w) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (show 0 < (1 + besselTailR0 q χ w) ^ 2 by positivity), div_le_iff₀ (by positivity)]
      have hnum : |besselTailR2 q χ w * (1 + besselTailR0 q χ w) - besselTailR1 q χ w ^ 2| ≤
          |besselTailR2 q χ w| * (1 + besselTailR0 q χ w) + |besselTailR1 q χ w| ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos (show 0 < 1 + besselTailR0 q χ w by linarith), abs_pow]
      have hR1_sq : |besselTailR1 q χ w| ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith [hR.2.2.2.1, abs_nonneg (besselTailR1 q χ w)]
      nlinarith [hR.2.2.2.2, h1R_lo, h1R_hi]
    have hL1_val : deriv (fun t => Real.log (Φ t)) w = L1 w := hderiv_eq_L1 w hw0
    have hL2_val : iteratedDeriv 2 (fun t => Real.log (Φ t)) w = L2 w := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact (hlog_d2 w hw).deriv
    rw [hL1_val, hL2_val]; dsimp only [L1, L2]; unfold besselTailH
    have h1a := abs_le.mp hR1_div; have h2a := abs_le.mp hR2_div
    refine ⟨by linarith only [hMb.2.2.1, h1a.2, hzw], by linarith only [hMb.2.2.2, h1a.1, hzw],
      by linarith only [hMb.1, h2a.2, hzw], by linarith only [hMb.2.1, h2a.1, hzw]⟩
  have hzeq : ∀ w : ℝ, (2 * c) * Real.exp (2 * w) = besselTailZ q w := fun _ => rfl
  refine ⟨hw₁1, hc_pos, fun w hw => hpos_tail w (by linarith only [hw, hw₁_eq]),
    fun w hw => by rw [hderiv_eq_L1 w (by linarith only [hw, hw₁_eq])]; exact hlog_d1 w (by linarith only [hw, hw₁_eq]),
    fun w hw => by
      have h2 := hlog_d2 w hw
      rwa [show iteratedDeriv 2 (fun t => Real.log (Φ t)) w = L2 w by
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]; exact h2.deriv],
    fun w hw => by have hb := (hbounds_w w hw).1; have hz := hzw_ge w (by linarith only [hw, hw₁_eq]); linarith only [hb, hz],
    fun w hw => by have hb := (hbounds_w w hw).2.2.1; rw [mul_assoc, hzeq w]; exact hb,
    fun w hw => by have hb := (hbounds_w w hw).2.1; rw [mul_assoc, hzeq w]; exact hb,
    fun w hw => by have hb := (hbounds_w w hw).2.2.2; rw [mul_assoc, hzeq w]; exact hb,
    by have hb := hbounds_w w₁ le_rfl; have hz := hzw_ge w₁ (by linarith only [hw₁_eq]); linarith only [hb.1, hb.2.2.2, hz],
    by have hb := hbounds_w w₁ le_rfl; have hz := hzw_ge w₁ (by linarith only [hw₁_eq]); linarith only [hb.2.1, hb.2.2.1, hz]⟩

/-- **`GRH22c.1` (Universal All-Degree GORZ for ALL Complex Primitive Dirichlet Characters `χ ⊕ χ̄`):**
    For EVERY conductor `q ≥ 2`, EVERY primitive complex character `χ : DirichletCharacter ℂ q`
    (real OR complex non-real!), and EVERY degree `d ≥ 1`:
      `∃ N₀ : ℕ, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d n)`. -/
theorem universal_all_complex_primitive_dirichlet_all_deg_gorz {q : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) :
    ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma q χ) d n) := by
  have ht := complexCharSelfDualKernel_tail_log_bounds hq2 χ
  dsimp only at ht
  obtain ⟨hw₁1, hc_pos, hpos, hd1, hd2, hnp, h2lo, h1hi, h2hi, hsl, hsh⟩ := ht
  have hcont_pre : ContinuousOn (fun w => complexCharSelfDualKernel q χ (2 * w))
      (Set.Icc 0 (max 1 ((1 / 2 : ℝ) * Real.log (10 * (q : ℝ) / Real.pi)) + 1)) :=
    ((complexCharSelfDualKernel_eq_conv_and_even hq2 hprim).2.2.1.comp (continuous_const.mul continuous_id)).continuousOn
  have hgorz := tail_logConcave_expCurvature_kernel_gorz hw₁1
    (by positivity : 0 < (37 / 10 : ℝ) * (2 * (Real.pi / (q : ℝ))))
    (by positivity : 0 < (21 / 10 : ℝ) * (2 * (Real.pi / (q : ℝ))))
    (by positivity : 0 < (43 / 10 : ℝ) * (2 * (Real.pi / (q : ℝ))))
    hcont_pre hpos hd1 hd2 hnp h2lo h1hi h2hi hsl hsh
  intro d hd
  obtain ⟨N₀, hN₀⟩ := hgorz d hd
  refine ⟨N₀, fun n hn => ?_⟩
  refine jensenPoly_hyperbolic_of_geom_scale (c := 2) (lam := 4) (by norm_num) (by norm_num) (fun m => ?_) (hN₀ n hn)
  unfold complexCharSelfDualGamma
  rw [half_scale_even_moment_eq (complexCharSelfDualKernel q χ) m]; ring

-- ============================================================================
-- SECTION 4: CONCRETE COMPLEX NON-REAL ORDER-4 CHARACTER `χ₅ (mod 5)`
-- ============================================================================

/-- Explicit primitive complex non-real order-4 Dirichlet character `χ₅ (mod 5)`:
    `1 ↦ 1`, `2 ↦ I`, `3 ↦ -I`, `4 ↦ -1`, `0 ↦ 0` (`χ₅⁻¹ = χ̄₅ ≠ χ₅`, odd). -/
noncomputable def chi5Order4 : DirichletCharacter ℂ 5 where
  toFun := fun x : ZMod 5 =>
    match x.val with
    | 0 => 0
    | 1 => 1
    | 2 => Complex.I
    | 3 => -Complex.I
    | _ => -1
  map_one' := rfl
  map_mul' := fun x y => by
    rw [ZMod.val_mul]
    rcases x with ⟨_ | _ | _ | _ | _ | kx, hkx⟩ <;>
    rcases y with ⟨_ | _ | _ | _ | _ | ky, hky⟩ <;>
    first
    | (exfalso; lia)
    | (apply Complex.ext <;> simp only [ZMod.val, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
        norm_num)
  map_nonunit' := fun x hx => by
    rcases x with ⟨_ | _ | _ | _ | _ | k, hk⟩
    · rfl
    · exact False.elim (hx isUnit_one)
    · exact False.elim (hx (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), rfl⟩))
    · exact False.elim (hx (isUnit_iff_exists_inv.mpr ⟨(2 : ZMod 5), rfl⟩))
    · exact False.elim (hx (isUnit_iff_exists_inv.mpr ⟨(4 : ZMod 5), rfl⟩))
    · exfalso; lia

/-- `chi5Order4` is primitive mod `5`, genuinely complex non-real (`χ₅⁻¹ ≠ χ₅`), and odd. -/
theorem chi5Order4_isPrimitive_and_nonreal :
    chi5Order4.IsPrimitive ∧ chi5Order4⁻¹ ≠ chi5Order4 ∧ chi5Order4.Odd := by
  have h2 : chi5Order4 (2 : ZMod 5) = Complex.I := rfl
  have h4 : chi5Order4 (-1 : ZMod 5) = -1 := rfl
  have hne1 : chi5Order4 ≠ 1 := fun h => by
    have hval := congrArg (fun f : DirichletCharacter ℂ 5 => f (2 : ZMod 5)) h
    rw [h2] at hval
    have hu2 : IsUnit (2 : ZMod 5) := isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), rfl⟩
    rw [MulChar.one_apply hu2] at hval
    have him := congrArg Complex.im hval; simp at him
  have hprim : chi5Order4.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    have hdvd : chi5Order4.conductor ∣ 5 := DirichletCharacter.conductor_dvd_level chi5Order4
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd with h1 | h5
    · exact False.elim (hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1))
    · exact h5
  have hnonreal : chi5Order4⁻¹ ≠ chi5Order4 := fun h => by
    have hval := congrArg (fun f : DirichletCharacter ℂ 5 => f (2 : ZMod 5)) h
    rw [show chi5Order4⁻¹ (2 : ZMod 5) = starRingEnd ℂ (chi5Order4 (2 : ZMod 5)) from
      char_inv_eq_conj chi5Order4 2, h2, Complex.conj_I] at hval
    have him := congrArg Complex.im hval; simp at him; linarith
  exact ⟨hprim, hnonreal, h4⟩

/-- **`GRH22c.2` (Concrete Flagship Complex Non-Real Order-4 `χ₅` All-Degree GORZ & Pólya–GRH):**
    For the genuinely non-real order-4 character `χ₅ (mod 5)` (`χ₅⁻¹ = χ̄₅ ≠ χ₅`):
    1. For EVERY `d ≥ 1`, `∃ N₀, ∀ n ≥ N₀, IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma 5 chi5Order4) d n)`;
    2. Row-0 hyperbolicity + `(1/2, 1)` real-axis non-vanishing implies GRH simultaneously for BOTH `χ₅` and `χ̄₅`! -/
theorem chi5Order4_all_deg_gorz_and_polya_grh :
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma 5 chi5Order4) d n)) ∧
    ((∀ σ : ℝ, 1 / 2 < σ → σ < 1 → DirichletCharacter.LFunction chi5Order4 (σ : ℂ) ≠ 0) →
      (∀ d : ℕ, 1 ≤ d → IsHyperbolicRealPoly (jensenPoly (complexCharSelfDualGamma 5 chi5Order4) d 0)) →
      (∀ s : ℂ, DirichletCharacter.LFunction chi5Order4 s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) ∧
      (∀ s : ℂ, DirichletCharacter.LFunction chi5Order4⁻¹ s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2)) :=
  ⟨universal_all_complex_primitive_dirichlet_all_deg_gorz (by norm_num) chi5Order4_isPrimitive_and_nonreal.1,
   fun hnz hhyp => complex_char_polya_jensen_implies_grh (by norm_num) chi5Order4_isPrimitive_and_nonreal.1 hnz hhyp⟩

end

#print axioms jensenPoly_hyperbolic_of_geom_scale
#print axioms half_scale_even_moment_eq
#print axioms universal_all_complex_primitive_dirichlet_all_deg_gorz
#print axioms chi5Order4_isPrimitive_and_nonreal
#print axioms chi5Order4_all_deg_gorz_and_polya_grh

end ExactFlickerTheorem.RiemannHypothesis.Research.UniversalComplexCharAllDegGORZTheorems
