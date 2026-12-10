module

public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge
public import RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge

open Complex Real
open scoped Classical BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
  (normSq3D inv3D inv3D_divisorHyperbola_to_lemniscate)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (bangZeroCircleSwitch bangZeroCircleSwitch_zero)
open ExactFlickerTheorem.RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge
  (bangZeroCircleSwitch_hyperbola_lemniscate)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHThreeChannelDecoupledAlignmentBridge
  (erh_channel1_lemniscate_2dOMC_timing_alignment)

@[expose] public section

/-!
# Run 15 (`15-M5`) — Lemniscate Spine Unification (`Half 1 ℚ ↔ Half 2 ℂ`) &
  Prime Outer-Lobe Void vs. `LPF` → Square-Tip Monotonicity

Quarantined `ℝ`/`ℂ` bridge (`LAW-5` `< 350` lines) welding Half 1's pure-rational 3D conformal
inversion (`inv3D`) with Half 2's `#085` complex circle switch (`bangZeroCircleSwitch`):
1. `lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch`:
   - Embeds `inv3D Rsq (x, y, 0)` into `ℂ` via `inv3D_C Rsq z = Rsq * z / ‖z‖²` (exact compatibility
     on `ℚ × ℚ`);
   - Proves the exact reflection weld **`bangZeroCircleSwitch R z = -star (inv3D_C (R ^ 2) z)`**
     and identical squared radius `Complex.normSq (bangZeroCircleSwitch R z) = Complex.normSq (inv3D_C (R ^ 2) z) = R ^ 4 / Complex.normSq z` (`z ≠ 0`);
   - Proves the `45°` chart rotation `uRot45 z = ((1 - I) / √2) * z` sending `x * y = N` (`0 < N`)
     onto `(uRot45 ⟨x, y⟩ * uRot45 ⟨x, y⟩).re = 2 * N` and via `bangZeroCircleSwitch_hyperbola_lemniscate`
     onto Half 2's axis-aligned `#085` Lemniscate alongside Half 1's `inv3D_divisorHyperbola_to_lemniscate`.
2. `lemniscate_divisor_radius_monotone_lpf_to_sqrt`:
   Strict monotonicity of the inverted divisor squared radius `R^4 / (d^2 + (N/d)^2)` as `d` moves
   from `1` through `LPF(N)` up to the square tip `√N`, where it attains its maximum `R^4 / (2 N)`.
3. `lemniscate_prime_outer_lobe_void_iff`:
   Using `(1 + (d * u)^2) - (d^2 + u^2) = (d^2 - 1) * (u^2 - 1)`, proves that `Nat.Prime N` (`2 ≤ N`)
   holds if and only if no divisor lands strictly beyond the trivial-pair radius `R^4 / (1 + N^2)`
   on the outer lemniscate lobe, with `N.minFac` witnessing every composite `N`.
-/

-- ============================================================================
-- SECTION 1: HALF 1 (`inv3D`) ↔ HALF 2 (`bangZeroCircleSwitch`) REFLECTION WELD
-- ============================================================================

/-- Complex planar embedding of Half 1's rational 3D inversion `inv3D Rsq (x, y, 0)`. -/
noncomputable def inv3D_C (Rsq : ℝ) (z : ℂ) : ℂ :=
  ⟨Rsq * z.re / Complex.normSq z, Rsq * z.im / Complex.normSq z⟩

/-- Unitary `45°` chart rotation sending Half 1's divisor hyperbola `x * y = N`
    onto Half 2's axis-aligned hyperbola `Re(w²) = 2 N`. -/
noncomputable def uRot45 (z : ℂ) : ℂ :=
  (((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)) * z

/-- **Lemniscate Spine Unification (`15-M5` Theorem 1):**
    Welds Half 1's `inv3D` to Half 2's `bangZeroCircleSwitch` via exact reflection
    `bangZeroCircleSwitch R z = -star (inv3D_C (R ^ 2) z)`, identical squared radius
    `R ^ 4 / Complex.normSq z`, and the `45°` rotation `uRot45` mapping `x * y = N` directly onto
    Half 2's `#085` Lemniscate alongside Half 1's `inv3D_divisorHyperbola_to_lemniscate`. -/
theorem lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch :
    (∀ (Rsq x y : ℚ),
      let p := inv3D Rsq (x, y, 0)
      (inv3D_C (Rsq : ℝ) ⟨(x : ℝ), (y : ℝ)⟩).re = (p.1 : ℝ) ∧
      (inv3D_C (Rsq : ℝ) ⟨(x : ℝ), (y : ℝ)⟩).im = (p.2.1 : ℝ) ∧
      p.2.2 = 0) ∧
    (∀ (R : ℝ) (z : ℂ), bangZeroCircleSwitch R z = -star (inv3D_C (R ^ 2) z)) ∧
    (∀ (R : ℝ) {z : ℂ}, z ≠ 0 →
      Complex.normSq (bangZeroCircleSwitch R z) = Complex.normSq (inv3D_C (R ^ 2) z) ∧
      Complex.normSq (inv3D_C (R ^ 2) z) = R ^ 4 / Complex.normSq z) ∧
    (∀ {N x y : ℝ}, 0 < N → x * y = N →
      (uRot45 ⟨x, y⟩ * uRot45 ⟨x, y⟩).re = 2 * N ∧
      let w := bangZeroCircleSwitch (Real.sqrt (2 * N)) (uRot45 ⟨x, y⟩)
      (w.re ^ 2 + w.im ^ 2) ^ 2 = (2 * N) * (w.re ^ 2 - w.im ^ 2) ∧
      bangZeroCircleSwitch (Real.sqrt (2 * N)) 0 = 0) ∧
    (∀ (Rsq N x y : ℚ), N ≠ 0 → x * y = N →
      let (X, Y, _) := inv3D Rsq (x, y, 0)
      (X ^ 2 + Y ^ 2) ^ 2 = (Rsq ^ 2 / N) * X * Y) := by
  have hcompat : ∀ (Rsq x y : ℚ),
      let p := inv3D Rsq (x, y, 0)
      (inv3D_C (Rsq : ℝ) ⟨(x : ℝ), (y : ℝ)⟩).re = (p.1 : ℝ) ∧
      (inv3D_C (Rsq : ℝ) ⟨(x : ℝ), (y : ℝ)⟩).im = (p.2.1 : ℝ) ∧
      p.2.2 = 0 := by
    intro Rsq x y
    have hns : Complex.normSq (⟨(x : ℝ), (y : ℝ)⟩ : ℂ) = ((normSq3D (x, y, 0) : ℚ) : ℝ) := by
      rw [Complex.normSq_apply]; unfold normSq3D; dsimp only; push_cast; ring
    unfold inv3D_C inv3D; dsimp only
    rw [hns]
    exact ⟨by push_cast; rfl, by push_cast; rfl, by simp⟩
  have hweld : ∀ (R : ℝ) (z : ℂ), bangZeroCircleSwitch R z = -star (inv3D_C (R ^ 2) z) := by
    intro R z
    unfold bangZeroCircleSwitch inv3D_C
    rw [← Complex.ofReal_pow, div_eq_mul_inv, neg_mul, Complex.star_def]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.inv_re, Complex.inv_im, zero_mul, sub_zero]
      ring
    · simp only [Complex.neg_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.inv_re, Complex.inv_im, zero_mul, add_zero]
      ring
  have hrad : ∀ (R : ℝ) {z : ℂ}, z ≠ 0 →
      Complex.normSq (bangZeroCircleSwitch R z) = Complex.normSq (inv3D_C (R ^ 2) z) ∧
      Complex.normSq (inv3D_C (R ^ 2) z) = R ^ 4 / Complex.normSq z := by
    intro R z hz
    have hns_ne : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
    have hz_sq : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by rw [Complex.normSq_apply]; ring
    refine ⟨by rw [hweld R z, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj], ?_⟩
    unfold inv3D_C
    rw [Complex.normSq_apply]; dsimp only
    calc (R ^ 2 * z.re / Complex.normSq z) * (R ^ 2 * z.re / Complex.normSq z) +
          (R ^ 2 * z.im / Complex.normSq z) * (R ^ 2 * z.im / Complex.normSq z)
        = R ^ 4 * (z.re ^ 2 + z.im ^ 2) / (Complex.normSq z) ^ 2 := by ring
      _ = R ^ 4 * Complex.normSq z / (Complex.normSq z) ^ 2 := by rw [hz_sq]
      _ = R ^ 4 / Complex.normSq z := by rw [sq, mul_div_mul_right _ _ hns_ne]
  have hrot : ∀ {N x y : ℝ}, 0 < N → x * y = N →
      (uRot45 ⟨x, y⟩ * uRot45 ⟨x, y⟩).re = 2 * N ∧
      let w := bangZeroCircleSwitch (Real.sqrt (2 * N)) (uRot45 ⟨x, y⟩)
      (w.re ^ 2 + w.im ^ 2) ^ 2 = (2 * N) * (w.re ^ 2 - w.im ^ 2) ∧
      bangZeroCircleSwitch (Real.sqrt (2 * N)) 0 = 0 := by
    intro N x y hN hxy
    have hrot_sq : (((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)) *
        (((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)) = -Complex.I := by
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hnum : ((1 : ℂ) - Complex.I) * ((1 : ℂ) - Complex.I) = -(2 : ℂ) * Complex.I := by
        linear_combination Complex.I_mul_I
      rw [div_mul_div_comm, hsq2, hnum, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]; ring
    have hu_sq : uRot45 ⟨x, y⟩ * uRot45 ⟨x, y⟩ = (-Complex.I) * (⟨x, y⟩ * ⟨x, y⟩) := by
      unfold uRot45
      calc (((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)) * ⟨x, y⟩ *
            ((((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)) * ⟨x, y⟩)
          = ((((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ)) *
              (((1 : ℂ) - Complex.I) / (Real.sqrt 2 : ℂ))) * (⟨x, y⟩ * ⟨x, y⟩) := by ring
        _ = (-Complex.I) * (⟨x, y⟩ * ⟨x, y⟩) := by rw [hrot_sq]
    have hhyp : (uRot45 ⟨x, y⟩ * uRot45 ⟨x, y⟩).re = 2 * N := by
      rw [hu_sq]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg]
      linarith
    have hu_ne : uRot45 ⟨x, y⟩ ≠ 0 := fun h0 => by
      rw [h0, zero_mul, Complex.zero_re] at hhyp; linarith
    exact ⟨hhyp, bangZeroCircleSwitch_hyperbola_lemniscate (by linarith) hu_ne hhyp⟩
  exact ⟨hcompat, hweld, hrad, hrot, erh_channel1_lemniscate_2dOMC_timing_alignment.1.2.2.2.2⟩

-- ============================================================================
-- SECTION 2: `LPF` → SQUARE-TIP MONOTONICITY ON THE INVERTED LEMNISCATE
-- ============================================================================

/-- **Lemniscate Divisor Radius Monotonicity from `LPF` to Square Tip (`15-M5` Theorem 2):**
    For `0 < R`, `0 < N`, `0 < d₁ < d₂`, and `d₁ * d₂ < N` (in particular whenever `d₂ ≤ √N`),
    the inverted squared radius `R^4 / (d^2 + (N / d)^2)` strictly increases toward the square-tip
    maximum `R^4 / (2 N)` attained at `d = √N`. -/
theorem lemniscate_divisor_radius_monotone_lpf_to_sqrt
    {R N d₁ d₂ : ℝ} (hR : 0 < R) (hN : 0 < N) (hd₁ : 0 < d₁) (h12 : d₁ < d₂)
    (hprod : d₁ * d₂ < N) :
    R ^ 4 / (d₁ ^ 2 + (N / d₁) ^ 2) < R ^ 4 / (d₂ ^ 2 + (N / d₂) ^ 2) ∧
    (∀ d : ℝ, 0 < d → R ^ 4 / (d ^ 2 + (N / d) ^ 2) ≤ R ^ 4 / (2 * N)) ∧
    R ^ 4 / ((Real.sqrt N) ^ 2 + (N / Real.sqrt N) ^ 2) = R ^ 4 / (2 * N) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ h12
  have hdiff : (d₁ ^ 2 + (N / d₁) ^ 2) - (d₂ ^ 2 + (N / d₂) ^ 2) =
      (d₂ ^ 2 - d₁ ^ 2) * (N ^ 2 - (d₁ * d₂) ^ 2) / (d₁ ^ 2 * d₂ ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd₁.ne') (pow_ne_zero 2 hd₂.ne'))]
    have h1 : (N / d₁) ^ 2 * d₁ ^ 2 = N ^ 2 := by rw [← mul_pow, div_mul_cancel₀ N hd₁.ne']
    have h2 : (N / d₂) ^ 2 * d₂ ^ 2 = N ^ 2 := by rw [← mul_pow, div_mul_cancel₀ N hd₂.ne']
    linear_combination d₂ ^ 2 * h1 - d₁ ^ 2 * h2
  have hden_lt : d₂ ^ 2 + (N / d₂) ^ 2 < d₁ ^ 2 + (N / d₁) ^ 2 := by
    have hpos1 : 0 < d₂ ^ 2 - d₁ ^ 2 := by nlinarith
    have hpos2 : 0 < N ^ 2 - (d₁ * d₂) ^ 2 := by nlinarith [mul_pos hd₁ hd₂]
    have hpos3 : 0 < d₁ ^ 2 * d₂ ^ 2 := by positivity
    have hdiv_pos : 0 < (d₂ ^ 2 - d₁ ^ 2) * (N ^ 2 - (d₁ * d₂) ^ 2) / (d₁ ^ 2 * d₂ ^ 2) :=
      div_pos (mul_pos hpos1 hpos2) hpos3
    linarith
  have hmono : R ^ 4 / (d₁ ^ 2 + (N / d₁) ^ 2) < R ^ 4 / (d₂ ^ 2 + (N / d₂) ^ 2) :=
    div_lt_div_of_pos_left (pow_pos hR 4) (by positivity) hden_lt
  have hmax : ∀ d : ℝ, 0 < d → R ^ 4 / (d ^ 2 + (N / d) ^ 2) ≤ R ^ 4 / (2 * N) := fun d hd => by
    have hsq_nn : 0 ≤ (d - N / d) ^ 2 := sq_nonneg _
    have hmul : d * (N / d) = N := mul_div_cancel₀ N hd.ne'
    have h2N : 2 * N ≤ d ^ 2 + (N / d) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (pow_pos hR 4).le (by linarith) h2N
  have htip : R ^ 4 / ((Real.sqrt N) ^ 2 + (N / Real.sqrt N) ^ 2) = R ^ 4 / (2 * N) := by
    have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN.le
    have hdivN : (N / Real.sqrt N) ^ 2 = N := by
      rw [div_pow, hsqN, sq, mul_div_cancel_right₀ N hN.ne']
    rw [hsqN, hdivN, two_mul]
  exact ⟨hmono, hmax, htip⟩

/-- Specialization of `lemniscate_divisor_radius_monotone_lpf_to_sqrt` to `d₂ ≤ √N`. -/
theorem lemniscate_divisor_radius_monotone_of_le_sqrt
    {R N d₁ d₂ : ℝ} (hR : 0 < R) (hN : 0 < N) (hd₁ : 0 < d₁) (h12 : d₁ < d₂)
    (hsq : d₂ ≤ Real.sqrt N) :
    R ^ 4 / (d₁ ^ 2 + (N / d₁) ^ 2) < R ^ 4 / (d₂ ^ 2 + (N / d₂) ^ 2) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ h12
  have hprod : d₁ * d₂ < N := by
    have h1 : d₁ * d₂ < d₂ * d₂ := mul_lt_mul_of_pos_right h12 hd₂
    have h2 : d₂ * d₂ ≤ (Real.sqrt N) ^ 2 := by rw [sq]; exact mul_le_mul hsq hsq hd₂.le (Real.sqrt_nonneg N)
    linarith [Real.sq_sqrt hN.le]
  exact (lemniscate_divisor_radius_monotone_lpf_to_sqrt hR hN hd₁ h12 hprod).1

-- ============================================================================
-- SECTION 3: PRIME OUTER-LOBE VOID EQUIVALENCE & COMPOSITE `minFac` WITNESS
-- ============================================================================

/-- **Prime Outer-Lobe Void Equivalence (`15-M5` Theorem 3):**
    Using `(1 + (d * u)^2) - (d^2 + u^2) = (d^2 - 1) * (u^2 - 1)`, proves that for every `N ≥ 2`
    and `R > 0`, `N` is prime if and only if no divisor of `N` lies strictly beyond the trivial-pair
    inverted radius `R^4 / (1 + N^2)` (equivalently on both `inv3D_C` and `bangZeroCircleSwitch`),
    and whenever `¬ Nat.Prime N`, `N.minFac` witnesses the outer lemniscate lobe. -/
theorem lemniscate_prime_outer_lobe_void_iff {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) :
    (∀ d u : ℝ, (1 + (d * u) ^ 2) - (d ^ 2 + u ^ 2) = (d ^ 2 - 1) * (u ^ 2 - 1)) ∧
    (Nat.Prime N ↔
      (N.divisors.filter (fun (d : ℕ) =>
        R ^ 4 / (1 + (N : ℝ) ^ 2) <
          R ^ 4 / ((d : ℝ) ^ 2 + ((N / d : ℕ) : ℝ) ^ 2))) = ∅) ∧
    (¬ Nat.Prime N →
      N.minFac ∈ (N.divisors.filter (fun (d : ℕ) =>
        R ^ 4 / (1 + (N : ℝ) ^ 2) <
          R ^ 4 / ((d : ℝ) ^ 2 + ((N / d : ℕ) : ℝ) ^ 2))) ∧
      R ^ 4 / (1 + (N : ℝ) ^ 2) <
        R ^ 4 / ((N.minFac : ℝ) ^ 2 + ((N / N.minFac : ℕ) : ℝ) ^ 2) ∧
      Complex.normSq (inv3D_C (R ^ 2) ⟨1, (N : ℝ)⟩) <
        Complex.normSq (inv3D_C (R ^ 2) ⟨(N.minFac : ℝ), ((N / N.minFac : ℕ) : ℝ)⟩)) := by
  have hfac_id : ∀ d u : ℝ, (1 + (d * u) ^ 2) - (d ^ 2 + u ^ 2) = (d ^ 2 - 1) * (u ^ 2 - 1) :=
    fun d u => by ring
  have hcomp : ¬ Nat.Prime N →
      N.minFac ∈ (N.divisors.filter (fun (d : ℕ) =>
        R ^ 4 / (1 + (N : ℝ) ^ 2) <
          R ^ 4 / ((d : ℝ) ^ 2 + ((N / d : ℕ) : ℝ) ^ 2))) ∧
      R ^ 4 / (1 + (N : ℝ) ^ 2) <
        R ^ 4 / ((N.minFac : ℝ) ^ 2 + ((N / N.minFac : ℕ) : ℝ) ^ 2) ∧
      Complex.normSq (inv3D_C (R ^ 2) ⟨1, (N : ℝ)⟩) <
        Complex.normSq (inv3D_C (R ^ 2) ⟨(N.minFac : ℝ), ((N / N.minFac : ℕ) : ℝ)⟩) := by
    intro hnotp
    set d : ℕ := N.minFac
    set u : ℕ := N / d
    have hN0 : N ≠ 0 := by linarith
    have hd_prime : Nat.Prime d := Nat.minFac_prime (by linarith)
    have hd_dvd : d ∣ N := Nat.minFac_dvd N
    have hdu : d * u = N := Nat.mul_div_cancel' hd_dvd
    have hd_sq : d ^ 2 ≤ N := Nat.minFac_sq_le_self (by linarith) hnotp
    have hd_le_u : d ≤ u := Nat.le_of_mul_le_mul_left (by rw [hdu, ← sq]; exact hd_sq) hd_prime.pos
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_prime.two_le
    have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (le_trans hd_prime.two_le hd_le_u)
    have hNR : (N : ℝ) = (d : ℝ) * (u : ℝ) := by exact_mod_cast hdu.symm
    have hden_lt : (d : ℝ) ^ 2 + (u : ℝ) ^ 2 < 1 + (N : ℝ) ^ 2 := by
      have hid := hfac_id (d : ℝ) (u : ℝ)
      rw [← hNR] at hid
      have hpos : 0 < ((d : ℝ) ^ 2 - 1) * ((u : ℝ) ^ 2 - 1) := mul_pos (by nlinarith) (by nlinarith)
      linarith
    have hrad_lt : R ^ 4 / (1 + (N : ℝ) ^ 2) < R ^ 4 / ((d : ℝ) ^ 2 + (u : ℝ) ^ 2) :=
      div_lt_div_of_pos_left (pow_pos hR 4) (by nlinarith) hden_lt
    have hmem : d ∈ N.divisors.filter (fun (k : ℕ) =>
        R ^ 4 / (1 + (N : ℝ) ^ 2) < R ^ 4 / ((k : ℝ) ^ 2 + ((N / k : ℕ) : ℝ) ^ 2)) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hN0⟩, hrad_lt⟩
    have htriv_ne : (⟨1, (N : ℝ)⟩ : ℂ) ≠ 0 := fun h => by
      have hre := congrArg Complex.re h
      rw [Complex.zero_re] at hre; dsimp only at hre; linarith
    have hmin_ne : (⟨(d : ℝ), (u : ℝ)⟩ : ℂ) ≠ 0 := fun h => by
      have hre := congrArg Complex.re h
      rw [Complex.zero_re] at hre; dsimp only at hre; linarith
    have hns1 : Complex.normSq (inv3D_C (R ^ 2) ⟨1, (N : ℝ)⟩) = R ^ 4 / (1 + (N : ℝ) ^ 2) := by
      rw [(lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch.2.2.1 R htriv_ne).2,
        Complex.normSq_apply]; dsimp only; congr 1; ring
    have hns2 : Complex.normSq (inv3D_C (R ^ 2) ⟨(d : ℝ), (u : ℝ)⟩) =
        R ^ 4 / ((d : ℝ) ^ 2 + (u : ℝ) ^ 2) := by
      rw [(lemniscate_half1_inv3D_eq_half2_bangZeroCircleSwitch.2.2.1 R hmin_ne).2,
        Complex.normSq_apply]; dsimp only; congr 1; ring
    exact ⟨hmem, hrad_lt, by rw [hns1, hns2]; exact hrad_lt⟩
  refine ⟨hfac_id, ⟨fun hprime => ?_, fun hemp => ?_⟩, hcomp⟩
  · refine Finset.eq_empty_iff_forall_notMem.mpr fun d hd => ?_
    obtain ⟨hd_div, hlt⟩ := Finset.mem_filter.mp hd
    rcases hprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mem_divisors hd_div) with rfl | rfl
    · simp only [Nat.cast_one, one_pow, Nat.div_one] at hlt
      exact lt_irrefl _ hlt
    · rw [Nat.div_self (by linarith)] at hlt
      simp only [Nat.cast_one, one_pow] at hlt
      rw [add_comm ((d : ℝ) ^ 2) 1] at hlt
      exact lt_irrefl _ hlt
  · by_contra hnotp
    have hmem := (hcomp hnotp).1
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem

end
end ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge
