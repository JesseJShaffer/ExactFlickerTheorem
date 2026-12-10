module

public import RiemannHypothesis.Research.ProjectiveHyperbolaAndGaussFoldBridge
public import RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
public import RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge
public import RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
public import RiemannHypothesis.Research.ProjRatHemisphereBridge
public import RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
public import Operations.ReciprocityRules.ComplexReciprocalRules
public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import ExactSpecies.Catalan.AdditionalCatalan

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ModularSignatures
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedSiegelFixedPointEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedNoSiegelZeroDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ProjRatHemisphereBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge

/-!
# Projective Circle (`PC-1`), Conic Charts (`PC-3`), Lemniscate / `Ω = 2` Inversion (`PC-5`), and Catalan `G = L(2, χ₋₄)` Weld

1. **Hyperbola Character Fold Bridge:**
   Bridges `ProjectiveHyperbolaAndGaussFoldBridge.epsteinDivisorSumDiscrete` to
   `ExactFlickerEpsteinSiegelPositivityBridge.epsteinDivisorSum` (`rfl`), proves the doubled
   hyperbola fold `2 * r_D(n) = ∑_{d ∣ n} (χ(d) + χ(n / d))`, and proves extinction
   `epsteinDivisorSum χ n = 0` whenever `χ n = -1` (`QuadMultCharZ χ`).
2. **`PC-1` Cayley Projected Circle & Orientable Double Cover (`PC-GUARD-1`):**
   Defines `cayleyProjCircle x = (1 + i x) / (1 - i x)`, proves `‖cayleyProjCircle x‖ = 1`
   and conjugation under `x ↦ -x`, aligns `cayleyProjCircle (p / q)` identically with
   `projRatToCircle [p : q]`, and proves the half-angle double-cover monodromy `-1` at `2π`
   and `+1` at `4π`.
3. **`PC-3` Projective Hyperbola Conic Charts:**
   Formalizes the two projective charts `(m^2) * n = n * m^2` and `1 * (n * s^2) = n * s^2`
   on `[X : Y : Z]` together with the smooth chart transition `s = 1 / m` on `m ≠ 0`.
4. **`PC-5` `#085` `bangZeroCircleSwitch` Lemniscate & `Ω = 2` Inversion Circle Through `!0`:**
   Proves that `bangZeroCircleSwitch (√n)` maps both `(z * z).re = n` and `(z * z).re = -n`
   hyperbolas to the Bernoulli lemniscate `(u^2 + v^2)^2 = ± n (u^2 - v^2)` pinched at `!0`,
   and proves that `1 / (z * z)` maps `(z * z).re = n` (`n > 0`) onto the circle
   `‖1 / (z * z) - 1 / (2n)‖ = 1 / (2n)` passing through `0`.
5. **Catalan `G = L(2, χ₋₄)` Weighting & Gaussian Squarefree Density Weld (`#031`):**
   Proves `∑' n, (catalanWeightQ n : ℂ) = L(2, char4C)`, packages the `char4C` primitivity /
   oddness / self-involution / `rootNumber = 1` / `IsRealCharLift 4 char4C chi4Int` witnesses,
   and welds `lambdaDedekindComplexAnchor 4 chi4Int 2 A = (1 / 6) * L(2, char4C)` (`0 < A.re`)
   with `1 / (ζ(2) * L(2, char4C)) = 6 / (π^2 * L(2, char4C))`, `mobiusUnitDiskU 2 = 1 / 2`,
   and `xiZiComplexAnchor_duality_invariance_and_deriv_zero`.
-/

-- ============================================================================
-- SECTION 1: HYPERBOLA CHARACTER FOLD BRIDGE
-- ============================================================================

/-- Definitional bridge from Track 1's `epsteinDivisorSumDiscrete` to `epsteinDivisorSum`. -/
theorem epsteinDivisorSumDiscrete_eq_epsteinDivisorSum (χ : ℤ → ℤ) (n : ℕ) :
    ProjectiveHyperbolaAndGaussFoldBridge.epsteinDivisorSumDiscrete χ n =
      epsteinDivisorSum χ n := rfl

/-- Doubled hyperbola fold: pairing complementary divisors `d` and `n / d` across `n.divisors`. -/
theorem epsteinDivisorSum_doubled_fold (χ : ℤ → ℤ) (n : ℕ) :
    2 * epsteinDivisorSum χ n =
      ∑ d ∈ n.divisors, (χ (d : ℤ) + χ ((n / d : ℕ) : ℤ)) := by
  unfold epsteinDivisorSum
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · refine (Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_).symm
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hn0
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hn0
      rw [← h1, ← h2, heq]
    · intro d hd
      refine ⟨n / d,
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn0
    · intro _ _; rfl

/-- Hyperbola pair cancellation: whenever `χ n = -1` under `QuadMultCharZ χ`,
    every complementary divisor pair `(d, n / d)` cancels to `0`, forcing `epsteinDivisorSum χ n = 0`. -/
theorem epsteinDivisorSum_zero_of_character_neg_one {χ : ℤ → ℤ}
    (hχ : QuadMultCharZ χ) {n : ℕ} (hn : χ (n : ℤ) = -1) :
    epsteinDivisorSum χ n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · unfold epsteinDivisorSum; simp
  · have hfold := epsteinDivisorSum_doubled_fold χ n
    have hsum0 : (∑ d ∈ n.divisors, (χ (d : ℤ) + χ ((n / d : ℕ) : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hmul : χ (d : ℤ) * χ ((n / d : ℕ) : ℤ) = -1 := by
        rw [← hχ.map_mul, hdn, hn]
      have hu : IsUnit (χ (d : ℤ)) :=
        ⟨⟨χ (d : ℤ), -χ ((n / d : ℕ) : ℤ),
          by linear_combination -hmul, by linear_combination -hmul⟩, rfl⟩
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (Int.isUnit_iff_abs_eq.mp hu) with h1 | hm1
      · rw [h1] at hmul ⊢; linarith
      · rw [hm1] at hmul ⊢; linarith
    rw [hsum0] at hfold
    linarith

-- ============================================================================
-- SECTION 2: `PC-1` CAYLEY PROJECTED CIRCLE & ORIENTABLE DOUBLE COVER
-- ============================================================================

/-- Stereographic / Cayley projection from `ℝ` onto `S¹ ⊂ ℂ`: `x ↦ (1 + i x) / (1 - i x)`. -/
noncomputable def cayleyProjCircle (x : ℝ) : ℂ :=
  (1 + Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ))

/-- Every image point of `cayleyProjCircle` has unit norm, and sign reversal `x ↦ -x`
    corresponds to complex conjugation on `S¹`. -/
theorem cayleyProjCircle_norm_and_sign_flip (x : ℝ) :
    ‖cayleyProjCircle x‖ = 1 ∧
    cayleyProjCircle (-x) = starRingEnd ℂ (cayleyProjCircle x) := by
  have hden : 1 - Complex.I * (x : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hconj : starRingEnd ℂ (1 - Complex.I * (x : ℂ)) = 1 + Complex.I * (x : ℂ) := by
    apply Complex.ext <;> simp
  refine ⟨?_, ?_⟩
  · unfold cayleyProjCircle
    rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]
  · unfold cayleyProjCircle
    rw [map_div₀, map_add, map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    ring

/-- Exact alignment between `cayleyProjCircle (p / q)` and `ProjRatHemisphereBridge.projRatToCircle u`
    for every `u : ProjRat` with `u.q ≠ 0`. -/
theorem cayleyProjCircle_rat_eq_projRat (u : ProjRat) (hq : u.q ≠ 0) :
    cayleyProjCircle ((u.p : ℝ) / (u.q : ℝ)) = projRatToCircle u := by
  unfold cayleyProjCircle projRatToCircle ProjRat.cayleyCone
  dsimp only
  have hqC : (u.q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hnormC : ((u.q ^ 2 + u.p ^ 2 : ℤ) : ℂ) ≠ 0 := by
    have h0 := projNorm_pos u
    unfold ProjRat.projNorm at h0
    exact_mod_cast (by linarith only [h0] : u.q ^ 2 + u.p ^ 2 ≠ 0)
  have hden1 : 1 - Complex.I * (((u.p : ℝ) / (u.q : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  rw [div_eq_div_iff hden1 hnormC]
  push_cast
  have hq2 : (u.q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hqC
  apply mul_right_cancel₀ hq2
  have hL : (1 + Complex.I * ((u.p : ℂ) / (u.q : ℂ))) *
      ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) * (u.q : ℂ) ^ 2 =
      ((u.q : ℂ) + Complex.I * (u.p : ℂ)) * (u.q : ℂ) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2) := by
    field_simp [hqC]
  have hR : ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 + Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
      (1 - Complex.I * ((u.p : ℂ) / (u.q : ℂ))) * (u.q : ℂ) ^ 2 =
      ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 + Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
        ((u.q : ℂ) - Complex.I * (u.p : ℂ)) * (u.q : ℂ) := by
    field_simp [hqC]
  rw [hL, hR]
  calc ((u.q : ℂ) + Complex.I * (u.p : ℂ)) * (u.q : ℂ) * ((u.q : ℂ) ^ 2 + (u.p : ℂ) ^ 2)
      = ((u.q : ℂ) + Complex.I * (u.p : ℂ)) * (u.q : ℂ) *
          ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 * Complex.I ^ 2) := by rw [Complex.I_sq]; ring
    _ = (((u.q : ℂ) ^ 2 + (Complex.I ^ 2) * (u.p : ℂ) ^ 2) +
          Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
          ((u.q : ℂ) - Complex.I * (u.p : ℂ)) * (u.q : ℂ) := by ring
    _ = ((u.q : ℂ) ^ 2 - (u.p : ℂ) ^ 2 + Complex.I * (2 * (u.q : ℂ) * (u.p : ℂ))) *
          ((u.q : ℂ) - Complex.I * (u.p : ℂ)) * (u.q : ℂ) := by rw [Complex.I_sq]; ring

/-- **`PC-GUARD-1` Orientable Double Cover & Half-Angle Monodromy:**
    `exp(i θ / 2)` flips sign under `θ ↦ θ + 2π`, returns to itself under `θ ↦ θ + 4π`,
    and squares to `exp(i θ)`. -/
theorem doubleCover_monodromy_and_halfAngle (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) / 2) =
      -Complex.exp (Complex.I * (θ : ℂ) / 2) ∧
    Complex.exp (Complex.I * ((θ + 4 * Real.pi : ℝ) : ℂ) / 2) =
      Complex.exp (Complex.I * (θ : ℂ) / 2) ∧
    (Complex.exp (Complex.I * (θ : ℂ) / 2)) ^ 2 = Complex.exp (Complex.I * (θ : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) / 2 =
        Complex.I * (θ : ℂ) / 2 + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · rw [show Complex.I * ((θ + 4 * Real.pi : ℝ) : ℂ) / 2 =
        Complex.I * (θ : ℂ) / 2 + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [sq, ← Complex.exp_add]
    congr 1
    ring

-- ============================================================================
-- SECTION 3: `PC-3` PROJECTIVE HYPERBOLA CONIC CHARTS
-- ============================================================================

/-- **`PC-3` Projective Hyperbola Conic Charts (`X * Y = n * Z^2`):**
    Chart 1 `(m^2 : n : m)` satisfies `(m^2) * n = n * m^2`, Chart 2 `(1 : n * s^2 : s)`
    satisfies `1 * (n * s^2) = n * s^2`, and on `m ≠ 0` they glue via the smooth transition
    `s = 1 / m` with scaling factor `s^2 = 1 / m^2`. -/
theorem projective_hyperbola_conic_charts (n m s : ℝ) :
    ((m ^ 2) * n = n * m ^ 2 ∧ 1 * (n * s ^ 2) = n * s ^ 2) ∧
    (m ≠ 0 → s = 1 / m →
      s ^ 2 * m ^ 2 = 1 ∧
      s ^ 2 * n = n * s ^ 2 ∧
      s ^ 2 * m = s ∧
      m ^ 2 * (n * s ^ 2) = n ∧
      m ^ 2 * s = m ∧
      HasDerivAt (fun x : ℝ => 1 / x) (-(1 / m ^ 2)) m) := by
  refine ⟨⟨by ring, by ring⟩, fun hm hs => ?_⟩
  subst hs
  refine ⟨by field_simp [hm], by ring, by field_simp [hm], by field_simp [hm],
    by field_simp [hm], ?_⟩
  exact (((hasDerivAt_const m (1 : ℝ)).div (hasDerivAt_id m) hm)).congr_deriv (by simp [div_eq_mul_inv])

-- ============================================================================
-- SECTION 4: `PC-5` `#085` `bangZeroCircleSwitch` LEMNISCATE & `Ω = 2` CIRCLE
-- ============================================================================

private lemma bangZeroCircleSwitch_re_im_normSq {n : ℝ} (hn : 0 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    let w := bangZeroCircleSwitch (Real.sqrt n) z
    w.re = -(n * z.re / Complex.normSq z) ∧
    w.im = n * z.im / Complex.normSq z ∧
    w.re ^ 2 + w.im ^ 2 = n ^ 2 / Complex.normSq z := by
  dsimp only
  set w := bangZeroCircleSwitch (Real.sqrt n) z
  have hns_ne : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hsq_n : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn]
  have hw_eq : w = -((n : ℝ) : ℂ) * z⁻¹ := by
    dsimp only [w]; unfold bangZeroCircleSwitch
    rw [hsq_n, div_eq_mul_inv]
  have hw_re : w.re = -(n * z.re / Complex.normSq z) := by
    rw [hw_eq, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]
    ring
  have hw_im : w.im = n * z.im / Complex.normSq z := by
    rw [hw_eq, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]
    ring
  have hz_ns : z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by
    rw [Complex.normSq_apply]; ring
  refine ⟨hw_re, hw_im, ?_⟩
  rw [hw_re, hw_im]
  calc (-(n * z.re / Complex.normSq z)) ^ 2 + (n * z.im / Complex.normSq z) ^ 2
      = n ^ 2 * (z.re ^ 2 + z.im ^ 2) / (Complex.normSq z) ^ 2 := by ring
    _ = n ^ 2 * Complex.normSq z / (Complex.normSq z) ^ 2 := by rw [hz_ns]
    _ = n ^ 2 / Complex.normSq z := by field_simp [hns_ne]

/-- **`PC-5` Lemniscate Image of Rectangular Hyperbola `(z * z).re = n` under `bangZeroCircleSwitch`:**
    Maps `(z * z).re = n` (`0 ≤ n`, `z ≠ 0`) onto the Bernoulli lemniscate
    `(w.re^2 + w.im^2)^2 = n * (w.re^2 - w.im^2)`, pinched cleanly at `!0` (`0 ↦ 0`). -/
theorem bangZeroCircleSwitch_hyperbola_lemniscate {n : ℝ} (hn : 0 ≤ n) {z : ℂ}
    (hz : z ≠ 0) (hhyp : (z * z).re = n) :
    let w := bangZeroCircleSwitch (Real.sqrt n) z
    (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2) ∧
    bangZeroCircleSwitch (Real.sqrt n) 0 = 0 := by
  dsimp only
  refine ⟨?_, bangZeroCircleSwitch_zero (Real.sqrt n)⟩
  obtain ⟨hw_re, hw_im, hsum⟩ := bangZeroCircleSwitch_re_im_normSq hn hz
  have hz2_re : z.re ^ 2 - z.im ^ 2 = n := by
    have hre : (z * z).re = z.re ^ 2 - z.im ^ 2 := by rw [Complex.mul_re]; ring
    linarith
  have hdiff : (bangZeroCircleSwitch (Real.sqrt n) z).re ^ 2 -
      (bangZeroCircleSwitch (Real.sqrt n) z).im ^ 2 = n ^ 3 / (Complex.normSq z) ^ 2 := by
    rw [hw_re, hw_im]
    calc (-(n * z.re / Complex.normSq z)) ^ 2 - (n * z.im / Complex.normSq z) ^ 2
        = n ^ 2 * (z.re ^ 2 - z.im ^ 2) / (Complex.normSq z) ^ 2 := by ring
      _ = n ^ 2 * n / (Complex.normSq z) ^ 2 := by rw [hz2_re]
      _ = n ^ 3 / (Complex.normSq z) ^ 2 := by ring
  rw [hsum, hdiff]
  ring

/-- Conjugate `-n` hyperbola branch `(z * z).re = -n` under `bangZeroCircleSwitch (√n)`,
    giving the rotated lemniscate `(w.re^2 + w.im^2)^2 = -n * (w.re^2 - w.im^2)` pinched at `!0`. -/
theorem bangZeroCircleSwitch_neg_hyperbola_lemniscate {n : ℝ} (hn : 0 ≤ n) {z : ℂ}
    (hz : z ≠ 0) (hhyp : (z * z).re = -n) :
    let w := bangZeroCircleSwitch (Real.sqrt n) z
    (w.re ^ 2 + w.im ^ 2) ^ 2 = -n * (w.re ^ 2 - w.im ^ 2) ∧
    bangZeroCircleSwitch (Real.sqrt n) 0 = 0 := by
  dsimp only
  refine ⟨?_, bangZeroCircleSwitch_zero (Real.sqrt n)⟩
  obtain ⟨hw_re, hw_im, hsum⟩ := bangZeroCircleSwitch_re_im_normSq hn hz
  have hz2_re : z.re ^ 2 - z.im ^ 2 = -n := by
    have hre : (z * z).re = z.re ^ 2 - z.im ^ 2 := by rw [Complex.mul_re]; ring
    linarith
  have hdiff : (bangZeroCircleSwitch (Real.sqrt n) z).re ^ 2 -
      (bangZeroCircleSwitch (Real.sqrt n) z).im ^ 2 = -(n ^ 3) / (Complex.normSq z) ^ 2 := by
    rw [hw_re, hw_im]
    calc (-(n * z.re / Complex.normSq z)) ^ 2 - (n * z.im / Complex.normSq z) ^ 2
        = n ^ 2 * (z.re ^ 2 - z.im ^ 2) / (Complex.normSq z) ^ 2 := by ring
      _ = n ^ 2 * (-n) / (Complex.normSq z) ^ 2 := by rw [hz2_re]
      _ = -(n ^ 3) / (Complex.normSq z) ^ 2 := by ring
  rw [hsum, hdiff]
  ring

/-- **`PC-5` `Ω = 2` Squaring Inversion Circle Through `!0`:**
    Along the hyperbola `(z * z).re = n` (`n > 0`), `1 / (z * z)` lies on the exact circle
    of radius `1 / (2n)` centered at `1 / (2n)`, passing through `0`. -/
theorem omega2_sq_inversion_circle_through_zero {n : ℝ} (hn : 0 < n) {z : ℂ}
    (hz : z ≠ 0) (hhyp : (z * z).re = n) :
    ‖1 / (z * z) - ((1 / (2 * n) : ℝ) : ℂ)‖ = 1 / (2 * n) := by
  have hz2_ne : z * z ≠ 0 := mul_ne_zero hz hz
  have h2n_ne : (2 * n : ℝ) ≠ 0 := by positivity
  have h2nC_ne : ((2 * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2n_ne
  have hsub : 1 / (z * z) - ((1 / (2 * n) : ℝ) : ℂ) =
      (((2 * n : ℝ) : ℂ) - z * z) / (((2 * n : ℝ) : ℂ) * (z * z)) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hz2_ne, h2nC_ne]
  have hns_num : Complex.normSq (((2 * n : ℝ) : ℂ) - z * z) = Complex.normSq (z * z) := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
    rw [hhyp]
    ring
  have hns_z2 : Complex.normSq (z * z) ≠ 0 := (Complex.normSq_pos.mpr hz2_ne).ne'
  have hns_eq : Complex.normSq (1 / (z * z) - ((1 / (2 * n) : ℝ) : ℂ)) = (1 / (2 * n)) ^ 2 := by
    rw [hsub, map_div₀, hns_num, map_mul Complex.normSq ((2 * n : ℝ) : ℂ) (z * z), Complex.normSq_ofReal]
    field_simp [hns_z2, h2n_ne]
    rw [div_self (by simpa [sq] using hns_z2)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq, hns_eq]

-- ============================================================================
-- SECTION 5: CATALAN `G = L(2, χ₋₄)` WEIGHTING & GAUSSIAN ANCHOR WELD (`#031`)
-- ============================================================================

/-- Exact equality between `Topologies.ModularSignatures.chi4Nat` and Mathlib's `ZMod.χ₄`. -/
theorem chi4Nat_eq_ZMod_chi4 (n : ℕ) :
    chi4Nat n = ZMod.χ₄ (n : ZMod 4) := by
  unfold chi4Nat
  rw [ZMod.χ₄_nat_eq_if_mod_four n]
  simp only [beq_iff_eq]

/-- Exact equality between `Topologies.Domains.SignedIntegerDomains.chi4Int` and `ZMod.χ₄`. -/
theorem chi4Int_eq_ZMod_chi4 (n : ℤ) :
    chi4Int n = ZMod.χ₄ (n : ZMod 4) := by
  unfold chi4Int
  exact (ZMod.χ₄_int_eq_if_mod_four n).symm

/-- Canonical witness package for `char4C` (`D = 4`): primitivity, oddness, self-involution,
    root number `+1`, and integer lift `IsRealCharLift 4 char4C chi4Int`. -/
theorem char4C_primitive_odd_inv_rootNumber_lift :
    char4C.IsPrimitive ∧
    char4C.Odd ∧
    char4C⁻¹ = char4C ∧
    char4C.rootNumber = 1 ∧
    IsRealCharLift 4 char4C chi4Int := by
  have h4 := char4_char8_primitive_and_lifts.1
  have hc4 := certified_tierA_seven_fundamental_discriminants.2.1
  unfold CertifiedNoSiegelZero at hc4
  refine ⟨h4.1, h4.2.2.1, h4.2.1, hc4.2.2.1, ?_⟩
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [chi4Int_eq_ZMod_chi4 n]
    exact h4.2.2.2.1 n
  · unfold chi4Int
    split_ifs <;> simp

/-- **Catalan Constant `G = L(2, χ₋₄)` (`#031`):**
    The `ExactSpecies.Catalan` series `∑' n, (catalanWeightQ n : ℂ)` equals
    `DirichletCharacter.LFunction char4C 2` term-by-term. -/
theorem catalanWeightQ_tsum_eq_LFunction_char4C_two :
    (∑' n : ℕ, (catalanWeightQ n : ℂ)) = DirichletCharacter.LFunction char4C 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries char4C hs]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · unfold catalanWeightQ chi4Nat
    rw [LSeries.term_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
    unfold catalanWeightQ
    rw [chi4Nat_eq_ZMod_chi4 n]
    have hval : char4C (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := rfl
    rw [hval]
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast]

/-- **Catalan / Epstein Complex Anchor & `#085` Unit-Disk Weld (`D = 4`, `s = 2`, `∀ A` with `0 < A.re`):**
    Unifies `lambdaDedekindComplexAnchor 4 chi4Int 2 A` with `(1 / 6) * L(2, char4C)` and
    `catalanWeightQ`, proves the Gaussian squarefree density identity
    `1 / (ζ(2) * L(2, char4C)) = 6 / (π² * L(2, char4C))` (`L(2, char4C) ≠ 0`),
    places `s = 2` inside `#085`'s Southern Hemisphere disk (`mobiusUnitDiskU 2 = 1 / 2`),
    and couples with `xiZiComplexAnchor_duality_invariance_and_deriv_zero`. -/
theorem catalan_epstein_complexAnchor_and_disk_weld :
    (∀ A : ℂ, 0 < A.re →
      lambdaDedekindComplexAnchor 4 chi4Int 2 A =
        (1 / 6 : ℂ) * DirichletCharacter.LFunction char4C 2 ∧
      lambdaDedekindComplexAnchor 4 chi4Int 2 A =
        (1 / 6 : ℂ) * (∑' n : ℕ, (catalanWeightQ n : ℂ)) ∧
      xiDedekindComplexAnchor 4 chi4Int 2 A =
        (1 / 3 : ℂ) * DirichletCharacter.LFunction char4C 2) ∧
    (1 / (riemannZeta 2 * DirichletCharacter.LFunction char4C 2) =
      6 / ((Real.pi : ℂ) ^ 2 * DirichletCharacter.LFunction char4C 2) ∧
     DirichletCharacter.LFunction char4C 2 ≠ 0) ∧
    (mobiusUnitDiskU 2 = (1 / 2 : ℂ) ∧
     ‖mobiusUnitDiskU 2‖ = 1 / 2 ∧
     Complex.normSq (mobiusUnitDiskU 2) < 1) ∧
    ((∀ s A : ℂ, 0 < A.re →
        xiZiComplexAnchor (1 - s) (1 / A) = xiZiComplexAnchor s A) ∧
     (∀ s A : ℂ, 0 < A.re → xiZiComplexAnchor s A = xiZiComplexAnchor s 1) ∧
     (∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => xiZiComplexAnchor s A') 0 A)) := by
  obtain ⟨hprim, hodd, hinv, hroot, hlift⟩ := char4C_primitive_odd_inv_rootNumber_lift
  have heps := epsteinComplexAnchor_eq_zeta_L_strip_and_rightHalf
    (D := 4) (by norm_num) hprim hodd hinv hroot hlift
  have hsq4 : Real.sqrt (((4 : ℕ) : ℝ)) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgam2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    simp
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hL2_ne : DirichletCharacter.LFunction char4C 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re char4C (Or.inr (by norm_num)) (by norm_num)
  have hu2 : mobiusUnitDiskU 2 = (1 / 2 : ℂ) := by unfold mobiusUnitDiskU; norm_num
  have hu2_norm : ‖mobiusUnitDiskU 2‖ = 1 / 2 := by
    rw [hu2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hu2_disk : Complex.normSq (mobiusUnitDiskU 2) < 1 :=
    (mobiusUnitInversion_criticalLine_iff_unitCircle (s := 2) (by norm_num)).2.2.2.mp (by norm_num)
  have hxiZi := xiZiComplexAnchor_duality_invariance_and_deriv_zero
  refine ⟨fun A hA => ?_, ⟨?_, hL2_ne⟩, ⟨hu2, hu2_norm, hu2_disk⟩,
    ⟨hxiZi.1, hxiZi.2.1, hxiZi.2.2.1⟩⟩
  · have hlam := heps.2 2 A (by norm_num) (by norm_num) hA
    have hxi := heps.1 2 A (by norm_num) (by norm_num) hA
    rw [hsq4, Complex.cpow_two, hgam2, riemannZeta_two] at hlam hxi
    push_cast at hlam hxi
    have hlam_eq : lambdaDedekindComplexAnchor 4 chi4Int 2 A =
        (1 / 6 : ℂ) * DirichletCharacter.LFunction char4C 2 := by
      rw [hlam]; field_simp [hpiC]
    have hxi_eq : xiDedekindComplexAnchor 4 chi4Int 2 A =
        (1 / 3 : ℂ) * DirichletCharacter.LFunction char4C 2 := by
      rw [hxi]; field_simp [hpiC]; norm_num
    exact ⟨hlam_eq, hlam_eq.trans (congrArg _ catalanWeightQ_tsum_eq_LFunction_char4C_two.symm),
      hxi_eq⟩
  · rw [riemannZeta_two, div_mul_eq_mul_div, one_div, inv_div]

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge
