module

public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LandauBorelCaratheodoryEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC

@[expose] public section

/-!
# Universal All-Conductor Page Siegel-Zero Uniqueness & `#085` Hemisphere Transfer (`GRH31` Lane R4)

Proves genuine ALL-CONDUCTOR (`∀ N₁, N₂ ≥ 2`) Siegel-zero uniqueness and `#085` Southern-Hemisphere
transfer theorems built on `AbelSummationGrowthEngine`, `LandauBorelCaratheodoryEngine`,
`DirichletZeroFreeStripAndSiegel`, and `UnconditionalHemisphereZeroFreeRegion`:

1. **Four-Character Product Nonnegativity & Primitivity-Distinctness (`RH-GUARD-22b`):**
   For ANY two distinct real primitive characters `χ₁ mod N₁, χ₂ mod N₂` (`N₁, N₂ ≥ 2`,
   `χ₁ ^ 2 = 1`, `χ₂ ^ 2 = 1`), `ψ := DirichletCharacter.mul χ₁ χ₂` at level `Nat.lcm N₁ N₂`
   satisfies `ψ ≠ 1`, `12 ≤ N₁ * N₂` (no nontrivial character mod `2`, unique nontrivial mod `3`),
   `1 + χ₁(n).re + χ₂(n).re + ψ(n).re = (1 + χ₁(n).re) * (1 + χ₂(n).re) ≥ 0`, and
   `-ζ'/ζ(σ) - L'/L(σ, χ₁) - L'/L(σ, χ₂) - L'/L(σ, ψ) ≥ 0` on `σ > 1`.
2. **Universal Page Two-Conductor Uniqueness (`RH-GUARD-22a`, `RH-GUARD-22c`, `RH-GUARD-22d`):**
   Uses `borel_caratheodory_re_neg_logDeriv_le` directly with joint scale `L = log(N₁ * N₂)`
   (avoiding `DirichletZeroFreeStripAndSiegel`'s `1250 * log(3 * N₁)` cap, which breaks when
   `N₂ ≫ N₁` per `RH-GUARD-22a`). Establishes BOTH `c_Page = 1 / 660` (bare `N₁ * N₂ ≥ 4` floor)
   and `c_Page = 1 / 383` (clean `1 / 385`, true real-primitive `N₁ * N₂ ≥ 12` floor).
   Per `RH-GUARD-22d`, pointwise Borel–Carathéodory on `σ > 1` using only
   `‖L(σ, χ)‖ ≥ (σ - 1) / σ` pays `(12 / R) * log(1 / δ)`, capping two-zero repulsion at
   `c_Page / log(N₁ * N₂)` rather than yielding the smoothed Perron `log(e / ((1-β₁) log Q))` boost.
3. **Conductor-Window `[2, Q]` Uniqueness & `#085` Hemisphere Transfer:**
   In any window `2 ≤ N ≤ Q`, at most ONE real primitive character `(N_*, χ_*)` can have a real
   zero in `[1 - (1 / 383) / log(Q^2), 1)`, AND since `(1 / 660) / log(Q^2)` strictly exceeds
   `1 / (18732 * log(4 * Q))` for all `Q ≥ 2`, every other primitive character (real or nonreal)
   up to `Q` clears `Metric.ball 0 (1 / (18732 * log(4 * Q)))` in `generalCharUnitDiskH` and the
   real segment `[-(1 / 383) / log(Q^2), 1)`.
-/

-- ============================================================================
-- SECTION 1: FOUR-CHARACTER POSITIVITY, PRIMITIVITY & `12 ≤ N₁ * N₂` FLOOR
-- ============================================================================

private lemma real_char_apply_trichotomy {N : ℕ} {χ : DirichletCharacter ℂ N}
    (hχ2 : χ ^ 2 = 1) (a : ZMod N) : χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : IsUnit a
  · have hsq : (χ a) ^ 2 = 1 := by
      have h1 : (χ ^ 2) a = χ a ^ 2 := by rw [pow_two, MulChar.mul_apply, ← pow_two]
      rw [hχ2, MulChar.one_apply ha] at h1
      exact h1.symm
    have hfac : (χ a - 1) * (χ a + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (by linear_combination h1))
  · exact Or.inl (χ.map_nonunit ha)

theorem mul_apply_natCast_split {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (χ₁ : DirichletCharacter ℂ N₁) (χ₂ : DirichletCharacter ℂ N₂) (n : ℕ) :
    (IsUnit (n : ZMod (Nat.lcm N₁ N₂)) →
      (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂)) =
        χ₁ (n : ZMod N₁) * χ₂ (n : ZMod N₂)) ∧
    (¬ IsUnit (n : ZMod (Nat.lcm N₁ N₂)) →
      (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂)) = 0 ∧
        (χ₁ (n : ZMod N₁) = 0 ∨ χ₂ (n : ZMod N₂) = 0)) := by
  refine ⟨fun hu => ?_, fun hnu => ?_⟩
  · have hcop : Nat.Coprime n (Nat.lcm N₁ N₂) := (ZMod.isUnit_iff_coprime n (Nat.lcm N₁ N₂)).mp hu
    have hcopZ : IsCoprime (n : ℤ) (Nat.lcm N₁ N₂) := Nat.isCoprime_iff_coprime.mpr hcop
    rw [DirichletCharacter.mul, MulChar.mul_apply,
      show (n : ZMod (Nat.lcm N₁ N₂)) = ((n : ℤ) : ZMod (Nat.lcm N₁ N₂)) from (Int.cast_natCast n).symm,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (Nat.dvd_lcm_left N₁ N₂) hcopZ,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (Nat.dvd_lcm_right N₁ N₂) hcopZ,
      Int.cast_natCast, Int.cast_natCast]
  · refine ⟨(DirichletCharacter.mul χ₁ χ₂).map_nonunit hnu, ?_⟩
    by_contra hboth
    push Not at hboth
    have hu₁ : IsUnit (n : ZMod N₁) := by by_contra h1; exact hboth.1 (χ₁.map_nonunit h1)
    have hu₂ : IsUnit (n : ZMod N₂) := by by_contra h2; exact hboth.2 (χ₂.map_nonunit h2)
    have hcmul : Nat.Coprime n (N₁ * N₂) :=
      ((ZMod.isUnit_iff_coprime n N₁).mp hu₁).mul_right ((ZMod.isUnit_iff_coprime n N₂).mp hu₂)
    have hlcm_dvd : Nat.lcm N₁ N₂ ∣ N₁ * N₂ :=
      Nat.lcm_dvd (Nat.dvd_mul_right N₁ N₂) (Nat.dvd_mul_left N₂ N₁)
    exact hnu ((ZMod.isUnit_iff_coprime n (Nat.lcm N₁ N₂)).mpr (hcmul.coprime_dvd_right hlcm_dvd))

theorem four_char_product_re_eq_and_nonneg {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1) (n : ℕ) :
    ((1 : ℂ) + χ₁ (n : ZMod N₁) + χ₂ (n : ZMod N₂) +
        (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂))).re =
      (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) ∧
    0 ≤ ((1 : ℂ) + χ₁ (n : ZMod N₁) + χ₂ (n : ZMod N₂) +
        (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂))).re := by
  have him_zero : ∀ {M : ℕ} {χ : DirichletCharacter ℂ M}, χ ^ 2 = 1 → ∀ a : ZMod M, (χ a).im = 0 :=
    fun h2 a => by rcases real_char_apply_trichotomy h2 a with h | h | h <;> simp [h]
  have h1_nn : 0 ≤ 1 + (χ₁ (n : ZMod N₁)).re := by
    rcases real_char_apply_trichotomy hχ₁2 (n : ZMod N₁) with h | h | h <;> simp [h]
  have h2_nn : 0 ≤ 1 + (χ₂ (n : ZMod N₂)).re := by
    rcases real_char_apply_trichotomy hχ₂2 (n : ZMod N₂) with h | h | h <;> simp [h]
  have hmul_re : ((DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂))).re =
      (χ₁ (n : ZMod N₁)).re * (χ₂ (n : ZMod N₂)).re := by
    by_cases hu : IsUnit (n : ZMod (Nat.lcm N₁ N₂))
    · rw [(mul_apply_natCast_split χ₁ χ₂ n).1 hu, Complex.mul_re,
        him_zero hχ₁2 _, him_zero hχ₂2 _, mul_zero, sub_zero]
    · obtain ⟨h0, h12⟩ := (mul_apply_natCast_split χ₁ χ₂ n).2 hu
      rw [h0, Complex.zero_re]
      rcases h12 with h1 | h2
      · rw [h1, Complex.zero_re, zero_mul]
      · rw [h2, Complex.zero_re, mul_zero]
  have heq : ((1 : ℂ) + χ₁ (n : ZMod N₁) + χ₂ (n : ZMod N₂) +
      (DirichletCharacter.mul χ₁ χ₂) (n : ZMod (Nat.lcm N₁ N₂))).re =
      (1 + (χ₁ (n : ZMod N₁)).re) * (1 + (χ₂ (n : ZMod N₂)).re) := by
    simp only [Complex.add_re, Complex.one_re, hmul_re]; ring
  exact ⟨heq, heq ▸ mul_nonneg h1_nn h2_nn⟩

theorem dirichlet_four_char_logDeriv_nonneg {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero (Nat.lcm N₁ N₂)]
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction χ₁) (σ : ℂ) /
          DirichletCharacter.LFunction χ₁ (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction χ₂) (σ : ℂ) /
          DirichletCharacter.LFunction χ₂ (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂)) (σ : ℂ) /
          DirichletCharacter.LFunction (DirichletCharacter.mul χ₁ χ₂) (σ : ℂ)).re := by
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  set ψ := DirichletCharacter.mul χ₁ χ₂
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ_re,
    DirichletCharacter.LFunction_eq_LSeries χ₁ hσ_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ₁ hσ_re,
    DirichletCharacter.LFunction_eq_LSeries χ₂ hσ_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ₂ hσ_re,
    DirichletCharacter.LFunction_eq_LSeries ψ hσ_re,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hσ_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ₁ hσ_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ₂ hσ_re,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hσ_re]
  unfold LSeries
  have Hz := (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_re).hasSum
  have H1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hσ_re).hasSum
  have H2 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hσ_re).hasSum
  have H3 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hσ_re).hasSum
  have hz_s := (Complex.hasSum_re Hz).summable
  have h1_s := (Complex.hasSum_re H1).summable
  have h2_s := (Complex.hasSum_re H2).summable
  have h3_s := (Complex.hasSum_re H3).summable
  rw [← (Complex.hasSum_re Hz).tsum_eq, ← (Complex.hasSum_re H1).tsum_eq,
    ← (Complex.hasSum_re H2).tsum_eq, ← (Complex.hasSum_re H3).tsum_eq,
    ← hz_s.tsum_add h1_s, ← (hz_s.add h1_s).tsum_add h2_s,
    ← ((hz_s.add h1_s).add h2_s).tsum_add h3_s]
  refine tsum_nonneg fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      LSeries.term_of_ne_zero hn, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg,
      show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.add_re, ← Complex.add_re, ← Complex.add_re]
    have hrew : (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) +
          χ₁ (n : ZMod N₁) * (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) +
          χ₂ (n : ZMod N₂) * (ArithmeticFunction.vonMangoldt n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) +
          ψ (n : ZMod (Nat.lcm N₁ N₂)) * (ArithmeticFunction.vonMangoldt n : ℂ) *
            (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        ((ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
          ((1 : ℂ) + χ₁ (n : ZMod N₁) + χ₂ (n : ZMod N₂) + ψ (n : ZMod (Nat.lcm N₁ N₂))) := by
      push_cast; ring
    rw [hrew, Complex.re_ofReal_mul]
    exact mul_nonneg
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (four_char_product_re_eq_and_nonneg hχ₁2 hχ₂2 n).2

theorem ne_one_of_isPrimitive_two_le {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hprim
  linarith

theorem mul_ne_one_of_distinct_real_primitive {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂) :
    DirichletCharacter.mul χ₁ χ₂ ≠ 1 := by
  intro hmul1
  set c₁ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left N₁ N₂) χ₁
  set c₂ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right N₁ N₂) χ₂
  have hc₂_sq : c₂ ^ 2 = 1 := by dsimp only [c₂]; rw [← map_pow, h₂2, map_one]
  have hc_eq : c₁ = c₂ := by
    calc c₁ = c₁ * (c₂ ^ 2) := by rw [hc₂_sq, mul_one]
      _ = (c₁ * c₂) * c₂ := by rw [pow_two, mul_assoc]
      _ = c₂ := by rw [show c₁ * c₂ = 1 from hmul1, one_mul]
  have hNe : NeZero (Nat.lcm N₁ N₂) := ⟨Nat.lcm_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
  have hN_eq : N₁ = N₂ := by
    have hc1_cond : c₁.conductor = N₁ := by
      dsimp only [c₁]
      rw [DirichletCharacter.conductor_changeLevel χ₁ (Nat.dvd_lcm_left N₁ N₂),
        (DirichletCharacter.isPrimitive_def χ₁).mp h₁p]
    have hc2_cond : c₂.conductor = N₂ := by
      dsimp only [c₂]
      rw [DirichletCharacter.conductor_changeLevel χ₂ (Nat.dvd_lcm_right N₁ N₂),
        (DirichletCharacter.isPrimitive_def χ₂).mp h₂p]
    have hc_cond : c₁.conductor = c₂.conductor := congrArg DirichletCharacter.conductor hc_eq
    linarith
  subst hN_eq
  exact hdist rfl (heq_of_eq (DirichletCharacter.changeLevel_injective (Nat.dvd_lcm_left N₁ N₁) hc_eq))

theorem dirichlet_char_mod_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  ext x
  have hlt : ZMod.val (x : ZMod 2) < 2 := ZMod.val_lt (x : ZMod 2)
  rcases hv : ZMod.val (x : ZMod 2) with _ | _ | k
  · have hx0 : (x : ZMod 2) = 0 := by rw [← ZMod.natCast_zmod_val (x : ZMod 2), hv, Nat.cast_zero]
    exact absurd (hx0 ▸ x.isUnit) not_isUnit_zero
  · rw [show (x : ZMod 2) = 1 by rw [← ZMod.natCast_zmod_val (x : ZMod 2), hv, Nat.cast_one],
      map_one, map_one]
  · exfalso; linarith

theorem dirichlet_char_mod_three_unique_nontrivial {χ₁ χ₂ : DirichletCharacter ℂ 3}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) : χ₁ = χ₂ := by
  have h2sq : ((2 : ZMod 3) ^ 2) = (1 : ZMod 3) := by
    rw [pow_two, show (2 : ZMod 3) * 2 = ((4 : ℕ) : ZMod 3) by norm_num,
      show (4 : ℕ) = 3 + 1 by norm_num, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hmod3_eq : ∀ ψ₁ ψ₂ : DirichletCharacter ℂ 3,
      ψ₁ (2 : ZMod 3) = ψ₂ (2 : ZMod 3) → ψ₁ = ψ₂ := fun ψ₁ ψ₂ h2eq => by
    ext x
    have hlt : ZMod.val (x : ZMod 3) < 3 := ZMod.val_lt (x : ZMod 3)
    rcases hv : ZMod.val (x : ZMod 3) with _ | _ | _ | k
    · have hx0 : (x : ZMod 3) = 0 := by rw [← ZMod.natCast_zmod_val (x : ZMod 3), hv, Nat.cast_zero]
      exact absurd (hx0 ▸ x.isUnit) not_isUnit_zero
    · rw [show (x : ZMod 3) = 1 by rw [← ZMod.natCast_zmod_val (x : ZMod 3), hv, Nat.cast_one],
        map_one, map_one]
    · rw [show (x : ZMod 3) = 2 by rw [← ZMod.natCast_zmod_val (x : ZMod 3), hv]; norm_num, h2eq]
    · exfalso; linarith
  have hval2 : ∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → χ (2 : ZMod 3) = -1 := fun χ hne => by
    have hsq : (χ (2 : ZMod 3)) ^ 2 = 1 := by rw [← map_pow, h2sq, map_one]
    have hfac : (χ (2 : ZMod 3) - 1) * (χ (2 : ZMod 3) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h_pos | h_neg
    · exfalso; apply hne; apply hmod3_eq
      have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by rw [← pow_two]; exact h2sq,
        by rw [← pow_two]; exact h2sq⟩, rfl⟩
      rw [sub_eq_zero.mp h_pos, MulChar.one_apply hu2]
    · linear_combination h_neg
  exact hmod3_eq χ₁ χ₂ (by rw [hval2 χ₁ h₁, hval2 χ₂ h₂])

theorem twelve_le_mul_of_distinct_primitive {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂) : 12 ≤ N₁ * N₂ := by
  have h₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have h₂_ne1 : χ₂ ≠ 1 := ne_one_of_isPrimitive_two_le hN₂ h₂p
  have hN₁_ne2 : N₁ ≠ 2 := by rintro rfl; exact h₁_ne1 (dirichlet_char_mod_two_eq_one χ₁)
  have hN₂_ne2 : N₂ ≠ 2 := by rintro rfl; exact h₂_ne1 (dirichlet_char_mod_two_eq_one χ₂)
  have hN₁_ge3 : 3 ≤ N₁ := Nat.lt_of_le_of_ne hN₁ (Ne.symm hN₁_ne2)
  have hN₂_ge3 : 3 ≤ N₂ := Nat.lt_of_le_of_ne hN₂ (Ne.symm hN₂_ne2)
  have hnot_33 : ¬ (N₁ = 3 ∧ N₂ = 3) := by
    rintro ⟨rfl, rfl⟩
    exact hdist rfl (heq_of_eq (dirichlet_char_mod_three_unique_nontrivial h₁_ne1 h₂_ne1))
  rcases eq_or_lt_of_le hN₁_ge3 with h1_3 | h1_4
  · have h2_4 : 4 ≤ N₂ := Nat.lt_of_le_of_ne hN₂_ge3 fun h => hnot_33 ⟨h1_3.symm, h.symm⟩
    nlinarith
  · nlinarith

theorem twelve_fifths_lt_log_twelve : (12 / 5 : ℝ) < Real.log 12 := by
  have hexp_lt : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp 1) ^ 12 < (12 : ℝ) ^ 5 :=
    lt_trans (pow_lt_pow_left₀ hexp_lt (Real.exp_pos 1).le (by norm_num)) (by norm_num)
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  have hlog := Real.log_lt_log (Real.exp_pos _) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog; linarith

-- ============================================================================
-- SECTION 2: JOINT-CONDUCTOR BOREL–CARATHÉODORY ENGINE & PAGE UNIQUENESS
-- ============================================================================

private lemma dirichletL_re_neg_logDeriv_le_of_joint_params {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {R δ_max σ : ℝ}
    (hR : 0 < R) (hR1 : R < 1) (hσ1 : 1 < σ) (hσ_max : σ ≤ 1 + δ_max)
    (Z_keep : Finset ℂ)
    (hZ : ∀ ρ ∈ Z_keep, ρ ∈ Metric.closedBall (σ : ℂ) (R / 2) ∧
      DirichletCharacter.LFunction ψ ρ = 0) :
    (-deriv (DirichletCharacter.LFunction ψ) (σ : ℂ) /
        DirichletCharacter.LFunction ψ (σ : ℂ)).re ≤
      (4 / R) * Real.log (2 * ((1 + δ_max + R) / (1 - R)) * (1 + δ_max) *
        (N : ℝ) / (σ - 1)) -
        ∑ ρ ∈ Z_keep, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
          (1 / ((σ : ℂ) - ρ)).re := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hδ_pos : 0 < σ - 1 := by linarith
  have hδm_pos : 0 < δ_max := by linarith
  have h1mR_pos : 0 < 1 - R := by linarith
  set C_M : ℝ := (1 + δ_max + R) / (1 - R)
  have hCM_pos : 0 < C_M := by dsimp only [C_M]; positivity
  set M : ℝ := C_M * (N : ℝ)
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) (Metric.ball (σ : ℂ) 1) :=
    (LFunction_analyticOnNhd_univ hψ).mono (Set.subset_univ _)
  have hf0 : DirichletCharacter.LFunction ψ (σ : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp; linarith)
  have hM : ∀ z ∈ Metric.closedBall (σ : ℂ) R, ‖DirichletCharacter.LFunction ψ z‖ ≤ M := fun z hz => by
    have hcb : ‖z - (σ : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ ‖z - (σ : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (σ : ℂ))
    have hz_re : 1 - R ≤ z.re := by linarith [(abs_le.mp (hzre_diff.trans hcb)).1]
    have hz_norm : ‖z‖ ≤ 1 + δ_max + R := by
      calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        _ ≤ R + σ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        _ ≤ 1 + δ_max + R := by linarith
    calc ‖DirichletCharacter.LFunction ψ z‖ ≤ (N : ℝ) * ‖z‖ / z.re :=
          LFunction_norm_le_of_re_pos hψ (by linarith : 0 < z.re)
      _ ≤ (N : ℝ) * (1 + δ_max + R) / (1 - R) := by gcongr
      _ = M := by dsimp only [M, C_M]; ring
  have h_half : ∀ z ∈ Metric.closedBall (σ : ℂ) (R / 2),
      DirichletCharacter.LFunction ψ z = 0 → z.re ≤ (σ : ℂ).re := fun z _ hz0 => by
    by_contra hgt
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
      (by simp at hgt; linarith) hz0
  have hbc := borel_caratheodory_re_neg_logDeriv_le hR hR1 hf hf0 hM h_half Z_keep hZ
  have h_low : (σ - 1) / (1 + δ_max) ≤ ‖DirichletCharacter.LFunction ψ (σ : ℂ)‖ := by
    have hge := LFunction_norm_ge_of_one_lt_re ψ (by simp; linarith : 1 < ((σ : ℂ)).re)
    simp only [Complex.ofReal_re] at hge
    exact (div_le_div_of_nonneg_left hδ_pos.le (by linarith) hσ_max).trans hge
  have hratio_le : 2 * M / ‖DirichletCharacter.LFunction ψ (σ : ℂ)‖ ≤
      2 * C_M * (1 + δ_max) * (N : ℝ) / (σ - 1) := by
    calc 2 * M / ‖DirichletCharacter.LFunction ψ (σ : ℂ)‖
        ≤ 2 * M / ((σ - 1) / (1 + δ_max)) :=
          div_le_div_of_nonneg_left (by dsimp only [M]; positivity) (by positivity) h_low
      _ = 2 * C_M * (1 + δ_max) * (N : ℝ) / (σ - 1) := by dsimp only [M]; field_simp [hδ_pos.ne']
  have h2M_pos : 0 < 2 * M / ‖DirichletCharacter.LFunction ψ (σ : ℂ)‖ :=
    div_pos (by dsimp only [M]; positivity) (norm_pos_iff.mpr hf0)
  have h4R_le : (4 / R) * Real.log (2 * M / ‖DirichletCharacter.LFunction ψ (σ : ℂ)‖) ≤
      (4 / R) * Real.log (2 * C_M * (1 + δ_max) * (N : ℝ) / (σ - 1)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log h2M_pos hratio_le) (by positivity)
  linarith only [hbc, h4R_le]

private lemma page_two_conductor_contradiction_of_params
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {R A u₀ L_min c_Page : ℝ} {m_u0 m_ka : ℕ}
    (hR_pos : 0 < R) (hR_lt1 : R < 1) (hA_pos : 0 < A)
    (hu₀_pos : 0 < u₀) (hu₀_pow : u₀ ≤ (2 : ℝ) ^ m_u0)
    (hL_min_pos : 0 < L_min) (hL_min_lt : L_min < Real.log ((N₁ : ℝ) * (N₂ : ℝ)))
    (hc_pos : 0 < c_Page) (hδ_30 : 1 / (A * L_min) ≤ 1 / 30)
    (hm_ka : 2 * ((1 + 1 / (A * L_min) + R) / (1 - R)) * (1 + 1 / (A * L_min)) * A ≤ (2 : ℝ) ^ m_ka)
    (h_halfball : (1 / A + c_Page) / L_min ≤ R / 2)
    (h_const_nn : 0 ≤ 4 + (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1))
    (h_margin : A + 8 / R + 12 / (R * u₀) +
        (4 + (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1)) / L_min <
      2 / (1 / A + c_Page))
    {β₁ β₂ : ℝ}
    (hβ₁_lo : 1 - c_Page / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂_lo : 1 - c_Page / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hz₂ : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) : False := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by linarith : 0 < N₁)
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by linarith : 0 < N₂)
  set L : ℝ := Real.log ((N₁ : ℝ) * (N₂ : ℝ))
  have hL_pos : 0 < L := lt_trans hL_min_pos hL_min_lt
  set δ_max : ℝ := 1 / (A * L_min)
  set δ : ℝ := 1 / (A * L)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_max : δ ≤ δ_max := div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
  set σ : ℝ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ_m1 : σ - 1 = δ := by dsimp only [σ]; ring
  set M : ℕ := Nat.lcm N₁ N₂
  have hNe_M : NeZero M := ⟨Nat.lcm_ne_zero (NeZero.ne N₁) (NeZero.ne N₂)⟩
  set ψ := DirichletCharacter.mul χ₁ χ₂
  have h₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have h₂_ne1 : χ₂ ≠ 1 := ne_one_of_isPrimitive_two_le hN₂ h₂p
  have hψ_ne1 : ψ ≠ 1 := mul_ne_one_of_distinct_real_primitive h₁p h₂p h₂2 hdist
  have hfour := dirichlet_four_char_logDeriv_nonneg h₁2 h₂2 hσ1
  have hzeta := re_neg_zeta_logDeriv_le_of_one_lt_le hσ1 (by linarith)
  have hinv_eq : 1 / (σ - 1) = A * L := by rw [hσ_m1]; dsimp only [δ]; exact one_div_one_div (A * L)
  have hzeta_le : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ A * L + 4 := by
    linarith only [hzeta, hinv_eq]
  set K : ℝ := 2 * ((1 + δ_max + R) / (1 - R)) * (1 + δ_max)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hKA_pos : 0 < K * A := by positivity
  have hσ_max : σ ≤ 1 + δ_max := by linarith
  have hbc_zero : ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {β : ℝ},
      1 - c_Page / L ≤ β → β < 1 → DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      (-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
        DirichletCharacter.LFunction χ (σ : ℂ)).re ≤
        (4 / R) * Real.log (K * (N : ℝ) / (σ - 1)) - L / (1 / A + c_Page) := by
    intro N _ χ hχ β hlo hlt hz0
    have hσmβ_pos : 0 < σ - β := by linarith
    have hσmβ_le : σ - β ≤ (1 / A + c_Page) / L := by
      calc σ - β = δ + (1 - β) := by dsimp only [σ]; ring
        _ ≤ 1 / (A * L) + c_Page / L := by linarith
        _ = (1 / A + c_Page) / L := by field_simp [hA_pos.ne', hL_pos.ne']
    have hcb : (β : ℂ) ∈ Metric.closedBall (σ : ℂ) (R / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (by linarith)]
      have hdiv_le : (1 / A + c_Page) / L ≤ (1 / A + c_Page) / L_min :=
        div_le_div_of_nonneg_left (by positivity) hL_min_pos hL_min_lt.le
      linarith
    have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.ball (σ : ℂ) 1) :=
      (LFunction_analyticOnNhd_univ hχ).mono (Set.subset_univ _)
    have hf0 : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
    have hord1 : (1 : ℝ) ≤ (analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat := by
      exact_mod_cast one_le_analyticOrderAt_toNat_of_zero one_pos hf hf0
        (Metric.closedBall_subset_ball (by linarith) hcb) hz0
    have hbc := dirichletL_re_neg_logDeriv_le_of_joint_params (δ_max := δ_max) hχ hR_pos hR_lt1 hσ1
      hσ_max {(β : ℂ)} (fun ρ hρ => by
        rw [Finset.mem_singleton] at hρ; subst hρ; exact ⟨hcb, hz0⟩)
    have hre_β : (1 / ((σ : ℂ) - (β : ℂ))).re = 1 / (σ - β) := by
      simpa using (re_inv_sub_same_im (σ := σ) (β := β) (t := 0))
    rw [Finset.sum_singleton, hre_β] at hbc
    have hlb : L / (1 / A + c_Page) ≤ 1 / (σ - β) := by
      rw [le_div_iff₀ hσmβ_pos]
      calc (L / (1 / A + c_Page)) * (σ - β)
          ≤ (L / (1 / A + c_Page)) * ((1 / A + c_Page) / L) := by gcongr
        _ = 1 := by field_simp [hL_pos.ne', show 1 / A + c_Page ≠ 0 by positivity]
    have hpos_inv : 0 ≤ 1 / (σ - β) := (div_pos one_pos hσmβ_pos).le
    have hmul_ord : 1 / (σ - β) ≤
        ((analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ)).toNat : ℝ) * (1 / (σ - β)) :=
      le_mul_of_one_le_left hpos_inv hord1
    linarith only [hbc, hmul_ord, hlb]
  have hterm₁ := hbc_zero h₁_ne1 hβ₁_lo hβ₁_lt hz₁
  have hterm₂ := hbc_zero h₂_ne1 hβ₂_lo hβ₂_lt hz₂
  have hterm₃ := dirichletL_re_neg_logDeriv_le_of_joint_params (δ_max := δ_max) hψ_ne1 hR_pos hR_lt1 hσ1
    hσ_max ∅ (fun _ hρ => by simp at hρ)
  simp only [Finset.sum_empty, sub_zero] at hterm₃
  have hM_le_prod : (M : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
    have hdvd : M ∣ N₁ * N₂ := Nat.lcm_dvd (Nat.dvd_mul_right N₁ N₂) (Nat.dvd_mul_left N₂ N₁)
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos N₁) (NeZero.pos N₂)) hdvd
  have hlog_ka := log_le_seven_tenths_mul_of_le_two_pow hKA_pos m_ka hm_ka
  have hlog_u0 := log_le_seven_tenths_mul_of_le_two_pow hu₀_pos m_u0 hu₀_pow
  have hlog_L : Real.log L ≤ L / u₀ + (m_u0 : ℝ) * (7 / 10) - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos hu₀_pos)
    rw [Real.log_div hL_pos.ne' hu₀_pos.ne'] at h1
    linarith only [h1, hlog_u0]
  have hlog_split : ∀ X : ℝ, 0 < X →
      Real.log (K * X / (σ - 1)) = Real.log (K * A) + Real.log X + Real.log L := fun X hX => by
    rw [show K * X / (σ - 1) = (K * A) * X * L by
        rw [hσ_m1]; dsimp only [δ]; field_simp [hA_pos.ne', hL_pos.ne'],
      Real.log_mul (by positivity) hL_pos.ne', Real.log_mul hKA_pos.ne' hX.ne']
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog_M_le : Real.log (K * (M : ℝ) / (σ - 1)) ≤
      Real.log (K * ((N₁ : ℝ) * (N₂ : ℝ)) / (σ - 1)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hsum_logs : Real.log (K * (N₁ : ℝ) / (σ - 1)) +
        Real.log (K * (N₂ : ℝ) / (σ - 1)) + Real.log (K * (M : ℝ) / (σ - 1)) ≤
      (2 + 3 / u₀) * L + 3 * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1) := by
    have hs1 := hlog_split (N₁ : ℝ) hN₁_pos
    have hs2 := hlog_split (N₂ : ℝ) hN₂_pos
    have hs3 := hlog_split ((N₁ : ℝ) * (N₂ : ℝ)) (mul_pos hN₁_pos hN₂_pos)
    have hprod_log := Real.log_mul hN₁_pos.ne' hN₂_pos.ne'
    have hL_eq : L = Real.log ((N₁ : ℝ) * (N₂ : ℝ)) := rfl
    rw [show (2 + 3 / u₀) * L = 2 * L + 3 * (L / u₀) by ring]
    linarith only [hlog_M_le, hs1, hs2, hs3, hprod_log, hL_eq, hlog_ka, hlog_L]
  have h4R_sum : (4 / R) * (Real.log (K * (N₁ : ℝ) / (σ - 1)) +
        Real.log (K * (N₂ : ℝ) / (σ - 1)) + Real.log (K * (M : ℝ) / (σ - 1))) ≤
      (8 / R + 12 / (R * u₀)) * L +
        (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_logs (by positivity : 0 ≤ 4 / R)
    have hrewR : (4 / R) * ((2 + 3 / u₀) * L + 3 * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1)) =
        (8 / R + 12 / (R * u₀)) * L + (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1) := by
      field_simp [hR_pos.ne', hu₀_pos.ne']; ring
    linarith only [hmul, hrewR]
  have hconst_le : 4 + (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1) ≤
      ((4 + (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1)) / L_min) * L :=
    calc _ = ((4 + (12 / R) * ((m_ka : ℝ) * (7 / 10) + (m_u0 : ℝ) * (7 / 10) - 1)) / L_min) * L_min := by
            field_simp [hL_min_pos.ne']
      _ ≤ _ := by gcongr
  have htot_lt := mul_lt_mul_of_pos_right h_margin hL_pos
  have hlhs_eq : L / (1 / A + c_Page) + L / (1 / A + c_Page) = (2 / (1 / A + c_Page)) * L := by ring
  have hcomb : 0 ≤ (A * L + 4) + (4 / R) * (Real.log (K * (N₁ : ℝ) / (σ - 1)) +
        Real.log (K * (N₂ : ℝ) / (σ - 1)) + Real.log (K * (M : ℝ) / (σ - 1))) -
      (L / (1 / A + c_Page) + L / (1 / A + c_Page)) := by
    linarith only [hfour, hzeta_le, hterm₁, hterm₂, hterm₃]
  linarith only [hcomb, h4R_sum, hconst_le, htot_lt, hlhs_eq]

/-- **Universal Page Two-Conductor Siegel-Zero Uniqueness (`c_Page = 1 / 383`, True Primitive Floor):**
    For ANY two distinct real primitive Dirichlet characters `χ₁ mod N₁, χ₂ mod N₂`
    (`N₁, N₂ ≥ 2`), `12 ≤ N₁ * N₂` holds automatically, and `L(s, χ₁)` and `L(s, χ₂)` CANNOT
    simultaneously have real zeros `β₁, β₂ ∈ [1 - (1 / 383) / log(N₁ * N₂), 1)`. -/
theorem universal_page_two_conductor_siegel_uniqueness
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ β₂ : ℝ}
    (hβ₁_lo : 1 - (1 / 383 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂_lo : 1 - (1 / 383 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hz₂ : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) : False := by
  have h12 : (12 : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
    exact_mod_cast twelve_le_mul_of_distinct_primitive hN₁ hN₂ h₁p h₂p hdist
  have hL_gt : (12 / 5 : ℝ) < Real.log ((N₁ : ℝ) * (N₂ : ℝ)) :=
    lt_of_lt_of_le twelve_fifths_lt_log_twelve (Real.log_le_log (by norm_num) h12)
  exact page_two_conductor_contradiction_of_params hN₁ hN₂ h₁p h₂p h₁2 h₂2 hdist
    (R := 7 / 8) (A := 134) (u₀ := 4) (L_min := 12 / 5) (c_Page := 1 / 383) (m_u0 := 2) (m_ka := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hβ₁_lo hβ₁_lt hβ₂_lo hβ₂_lt hz₁ hz₂

/-- Clean `1 / 385` variant of the true-primitive-floor Page Two-Conductor Uniqueness Theorem. -/
theorem universal_page_two_conductor_siegel_uniqueness_one_div_385
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ β₂ : ℝ}
    (hβ₁_lo : 1 - (1 / 385 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂_lo : 1 - (1 / 385 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hz₂ : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) : False := by
  have hL_pos : 0 < Real.log ((N₁ : ℝ) * (N₂ : ℝ)) :=
    lt_trans (by norm_num) (lt_of_lt_of_le twelve_fifths_lt_log_twelve (Real.log_le_log (by norm_num)
      (by exact_mod_cast twelve_le_mul_of_distinct_primitive hN₁ hN₂ h₁p h₂p hdist)))
  have hdiv : (1 / 385 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤
      (1 / 383 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) :=
    div_le_div_of_nonneg_right (by norm_num) hL_pos.le
  exact universal_page_two_conductor_siegel_uniqueness hN₁ hN₂ h₁p h₂p h₁2 h₂2 hdist
    (by linarith) hβ₁_lt (by linarith) hβ₂_lt hz₁ hz₂

/-- Direct `N₁ * N₂ ≥ 4` floor (`log 4 > 4/3`) Page Uniqueness receipt (`c_Page = 1 / 660`,
    `R = 8/9, A = 238, u₀ = 4, m_ka = 13`). -/
theorem universal_page_two_conductor_siegel_uniqueness_one_div_660
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ β₂ : ℝ}
    (hβ₁_lo : 1 - (1 / 660 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂_lo : 1 - (1 / 660 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hz₂ : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) : False := by
  have h4 : (4 : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by
    have hN₁R : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
    have hN₂R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
    nlinarith
  have hL_gt : (4 / 3 : ℝ) < Real.log ((N₁ : ℝ) * (N₂ : ℝ)) :=
    lt_of_lt_of_le four_thirds_lt_log_four (Real.log_le_log (by norm_num) h4)
  exact page_two_conductor_contradiction_of_params hN₁ hN₂ h₁p h₂p h₁2 h₂2 hdist
    (R := 8 / 9) (A := 238) (u₀ := 4) (L_min := 4 / 3) (c_Page := 1 / 660) (m_u0 := 2) (m_ka := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hβ₁_lo hβ₁_lt hβ₂_lo hβ₂_lt hz₁ hz₂

-- ============================================================================
-- SECTION 3: CONDUCTOR-WINDOW UNIQUENESS (`2 ≤ N ≤ Q`) & `#085` HEMISPHERE TRANSFER
-- ============================================================================

private lemma generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {u : ℂ} (hu : ‖u‖ < 1)
    (hL : DirichletCharacter.LFunction χ (1 / (1 - u)) ≠ 0) :
    generalCharUnitDiskH N χ u ≠ 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨_, hs0, _⟩, _, _, _, _⟩ := mobius_crescent_exact hu1
  set s : ℂ := 1 / (1 - u)
  have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := fun h0 => by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h0, zero_div] at hL
    exact hL rfl
  have hpow_ne : (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by linarith)))
  unfold generalCharUnitDiskH
  rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
  exact mul_ne_zero hpow_ne hcomp_ne

theorem page_radius_dominates_off_axis_disk {Q : ℕ} (hQ : 2 ≤ Q) :
    1 / (18732 * Real.log (4 * (Q : ℝ))) < (1 / 660 : ℝ) / Real.log ((Q : ℝ) ^ 2) ∧
    (1 / 660 : ℝ) / Real.log ((Q : ℝ) ^ 2) < (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlogQ2_pos : 0 < Real.log ((Q : ℝ) ^ 2) := by rw [Real.log_pow]; positivity
  have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlog_le_4Q : Real.log (Q : ℝ) ≤ Real.log (4 * (Q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h1 : 1 / (18732 * Real.log (4 * (Q : ℝ))) < (1 / 660 : ℝ) / Real.log ((Q : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) hlogQ2_pos]
    have hlogQ2_eq : Real.log ((Q : ℝ) ^ 2) = 2 * Real.log (Q : ℝ) := by rw [Real.log_pow]; ring
    rw [hlogQ2_eq]
    nlinarith only [hlogQ_pos, hlog_le_4Q]
  exact ⟨h1, div_lt_div_of_pos_right (by norm_num) hlogQ2_pos⟩

theorem page_window_pairwise_uniqueness {Q : ℕ} (_hQ : 2 ≤ Q)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q)
    (hN₂ : 2 ≤ N₂) (hN₂Q : N₂ ≤ Q)
    {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ β₂ : ℝ}
    (hβ₁_lo : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂_lo : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hz₂ : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) : False := by
  have hN₁R : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hN₁QR : (N₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₁Q
  have hN₂QR : (N₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₂Q
  have hlog_pos : 0 < Real.log ((N₁ : ℝ) * (N₂ : ℝ)) := Real.log_pos (by nlinarith)
  have hlog_le : Real.log ((N₁ : ℝ) * (N₂ : ℝ)) ≤ Real.log ((Q : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hdiv_le : (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤
      (1 / 383 : ℝ) / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le
  exact universal_page_two_conductor_siegel_uniqueness hN₁ hN₂ h₁p h₂p h₁2 h₂2 hdist
    (by linarith) hβ₁_lt (by linarith) hβ₂_lt hz₁ hz₂

theorem page_window_at_most_one_exceptional_real_char {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ (N_star : ℕ) (_ : NeZero N_star) (χ_star : DirichletCharacter ℂ N_star),
      ∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → χ ^ 2 = 1 → (N = N_star → ¬ HEq χ χ_star) →
        ∀ β : ℝ, 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
  by_cases hex : ∃ (N₀ : ℕ) (_ : NeZero N₀) (χ₀ : DirichletCharacter ℂ N₀),
      2 ≤ N₀ ∧ N₀ ≤ Q ∧ χ₀.IsPrimitive ∧ χ₀ ^ 2 = 1 ∧
      ∃ β₀ : ℝ, 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₀ ∧ β₀ < 1 ∧
        DirichletCharacter.LFunction χ₀ (β₀ : ℂ) = 0
  · obtain ⟨N₀, hNe₀, χ₀, hN₀2, hN₀Q, h₀p, h₀2, β₀, hβ₀_lo, hβ₀_lt, hz₀⟩ := hex
    refine ⟨N₀, hNe₀, χ₀, fun N _ hN2 hNQ χ hp h2 hdist β hlo hlt hz => ?_⟩
    exact page_window_pairwise_uniqueness hQ hN2 hNQ hN₀2 hN₀Q hp h₀p h2 h₀2
      hdist hlo hlt hβ₀_lo hβ₀_lt hz hz₀
  · push Not at hex
    refine ⟨2, inferInstance, (1 : DirichletCharacter ℂ 2), fun N hNe hN2 hNQ χ hp h2 _ β hlo hlt => ?_⟩
    exact hex N hNe χ hN2 hNQ hp h2 β hlo hlt

theorem page_window_hemisphere_transfer {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ (N_star : ℕ) (_ : NeZero N_star) (χ_star : DirichletCharacter ℂ N_star),
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → χ ^ 2 = 1 → (N = N_star → ¬ HEq χ χ_star) →
        (∀ u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (Q : ℝ)))),
          generalCharUnitDiskH N χ u ≠ 0) ∧
        (∀ r : ℝ, -((1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2)) ≤ r → r < 1 →
          generalCharUnitDiskH N χ (r : ℂ) ≠ 0)) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → χ ^ 2 ≠ 1 →
        ∀ u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (4 * (Q : ℝ)))),
          generalCharUnitDiskH N χ u ≠ 0) ∧
      (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → (χ ^ 2 = 1 → N = N_star → ¬ HEq χ χ_star) →
        ∀ u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (Q : ℝ)))),
          generalCharUnitDiskH N χ u ≠ 0) := by
  obtain ⟨N_star, hNe_star, χ_star, h_excl⟩ := page_window_at_most_one_exceptional_real_char hQ
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlogQ2_gt : (4 / 3 : ℝ) < Real.log ((Q : ℝ) ^ 2) :=
    lt_of_lt_of_le four_thirds_lt_log_four (Real.log_le_log (by norm_num) (by nlinarith))
  have hdom := page_radius_dominates_off_axis_disk hQ
  have hball_mono : ∀ {N : ℕ} (c : ℝ), 0 < c → 2 ≤ N → N ≤ Q →
      Metric.ball (0 : ℂ) (1 / (c * Real.log (4 * (Q : ℝ)))) ⊆
        Metric.ball (0 : ℂ) (1 / (c * Real.log (4 * (N : ℝ)))) := fun {N} c hc hN2 hNQ u hu => by
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hNQR : (N : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hNQ
    have hlog4N_pos : 0 < Real.log (4 * (N : ℝ)) := Real.log_pos (by linarith)
    have hle : 1 / (c * Real.log (4 * (Q : ℝ))) ≤ 1 / (c * Real.log (4 * (N : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hc.le)
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    exact hu.trans_le hle
  have h_real : ∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ^ 2 = 1 → (N = N_star → ¬ HEq χ χ_star) →
      (∀ u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (Q : ℝ)))),
        generalCharUnitDiskH N χ u ≠ 0) ∧
      (∀ r : ℝ, -((1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2)) ≤ r → r < 1 →
        generalCharUnitDiskH N χ (r : ℂ) ≠ 0) := by
    intro N _ hN2 hNQ χ hp h2 hdist
    have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hN2 hp
    have h_seg : ∀ r : ℝ, -((1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2)) ≤ r → r < 1 →
        generalCharUnitDiskH N χ (r : ℂ) ≠ 0 := by
      intro r hr_lo hr_lt
      have hcQ_lt_half : (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < 1 / 2 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      have hu_lt1 : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith, hr_lt⟩
      have hsC : (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by push_cast; rfl
      by_cases hr0 : 0 ≤ r
      · have hs_ge1 : 1 ≤ (1 / (1 - (r : ℂ))).re := by
          rw [hsC, Complex.ofReal_re, le_div_iff₀ (by linarith)]; linarith
        exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 hp hu_lt1
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hs_ge1)
      · have hr_neg : r < 0 := not_le.mp hr0
        set β : ℝ := 1 / (1 - r)
        have h1mβ_lt : 1 - β < (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) := by
          have h1eq : 1 - β = (-r) / (1 - r) := by
            dsimp only [β]; field_simp [show 1 - r ≠ 0 by linarith]; ring
          have hdiv : (-r) / (1 - r) < -r := div_lt_self (by linarith) (by linarith)
          linarith
        have hβ_lt : β < 1 := by dsimp only [β]; rw [div_lt_one (by linarith)]; linarith
        have hL_ne := h_excl N hN2 hNQ χ hp h2 hdist β (by linarith) hβ_lt
        rw [← hsC] at hL_ne
        exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 hp hu_lt1 hL_ne
    have h_disk : ∀ u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (Q : ℝ)))),
        generalCharUnitDiskH N χ u ≠ 0 := by
      intro u hu
      by_cases him : u.im = 0
      · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using him)
        have hu_abs : |u.re| < 1 / (18732 * Real.log (4 * (Q : ℝ))) := by
          rw [Metric.mem_ball, dist_zero_right, hu_eq, Complex.norm_real, Real.norm_eq_abs] at hu
          exact hu
        have hlog4Q_gt : (4 / 3 : ℝ) < Real.log (4 * (Q : ℝ)) :=
          lt_of_lt_of_le four_thirds_lt_log_four (Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 4 * (Q : ℝ) by linarith))
        have hr_lt1 : 1 / (18732 * Real.log (4 * (Q : ℝ))) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        rw [hu_eq]
        exact h_seg u.re (by linarith [(abs_lt.mp hu_abs).1, hdom.1, hdom.2])
          (by linarith [(abs_lt.mp hu_abs).2, hr_lt1])
      · exact (generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk hN2 hp h2 hχ_ne1).1
          u (hball_mono 18732 (by norm_num) hN2 hNQ hu) him
    exact ⟨h_disk, h_seg⟩
  have h_nonreal : ∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → χ ^ 2 ≠ 1 →
      ∀ u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (4 * (Q : ℝ)))),
        generalCharUnitDiskH N χ u ≠ 0 := fun N _ hN2 hNQ χ hp h2 u hu =>
    (generalCharUnitDiskH_nonreal_hemisphere_zero_free hN2 hp h2).2 u
      (hball_mono 3614 (by norm_num) hN2 hNQ hu)
  refine ⟨N_star, hNe_star, χ_star, h_real, h_nonreal, ?_⟩
  intro N _ hN2 hNQ χ hp hdist u hu
  by_cases h2 : χ ^ 2 = 1
  · exact (h_real N hN2 hNQ χ hp h2 (hdist h2)).1 u hu
  · have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
    have hle : 1 / (18732 * Real.log (4 * (Q : ℝ))) ≤ 1 / (3614 * Real.log (4 * (Q : ℝ))) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact h_nonreal N hN2 hNQ χ hp h2 u
      (Metric.mem_ball.mpr ((Metric.mem_ball.mp hu).trans_le hle))

-- ============================================================================
-- SECTION 4: `RH-GUARD-22` PRIMITIVITY NECESSITY & CONCRETE PAIR RECEIPTS
-- ============================================================================

/-- **`RH-GUARD-22b` (Primitivity Necessity Witness):**
    Lifting any real character `χ mod N` (`χ ^ 2 = 1`, `N ≥ 2`) to modulus `k * N` (`k ≥ 2`)
    produces an imprimitive character `χ_lift` (`¬ χ_lift.IsPrimitive`) whose product
    `DirichletCharacter.mul χ χ_lift` equals the principal character `1` mod `lcm N (k * N)`
    (creating a pole at `s = 1` that breaks the 4-term positivity method if primitivity is dropped). -/
theorem rh_guard_22b_imprimitive_lift_pole {N k : ℕ} [NeZero N] (hN2 : 2 ≤ N) (hk2 : 2 ≤ k)
    {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) :
    let χ_lift : DirichletCharacter ℂ (k * N) :=
      DirichletCharacter.changeLevel (Nat.dvd_mul_left N k) χ
    ¬ χ_lift.IsPrimitive ∧ DirichletCharacter.mul χ χ_lift = 1 := by
  intro χ_lift
  have hNe_kN : NeZero (k * N) := ⟨Nat.mul_ne_zero (by linarith) (NeZero.ne N)⟩
  have hnot_prim : ¬ χ_lift.IsPrimitive := by
    intro hp
    rw [DirichletCharacter.IsPrimitive,
      DirichletCharacter.conductor_changeLevel χ (Nat.dvd_mul_left N k)] at hp
    have hdvd : χ.conductor ≤ N := Nat.le_of_dvd (NeZero.pos N) χ.conductor_dvd_level
    have hlt : N < k * N := by nlinarith
    linarith
  have hmul1 : DirichletCharacter.mul χ χ_lift = 1 := by
    rw [DirichletCharacter.mul]
    have htrans : DirichletCharacter.changeLevel (Nat.dvd_lcm_right N (k * N)) χ_lift =
        DirichletCharacter.changeLevel (Nat.dvd_lcm_left N (k * N)) χ := by
      dsimp only [χ_lift]; rw [← DirichletCharacter.changeLevel_trans]
    rw [htrans, ← map_mul, ← pow_two, hχ2, map_one]
  exact ⟨hnot_prim, hmul1⟩

/-- Concrete Page Two-Conductor Uniqueness instantiations on canonical real primitive pairs:
    `(-3, -4)` (`N₁ * N₂ = 12` floor), `(+8, -8)` (same-conductor `N₁ = N₂ = 8` distinct pair),
    and `(-4, -163)` (imbalanced Heegner #9 pair). -/
theorem concrete_real_primitive_page_pairs :
    let χ3 := @oddPrimeQuadCharC 3 ⟨Nat.prime_three⟩
    let χ163 := @oddPrimeQuadCharC 163 ⟨by norm_num⟩
    (∀ β₁ β₂ : ℝ,
      1 - (1 / 383 : ℝ) / Real.log (12 : ℝ) ≤ β₁ → β₁ < 1 →
      1 - (1 / 383 : ℝ) / Real.log (12 : ℝ) ≤ β₂ → β₂ < 1 →
      DirichletCharacter.LFunction χ3 (β₁ : ℂ) = 0 →
      DirichletCharacter.LFunction char4C (β₂ : ℂ) = 0 → False) ∧
    (∀ β₁ β₂ : ℝ,
      1 - (1 / 383 : ℝ) / Real.log (64 : ℝ) ≤ β₁ → β₁ < 1 →
      1 - (1 / 383 : ℝ) / Real.log (64 : ℝ) ≤ β₂ → β₂ < 1 →
      DirichletCharacter.LFunction char8EvenC (β₁ : ℂ) = 0 →
      DirichletCharacter.LFunction char8OddC (β₂ : ℂ) = 0 → False) ∧
    (∀ β₁ β₂ : ℝ,
      1 - (1 / 383 : ℝ) / Real.log (652 : ℝ) ≤ β₁ → β₁ < 1 →
      1 - (1 / 383 : ℝ) / Real.log (652 : ℝ) ≤ β₂ → β₂ < 1 →
      DirichletCharacter.LFunction char4C (β₁ : ℂ) = 0 →
      DirichletCharacter.LFunction χ163 (β₂ : ℂ) = 0 → False) := by
  have h3_props := @oddPrimeQuadCharC_primitive_and_lift 3 ⟨Nat.prime_three⟩ (by norm_num)
  have h163_props := @oddPrimeQuadCharC_primitive_and_lift 163 ⟨by norm_num⟩ (by norm_num)
  have h48_props := char4_char8_primitive_and_lifts
  have hsq_of_inv : ∀ {M : ℕ} {χ : DirichletCharacter ℂ M}, χ⁻¹ = χ → χ ^ 2 = 1 :=
    fun {_} {χ} hinv => by rw [pow_two]; nth_rw 2 [← hinv]; exact mul_inv_cancel χ
  refine ⟨?_, ?_, ?_⟩
  · intro β₁ β₂ h1lo h1lt h2lo h2lt hz1 hz2
    have hlog : ((3 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) = (12 : ℝ) := by norm_num
    rw [← hlog] at h1lo h2lo
    exact universal_page_two_conductor_siegel_uniqueness (N₁ := 3) (N₂ := 4)
      (by norm_num) (by norm_num) h3_props.1 h48_props.1.1
      (hsq_of_inv h3_props.2.1) (hsq_of_inv h48_props.1.2.1)
      (fun h => by norm_num at h) h1lo h1lt h2lo h2lt hz1 hz2
  · intro β₁ β₂ h1lo h1lt h2lo h2lt hz1 hz2
    have hlog : ((8 : ℕ) : ℝ) * ((8 : ℕ) : ℝ) = (64 : ℝ) := by norm_num
    rw [← hlog] at h1lo h2lo
    have hdist8 : (8 : ℕ) = 8 → ¬ HEq char8EvenC char8OddC := fun _ heq => by
      have he : char8EvenC = char8OddC := eq_of_heq heq
      have hod : char8OddC.Odd := h48_props.2.2.2.2.1
      rw [← he] at hod
      exact char8EvenC.not_even_and_odd ⟨h48_props.2.1.2.2.1, hod⟩
    exact universal_page_two_conductor_siegel_uniqueness (N₁ := 8) (N₂ := 8)
      (by norm_num) (by norm_num) h48_props.2.1.1 h48_props.2.2.1
      (hsq_of_inv h48_props.2.1.2.1) (hsq_of_inv h48_props.2.2.2.1)
      hdist8 h1lo h1lt h2lo h2lt hz1 hz2
  · intro β₁ β₂ h1lo h1lt h2lo h2lt hz1 hz2
    have hlog : ((4 : ℕ) : ℝ) * ((163 : ℕ) : ℝ) = (652 : ℝ) := by norm_num
    rw [← hlog] at h1lo h2lo
    exact universal_page_two_conductor_siegel_uniqueness (N₁ := 4) (N₂ := 163)
      (by norm_num) (by norm_num) h48_props.1.1 h163_props.1
      (hsq_of_inv h48_props.1.2.1) (hsq_of_inv h163_props.2.1)
      (fun h => by norm_num at h) h1lo h1lt h2lo h2lt hz1 hz2

end

#print axioms mul_apply_natCast_split
#print axioms four_char_product_re_eq_and_nonneg
#print axioms dirichlet_four_char_logDeriv_nonneg
#print axioms ne_one_of_isPrimitive_two_le
#print axioms mul_ne_one_of_distinct_real_primitive
#print axioms dirichlet_char_mod_two_eq_one
#print axioms dirichlet_char_mod_three_unique_nontrivial
#print axioms twelve_le_mul_of_distinct_primitive
#print axioms twelve_fifths_lt_log_twelve
#print axioms universal_page_two_conductor_siegel_uniqueness
#print axioms universal_page_two_conductor_siegel_uniqueness_one_div_385
#print axioms universal_page_two_conductor_siegel_uniqueness_one_div_660
#print axioms page_radius_dominates_off_axis_disk
#print axioms page_window_pairwise_uniqueness
#print axioms page_window_at_most_one_exceptional_real_char
#print axioms page_window_hemisphere_transfer
#print axioms rh_guard_22b_imprimitive_lift_pole
#print axioms concrete_real_primitive_page_pairs

end ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
