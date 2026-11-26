module

public import RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
public import RiemannHypothesis.Research.DeuringHeilbronnMarginEngine
public import RiemannHypothesis.Research.DeuringHeilbronnLinnikTuranEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CoupledDirichletIteratedDerivEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnLinnikTuranEngine

@[expose] public section

/-!
# All-Conductor Deuring–Heilbronn Repulsion & `#085` Hemisphere Widening (`GRH32` Lane S1)

Synthesizes the coupled oscillatory kernel, unconditional `F₁`-clean Linnik–Turán Deuring–Heilbronn
repulsion (`linnik_turan_repulsion_from_f1_clean`), explicit smoothed-kernel contracts
(`DeuringHeilbronnStripContract`), `#085` Southern-Hemisphere widening (`deuring_heilbronn_window_hemisphere_widening`),
concrete finite-`Q` crossover receipts (`Q = 2, 163, 10^100`), and formal guardrails `RH-GUARD-23a..e`.
-/

-- ============================================================================
-- SECTION 1: CANONICAL INERT EXTINCTION (`d = -3, -4, -163`) & RH-GUARD-23a
-- ============================================================================

private lemma chi163_at_two_neg_one :
    @oddPrimeQuadCharC 163 ⟨by norm_num⟩ (2 : ZMod 163) = -1 := by
  have : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  have step : ∀ {a b q : ℕ}, a = q * 163 + b → ((a : ℕ) : ZMod 163) = ((b : ℕ) : ZMod 163) := by
    intro a b q h; rw [h]; push_cast
    rw [show (163 : ZMod 163) = 0 from ZMod.natCast_self 163]; ring
  have h2_81 : (2 : ZMod 163) ^ 81 = -1 := by
    have h9 : (2 : ZMod 163) ^ 9 = ((23 : ℕ) : ZMod 163) :=
      (Nat.cast_pow 2 9).symm.trans (step (q := 3) (by norm_num))
    have h18 : ((23 : ℕ) : ZMod 163) ^ 2 = ((40 : ℕ) : ZMod 163) :=
      (Nat.cast_pow 23 2).symm.trans (step (q := 3) (by norm_num))
    have h36 : ((40 : ℕ) : ZMod 163) ^ 2 = ((133 : ℕ) : ZMod 163) :=
      (Nat.cast_pow 40 2).symm.trans (step (q := 9) (by norm_num))
    have h72 : ((133 : ℕ) : ZMod 163) ^ 2 = ((85 : ℕ) : ZMod 163) :=
      (Nat.cast_pow 133 2).symm.trans (step (q := 108) (by norm_num))
    have h81 : ((85 : ℕ) : ZMod 163) * ((23 : ℕ) : ZMod 163) = -1 := by
      refine eq_neg_of_add_eq_zero_left ?_
      have h0 : ((85 * 23 + 1 : ℕ) : ZMod 163) = ((0 : ℕ) : ZMod 163) := step (q := 12) (by norm_num)
      push_cast at h0; exact h0
    calc (2 : ZMod 163) ^ 81
        = (((((2 : ZMod 163) ^ 9) ^ 2) ^ 2) ^ 2) * (2 : ZMod 163) ^ 9 := by ring
      _ = -1 := by rw [h9, h18, h36, h72, h81]
  have hnsq : ¬ IsSquare (2 : ZMod 163) := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := fun h => by
      rw [h, mul_zero] at hx
      have hm : (2 : ℕ) ≡ 0 [MOD 163] :=
        (ZMod.natCast_eq_natCast_iff 2 0 163).mp (by push_cast; exact hx)
      rw [Nat.ModEq] at hm; norm_num at hm
    have hsq_81 : (-1 : ZMod 163) = 1 := calc
      (-1 : ZMod 163) = (2 : ZMod 163) ^ 81 := h2_81.symm
      _ = (x * x) ^ 81 := by rw [hx]
      _ = x ^ (163 - 1) := by ring
      _ = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have h2_0 : ((2 : ℕ) : ZMod 163) = ((0 : ℕ) : ZMod 163) := by
      change ((1 + 1 : ℕ) : ZMod 163) = 0; push_cast; linear_combination -hsq_81
    have hm := (ZMod.natCast_eq_natCast_iff 2 0 163).mp h2_0
    rw [Nat.ModEq] at hm; norm_num at hm
  unfold oddPrimeQuadCharC; rw [MulChar.ringHomComp_apply]
  change ((quadraticChar (ZMod 163) (2 : ZMod 163) : ℤ) : ℂ) = -1
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; norm_num

/-- Canonical inert-prime extinction for `d = -3` (`p = 2`), `d = -4` (`p = 3`), and
    `d = -163` (`p = 2, 3`), vanishing `(1 + χ₁(p)) * (1 + c) = 0` for any coupling `c : ℂ`. -/
public theorem canonical_inert_extinction_d3_d4_d163 (c : ℂ) :
    let χ3 := @oddPrimeQuadCharC 3 ⟨Nat.prime_three⟩
    let χ163 := @oddPrimeQuadCharC 163 ⟨by norm_num⟩
    χ3 (2 : ZMod 3) = -1 ∧ (1 + χ3 (2 : ZMod 3)) * (1 + c) = 0 ∧
    char4C (3 : ZMod 4) = -1 ∧ (1 + char4C (3 : ZMod 4)) * (1 + c) = 0 ∧
    χ163 (2 : ZMod 163) = -1 ∧ (1 + χ163 (2 : ZMod 163)) * (1 + c) = 0 := by
  intro χ3 χ163
  have h3_2 : χ3 (2 : ZMod 3) = -1 := by
    have h3_p := @oddPrimeQuadCharC_primitive_and_lift 3 ⟨Nat.prime_three⟩ (by norm_num)
    rw [eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self 3 : (2 : ZMod 3) + 1 = 0)]
    exact h3_p.2.2.2.1 (by norm_num)
  have h4_3 : char4C (3 : ZMod 4) = -1 := by
    rw [eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self 4 : (3 : ZMod 4) + 1 = 0)]
    exact char4_char8_primitive_and_lifts.1.2.2.1
  have h163_2 : χ163 (2 : ZMod 163) = -1 := chi163_at_two_neg_one
  refine ⟨h3_2, by rw [h3_2]; ring, h4_3, by rw [h4_3]; ring, h163_2, by rw [h163_2]; ring⟩

/-- **`RH-GUARD-23a` (Damped-Weight Sign & Shift Trap):**
    (1) At any prime/integer `p ≥ 2` where `χ₁(p) = -1` (verified unconditionally for `d = -3, -4, -163`),
        multiplying `Λ(n)` by `(1 + χ₁(p) * p^(1 - β₁))` is strictly negative for all `β₁ < 1`.
    (2) Conversely, `(1 + χ₁(n).re * n^(-(1 - β₁))) ≥ 0` preserves termwise positivity for all
        `n ≥ 1`, but summing `- (χ₁(n) n^(-(1 - β₁))) Λ(n) n^{-σ}` shifts `-L'/L(·, χ₁)`
        rightward to `σ + (1 - β₁) > 1` away from `β₁`, hitting `RH-GUARD-22d`'s pointwise ceiling. -/
public theorem rh_guard_23a_damped_weight_trap {N₁ : ℕ} [NeZero N₁]
    {χ₁ : DirichletCharacter ℂ N₁} (hχ₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1) :
    (∀ p : ℕ, 2 ≤ p → χ₁ (p : ZMod N₁) = -1 →
      1 + (χ₁ (p : ZMod N₁)).re * (p : ℝ) ^ (1 - β₁) < 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      0 ≤ ArithmeticFunction.vonMangoldt n * (1 + (χ₁ (n : ZMod N₁)).re * (n : ℝ) ^ (-(1 - β₁)))) ∧
    (∀ σ : ℝ, 1 < σ →
      1 < σ + (1 - β₁) ∧
      LSeries (fun n : ℕ => χ₁ (n : ZMod N₁) * (ArithmeticFunction.vonMangoldt n : ℂ))
        ((σ + (1 - β₁) : ℝ) : ℂ) =
      -deriv (DirichletCharacter.LFunction χ₁) ((σ + (1 - β₁) : ℝ) : ℂ) /
        DirichletCharacter.LFunction χ₁ ((σ + (1 - β₁) : ℝ) : ℂ)) := by
  have hre_abs : ∀ n : ℕ, |(χ₁ (n : ZMod N₁)).re| ≤ 1 := fun n => by
    by_cases hu : IsUnit (n : ZMod N₁)
    · have hsq : χ₁ (n : ZMod N₁) ^ 2 = 1 := by
        calc χ₁ (n : ZMod N₁) ^ 2 = (χ₁ ^ 2) (n : ZMod N₁) := by rw [pow_two, pow_two, MulChar.mul_apply]
          _ = (1 : DirichletCharacter ℂ N₁) (n : ZMod N₁) := by rw [hχ₁2]
          _ = 1 := MulChar.one_apply hu
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    · rw [χ₁.map_nonunit hu]; simp
  refine ⟨fun p hp hneg => ?_, fun n hn => ?_, fun σ hσ => ?_⟩
  · have h_rpow : (1 : ℝ) < (p : ℝ) ^ (1 - β₁) :=
      Real.one_lt_rpow (by exact_mod_cast (by linarith : 1 < p)) (sub_pos.mpr hβ₁_lt)
    rw [hneg, Complex.neg_re, Complex.one_re]; linarith
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow_le : (n : ℝ) ^ (-(1 - β₁)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 - β₁)) := Real.rpow_nonneg (by positivity) _
    have hprod_ge : -1 ≤ (χ₁ (n : ZMod N₁)).re * (n : ℝ) ^ (-(1 - β₁)) := by
      have h1 : -1 ≤ (χ₁ (n : ZMod N₁)).re := (abs_le.mp (hre_abs n)).1
      nlinarith
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  · have hσ1 : 1 < (((σ + (1 - β₁) : ℝ) : ℂ)).re := by simp; linarith
    refine ⟨by linarith, ?_⟩
    rw [DirichletCharacter.LFunction_eq_LSeries χ₁ hσ1,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ₁ hσ1,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ₁ hσ1]
    rfl

-- ============================================================================
-- SECTION 2: SMOOTHED-KERNEL DEURING–HEILBRONN CONTRACTS & PAGE CROSSOVER
-- ============================================================================

/-- Explicit Deuring–Heilbronn smoothed-kernel contract parameters `(c₁, c₂, δ_abs)`. -/
public structure DeuringHeilbronnStripContract where
  c₁ : ℝ
  c₂ : ℝ
  δ_abs : ℝ
  hc₁_pos : 0 < c₁
  hc₂_pos : 0 < c₂
  hδ_pos : 0 < δ_abs
  hδ_le : δ_abs ≤ 1 / 2

/-- Quantitative Deuring–Heilbronn strip width `min δ_abs (c₁ * log (c₂ / ε) / log (4 * Q))`. -/
public noncomputable def dhWidth (C : DeuringHeilbronnStripContract) (ε Q : ℝ) : ℝ :=
  min C.δ_abs ((C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * Q))

/-- Explicit smoothed-kernel Deuring–Heilbronn zero-free strip hypothesis modulo an exceptional real
    primitive character `(χ₁ mod N₁, β₁)` across all distinct primitive `χ₂ mod N₂` (`2 ≤ N₂ ≤ Q`)
    in `|Im(s)| ≤ 1`. -/
public def DeuringHeilbronnStripHypothesis (C : DeuringHeilbronnStripContract) (Q : ℕ)
    {N₁ : ℕ} [NeZero N₁] (χ₁ : DirichletCharacter ℂ N₁) (β₁ : ℝ) : Prop :=
  ∀ (N₂ : ℕ) [NeZero N₂], 2 ≤ N₂ → N₂ ≤ Q → ∀ (χ₂ : DirichletCharacter ℂ N₂),
    χ₂.IsPrimitive → (N₁ = N₂ → ¬ HEq χ₁ χ₂) →
    ∀ s : ℂ, 1 - dhWidth C ((1 - β₁) * Real.log (4 * (Q : ℝ))) Q ≤ s.re → s.re < 1 →
      |s.im| ≤ 1 → DirichletCharacter.LFunction χ₂ s ≠ 0

/-- Phase 1 rigorous Borel–Carathéodory + Chebyshev-contour (`10 * e`) Deuring–Heilbronn contract:
    `c₁ = 1 / 3593`, `c₂ = 8.29e-29`, saturation cap `δ_abs = 1 / 120`. -/
public noncomputable def dhContractBC10e : DeuringHeilbronnStripContract where
  c₁ := 1 / 3593
  c₂ := 829 / 10 ^ 31
  δ_abs := 1 / 120
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hδ_pos := by norm_num
  hδ_le := by norm_num

/-- Phase 1 Borel–Carathéodory (`8 * e`) Deuring–Heilbronn contract benchmark. -/
public noncomputable def dhContractBC8e : DeuringHeilbronnStripContract where
  c₁ := 1 / 3506
  c₂ := 316 / 10 ^ 30
  δ_abs := 1 / 120
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hδ_pos := by norm_num
  hδ_le := by norm_num

/-- Phase 1 Hadamard-grade (`2 * e`) Deuring–Heilbronn benchmark contract. -/
public noncomputable def dhContractHadamardBench : DeuringHeilbronnStripContract where
  c₁ := 1 / 71
  c₂ := 355 / 10 ^ 15
  δ_abs := 1 / 120
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hδ_pos := by norm_num
  hδ_le := by norm_num

/-- **All-Conductor Deuring–Heilbronn Beating Page (`1 / 383`) & `#085` (`1 / 18732`):**
    Given any `DeuringHeilbronnStripContract C` and `Q ≥ 2`:
    (1) For `ε < C.c₂ * Real.exp (-(1 / 383) / C.c₁)` (`Q ≥ 4`, unsaturated) — or
        `ε < C.c₂ * Real.exp (-(1 / 255) / C.c₁)` for all `Q ≥ 2` — `dhWidth C ε Q` strictly
        widens past Page's all-conductor window barrier `(1 / 383) / Real.log (Q ^ 2)`.
    (2) For `ε < C.c₂ * Real.exp (-(1 / 18732) / C.c₁)` and `1 / (18732 * Real.log (4 * Q)) < C.δ_abs`,
        `dhWidth C ε Q` strictly exceeds `#085`'s off-axis radius `1 / (18732 * Real.log (4 * Q))`.
    (3) If `DeuringHeilbronnStripHypothesis C χ₁ β₁` holds with `β₁ = 1 - ε / Real.log (4 * Q)`,
        all distinct primitive `χ₂ mod N₂` (`2 ≤ N₂ ≤ Q`) are zero-free in that widened strip. -/
public theorem smoothed_kernel_deuring_heilbronn_repels_past_page
    (C : DeuringHeilbronnStripContract) {Q : ℕ} (hQ : 2 ≤ Q) {ε : ℝ} (hε_pos : 0 < ε) :
    (4 ≤ Q → ε < C.c₂ * Real.exp (-(1 / 383 : ℝ) / C.c₁) →
      (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < C.δ_abs →
      (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < dhWidth C ε Q) ∧
    (ε < C.c₂ * Real.exp (-(1 / 255 : ℝ) / C.c₁) →
      (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < C.δ_abs →
      (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) < dhWidth C ε Q) ∧
    (ε < C.c₂ * Real.exp (-(1 / 18732 : ℝ) / C.c₁) →
      1 / (18732 * Real.log (4 * (Q : ℝ))) < C.δ_abs →
      1 / (18732 * Real.log (4 * (Q : ℝ))) < dhWidth C ε Q) := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlogQ2_pos : 0 < Real.log ((Q : ℝ) ^ 2) := by
    rw [Real.log_pow]; exact mul_pos (by norm_num) hlogQ_pos
  have hc1_ne : C.c₁ ≠ 0 := C.hc₁_pos.ne'
  have hlog_amp : ∀ (A : ℝ), ε < C.c₂ * Real.exp (-A / C.c₁) → A < C.c₁ * Real.log (C.c₂ / ε) := by
    intro A hε_lt
    have hexp_lt : Real.exp (A / C.c₁) < C.c₂ / ε := by
      rw [lt_div_iff₀ hε_pos]
      calc Real.exp (A / C.c₁) * ε = ε * Real.exp (A / C.c₁) := mul_comm _ _
        _ < (C.c₂ * Real.exp (-A / C.c₁)) * Real.exp (A / C.c₁) := by gcongr
        _ = C.c₂ * (Real.exp (-A / C.c₁) * Real.exp (A / C.c₁)) := by ring
        _ = C.c₂ := by rw [← Real.exp_add, show -A / C.c₁ + A / C.c₁ = 0 by ring, Real.exp_zero, mul_one]
    have hlog_gt : A / C.c₁ < Real.log (C.c₂ / ε) :=
      (Real.log_exp (A / C.c₁)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_lt)
    exact (div_lt_iff₀' C.hc₁_pos).mp hlog_gt
  refine ⟨fun hQ4 hε_lt hδ_gt => ?_, fun hε_lt hδ_gt => ?_, fun hε_lt hδ_gt => ?_⟩
  · have hQ4R : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ4
    have hlog_4Q_le : Real.log (4 * (Q : ℝ)) ≤ Real.log ((Q : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hA := hlog_amp (1 / 383) hε_lt
    have h2 : (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) <
        (C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * (Q : ℝ)) := by
      calc (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2)
          ≤ (1 / 383 : ℝ) / Real.log (4 * (Q : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) hlog4Q_pos hlog_4Q_le
        _ < (C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * (Q : ℝ)) :=
            div_lt_div_of_pos_right hA hlog4Q_pos
    exact lt_min hδ_gt h2
  · have h4Q_le_Q3 : 4 * (Q : ℝ) ≤ (Q : ℝ) ^ 3 := by nlinarith
    have hlog_4Q_le : Real.log (4 * (Q : ℝ)) ≤ (3 / 2 : ℝ) * Real.log ((Q : ℝ) ^ 2) := by
      have h1 : Real.log (4 * (Q : ℝ)) ≤ Real.log ((Q : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) h4Q_le_Q3
      rw [Real.log_pow] at h1 ⊢; push_cast at h1 ⊢; linarith
    have hA := hlog_amp (1 / 255) hε_lt
    have h2 : (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) <
        (C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * (Q : ℝ)) := by
      calc (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2)
          = (3 / 2 * (1 / 383 : ℝ)) / ((3 / 2 : ℝ) * Real.log ((Q : ℝ) ^ 2)) := by ring
        _ ≤ (1 / 255 : ℝ) / ((3 / 2 : ℝ) * Real.log ((Q : ℝ) ^ 2)) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (1 / 255 : ℝ) / Real.log (4 * (Q : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) hlog4Q_pos hlog_4Q_le
        _ < (C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * (Q : ℝ)) :=
            div_lt_div_of_pos_right hA hlog4Q_pos
    exact lt_min hδ_gt h2
  · have hA := hlog_amp (1 / 18732) hε_lt
    have h2 : 1 / (18732 * Real.log (4 * (Q : ℝ))) <
        (C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * (Q : ℝ)) := by
      rw [show (1 : ℝ) / (18732 * Real.log (4 * (Q : ℝ))) = (1 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring]
      exact div_lt_div_of_pos_right hA hlog4Q_pos
    exact lt_min hδ_gt h2

/-- Rigorous Phase 1 crossover verification for `dhContractBC10e`:
    at `ε ≤ 6 / 10 ^ 33` (within Phase 1 float cutoff `7.001e-33`), `dhContractBC10e` strictly beats
    Page `1 / 383` and `#085` `1 / 18732`; at `ε = 10 ^ (-35 : ℤ)` and `10 ^ (-50 : ℤ)` it yields
    `> 78×` and `> 260×` widening ratios over `1 / 18732` (Phase 1 exact probe: `83.07×` and `263.15×`). -/
public theorem bc10e_explicit_crossover_receipts :
    (∀ ε : ℝ, 0 < ε → ε ≤ 6 / 10 ^ 33 →
      (1 / 383 : ℝ) < dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ε) ∧
      (1 / 18732 : ℝ) < dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ε)) ∧
    ((78 : ℝ) * (1 / 18732 : ℝ) < dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ((10 : ℝ) ^ (-35 : ℤ))) ∧
     (260 : ℝ) * (1 / 18732 : ℝ) < dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ((10 : ℝ) ^ (-50 : ℤ)))) := by
  have he_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog_ge_pow : ∀ (x : ℝ) (n : ℕ), (68 / 25 : ℝ) ^ n < x → (n : ℝ) < Real.log x := by
    intro x n hx
    have hexp_lt : Real.exp (n : ℝ) < x := calc
      Real.exp (n : ℝ) = Real.exp ((n : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ n := Real.exp_natCast_mul _ _
      _ ≤ (68 / 25 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) he_lt.le n
      _ < x := hx
    exact (Real.log_exp (n : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_lt)
  refine ⟨fun ε hε_pos hε_le => ?_, ?_⟩
  · have h_ratio : Real.exp (47 / 5 : ℝ) < dhContractBC10e.c₂ / ε := by
      have hpow5 : (Real.exp (47 / 5 : ℝ)) ^ 5 < ((829 / 10 ^ 31 : ℝ) / (6 / 10 ^ 33 : ℝ)) ^ 5 := calc
        (Real.exp (47 / 5 : ℝ)) ^ 5 = Real.exp ((5 : ℕ) * (47 / 5 : ℝ)) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp ((47 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 47 := Real.exp_natCast_mul _ _
        _ ≤ (68 / 25 : ℝ) ^ 47 := pow_le_pow_left₀ (by positivity) he_lt.le 47
        _ < ((829 / 10 ^ 31 : ℝ) / (6 / 10 ^ 33 : ℝ)) ^ 5 := by norm_num
      have hlt1 : Real.exp (47 / 5 : ℝ) < (829 / 10 ^ 31 : ℝ) / (6 / 10 ^ 33 : ℝ) :=
        lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow5
      exact hlt1.trans_le (div_le_div_of_nonneg_left (by positivity) hε_pos hε_le)
    have hlog47 : (47 / 5 : ℝ) < Real.log (dhContractBC10e.c₂ / ε) :=
      (Real.log_exp (47 / 5 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) h_ratio)
    have hgt : (1 / 383 : ℝ) < dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ε) := by
      dsimp only [dhContractBC10e] at *; linarith
    exact ⟨hgt, lt_trans (by norm_num) hgt⟩
  · have h35 : (68 / 25 : ℝ) ^ 15 < dhContractBC10e.c₂ / ((10 : ℝ) ^ (-35 : ℤ)) := by
      dsimp only [dhContractBC10e]; norm_num
    have h50 : (68 / 25 : ℝ) ^ 50 < dhContractBC10e.c₂ / ((10 : ℝ) ^ (-50 : ℤ)) := by
      dsimp only [dhContractBC10e]; norm_num
    have hl15 := hlog_ge_pow _ 15 h35
    have hl50 := hlog_ge_pow _ 50 h50
    dsimp only [dhContractBC10e] at hl15 hl50 ⊢
    constructor <;> nlinarith

-- ============================================================================
-- SECTION 3: `#085` HEMISPHERE WIDENING FOR `generalCharUnitDiskH`
-- ============================================================================

/-- Public bridge promoting `DirichletCharacter.LFunction χ (1 / (1 - u)) ≠ 0` to
    `generalCharUnitDiskH N χ u ≠ 0` on the Southern Hemisphere `‖u‖ < 1`. -/
public theorem generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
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

/-- Removing the artificial `‖u‖ ≤ 1 / 5000` distortion cap: for EVERY `‖u‖ ≤ 1 / 2` in the
    `#085` South-Pole disk, `s = 1 / (1 - u)` obeys `|s.im| ≤ 2 / 3 < 1` and `1 - s.re ≤ ‖u‖ / (1 + ‖u‖)`. -/
public theorem south_pole_half_disk_imag_bound {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    let s : ℂ := 1 / (1 - u)
    1 - s.re ≤ ‖u‖ / (1 + ‖u‖) ∧ |s.im| ≤ 2 / 3 ∧ |s.im| < 1 := by
  intro s
  have hu_lt1 : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  obtain ⟨hre_bd, _, him_bd, _⟩ := mobius_south_pole_re_im_bounds hu_lt1
  have hden : (3 / 4 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have him_le : |s.im| ≤ 2 / 3 := calc
    |s.im| ≤ ‖u‖ / (1 - ‖u‖ ^ 2) := him_bd
    _ ≤ (1 / 2 : ℝ) / (3 / 4 : ℝ) := div_le_div₀ (by norm_num) hu (by norm_num) hden
    _ = 2 / 3 := by norm_num
  exact ⟨hre_bd, him_le, him_le.trans_lt (by norm_num)⟩

/-- Generic `#085` Hemisphere Widening Transfer: any strip zero-free region of width `δ_strip ≤ 1 / 2`
    around `Re(s) = 1` on `|Im(s)| ≤ 2 / 3` transfers unconditionally into the South-Pole open disk
    `Metric.ball (0 : ℂ) δ_strip` for `generalCharUnitDiskH N χ`. -/
public theorem deuring_heilbronn_hemisphere_widening_of_strip {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {δ_strip : ℝ}
    (_hδ_pos : 0 < δ_strip) (hδ_le : δ_strip ≤ 1 / 2)
    (h_strip : ∀ s : ℂ, 1 - δ_strip < s.re → s.re < 1 → |s.im| ≤ 2 / 3 →
      DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ u ∈ Metric.ball (0 : ℂ) δ_strip, generalCharUnitDiskH N χ u ≠ 0 := by
  intro u hu
  have hu_lt : ‖u‖ < δ_strip := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hu_half : ‖u‖ ≤ 1 / 2 := hu_lt.le.trans hδ_le
  have hu_lt1 : ‖u‖ < 1 := hu_half.trans_lt (by norm_num)
  obtain ⟨hre_bd, him_le, _⟩ := south_pole_half_disk_imag_bound hu_half
  set s : ℂ := 1 / (1 - u)
  have hs_re_gt : 1 - δ_strip < s.re := by
    have h1 : ‖u‖ / (1 + ‖u‖) ≤ ‖u‖ :=
      div_le_self (norm_nonneg u) (by linarith [norm_nonneg u])
    linarith [hre_bd.trans h1]
  have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 := by
    by_cases hs_ge1 : 1 ≤ s.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
        (Or.inl (ne_one_of_isPrimitive_two_le hN2 h_prim)) hs_ge1
    · push Not at hs_ge1
      exact h_strip s hs_re_gt hs_ge1 him_le
  exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 h_prim hu_lt1 hL_ne

/-- **All-Conductor Deuring–Heilbronn `#085` Hemisphere Widening Theorem:**
    Under a `DeuringHeilbronnStripHypothesis C χ₁ β₁` modulo real primitive `χ₁ mod N₁`
    (`2 ≤ N₁ ≤ Q`, `β₁ = 1 - ε / Real.log (4 * Q)`), EVERY distinct primitive `χ mod N` (`2 ≤ N ≤ Q`)
    is zero-free for `generalCharUnitDiskH N χ` on the widened South-Pole open disk
    `Metric.ball (0 : ℂ) r_DH`, where `r_DH := max (1 / (18732 * Real.log (4 * Q))) (dhWidth C ε Q)`
    satisfies `r_Page(Q) < r_DH` whenever `ε < C.c₂ * Real.exp (-(1 / 18732) / C.c₁)` and
    `1 / (18732 * Real.log (4 * Q)) < C.δ_abs`. -/
public theorem deuring_heilbronn_window_hemisphere_widening
    (C : DeuringHeilbronnStripContract) {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q)
    (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁)
    (hDH : DeuringHeilbronnStripHypothesis C Q χ₁ β₁) :
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
    let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth C ε Q)
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
    (ε < C.c₂ * Real.exp (-(1 / 18732 : ℝ) / C.c₁) → r_Page < C.δ_abs → r_Page < r_DH) := by
  intro ε r_Page r_DH
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr hβ₁_lt) hlog4Q_pos
  have hrPage_pos : 0 < r_Page := by positivity
  have hlog4Q_gt : (1 : ℝ) < Real.log (4 * (Q : ℝ)) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by linarith))
  have hrPage_lt_half : r_Page ≤ 1 / 2 := by
    dsimp only [r_Page]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hrDH_pos : 0 < r_DH := lt_of_lt_of_le hrPage_pos (le_max_left _ _)
  have hrDH_le_half : r_DH ≤ 1 / 2 := max_le hrPage_lt_half ((min_le_left _ _).trans C.hδ_le)
  refine ⟨fun N _ hN2 hNQ χ hprim hdist u hu => ?_, fun hε_lt hδ_gt => ?_⟩
  · have hu_norm : ‖u‖ < r_DH := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rcases le_or_gt r_Page (dhWidth C ε Q) with hdh_ge | hdh_lt
    · have hrDH_eq : r_DH = dhWidth C ε Q := max_eq_right hdh_ge
      refine deuring_heilbronn_hemisphere_widening_of_strip hN2 hprim hrDH_pos hrDH_le_half
        (fun s hs_re hs_lt1 hs_im => ?_) u hu
      exact hDH N hN2 hNQ χ hprim (fun heq heq' => hdist heq.symm heq'.symm) s
        (by rw [← hrDH_eq]; exact hs_re.le) hs_lt1 (hs_im.trans (by norm_num))
    · have hrDH_eq : r_DH = r_Page := max_eq_left hdh_lt.le
      rw [hrDH_eq] at hu_norm
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hNQR : (N : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hNQ
      have hlog4N_pos : 0 < Real.log (4 * (N : ℝ)) := Real.log_pos (by linarith)
      have hlog4N_le : Real.log (4 * (N : ℝ)) ≤ Real.log (4 * (Q : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hrPage_le_N : r_Page ≤ 1 / (18732 * Real.log (4 * (N : ℝ))) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left hlog4N_le (by norm_num))
      by_cases h2 : χ ^ 2 = 1
      · have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hN2 hprim
        by_cases him : u.im = 0
        · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using him)
          have hu_abs : |u.re| < r_Page := by
            rw [hu_eq, Complex.norm_real, Real.norm_eq_abs] at hu_norm; exact hu_norm
          by_cases hr0 : 0 ≤ u.re
          · have hr_ltN : u.re < 1 / (18732 * Real.log (4 * (N : ℝ))) :=
              (lt_of_le_of_lt (le_abs_self _) hu_abs).trans_le hrPage_le_N
            rw [hu_eq]
            exact (generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk hN2 hprim h2 hχ_ne1).2.1
              u.re hr0 hr_ltN
          · have hu_lt1 : ‖u‖ < 1 := hu_norm.trans_le (hrPage_lt_half.trans (by norm_num))
            have hr_neg : u.re < 0 := not_le.mp hr0
            have h1mu_pos : 0 < 1 - u.re := by linarith [(abs_lt.mp hu_abs).1, hrPage_lt_half]
            set β : ℝ := 1 / (1 - u.re)
            have hsC : (1 : ℂ) / (1 - u) = (β : ℂ) := by
              rw [hu_eq]; dsimp only [β]; push_cast; rfl
            have hβ_lt : β < 1 := by
              dsimp only [β]; rw [div_lt_one h1mu_pos]; linarith
            have hdom := page_radius_dominates_off_axis_disk hQ
            have h1mβ_lt : 1 - β < (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) := by
              have h1eq : 1 - β = (-u.re) / (1 - u.re) := by
                dsimp only [β]; field_simp [h1mu_pos.ne']; ring
              have hdiv : (-u.re) / (1 - u.re) < -u.re :=
                div_lt_self (by linarith) (by linarith)
              linarith [(abs_lt.mp hu_abs).1, hdom.1, hdom.2]
            refine generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hN2 hprim hu_lt1 ?_
            rw [hsC]
            intro hL0
            exact page_window_pairwise_uniqueness hQ hN₁ hN₁Q hN2 hNQ h₁p hprim h₁2 h2
              (fun heq heq' => hdist heq.symm heq'.symm) hβ₁_page hβ₁_lt
              (by linarith) hβ_lt hβ₁_zero hL0
        · have huN : u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (N : ℝ)))) :=
            Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hu_norm.trans_le hrPage_le_N)
          exact (generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk hN2 hprim h2 hχ_ne1).1
            u huN him
      · have hrPage_le_3614 : r_Page ≤ 1 / (3614 * Real.log (4 * (N : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul (by norm_num) hlog4N_le hlog4N_pos.le (by norm_num))
        have huN : u ∈ Metric.ball (0 : ℂ) (1 / (3614 * Real.log (4 * (N : ℝ)))) :=
          Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hu_norm.trans_le hrPage_le_3614)
        exact (generalCharUnitDiskH_nonreal_hemisphere_zero_free hN2 hprim h2).2 u huN
  · exact lt_of_lt_of_le ((smoothed_kernel_deuring_heilbronn_repels_past_page C hQ hε_pos).2.2 hε_lt hδ_gt)
      (le_max_right _ _)

/-- **Concrete `#085` Hemisphere Widening & Saturation Receipts:**
    - For ALL `Q ≥ 2` (specifically `Q ∈ {2, 163, 10^100}`), `dhContractBC10e` achieves
      `> 78×` widening over `r_Page(Q)` at `ε = 10^{-35}` and `> 260×` widening at `ε = 10^{-50}`
      (Phase 1 exact probe: `83.07×` and `263.15×`).
    - Under `dhContractHadamardBench` at `ε = 10^{-20}`, both `Q = 2` and `Q = 163` saturate
      the `#085` South-Pole disk at the constant cap `δ_abs = 1 / 120` (`|Im(s)| ≤ 2 / 3 < 1`). -/
public theorem concrete_hemisphere_widening_receipts :
    (∀ Q : ℕ, 2 ≤ Q →
      (78 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        dhWidth dhContractBC10e ((10 : ℝ) ^ (-35 : ℤ)) Q ∧
      (260 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        dhWidth dhContractBC10e ((10 : ℝ) ^ (-50 : ℤ)) Q) ∧
    (dhWidth dhContractHadamardBench ((10 : ℝ) ^ (-20 : ℤ)) 2 = 1 / 120 ∧
     dhWidth dhContractHadamardBench ((10 : ℝ) ^ (-20 : ℤ)) 163 = 1 / 120) := by
  have he_lt : Real.exp 1 < 68 / 25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : 27 / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_ge_pow : ∀ (x : ℝ) (n : ℕ), (68 / 25 : ℝ) ^ n < x → (n : ℝ) < Real.log x := by
    intro x n hx
    have hexp_lt : Real.exp (n : ℝ) < x := calc
      Real.exp (n : ℝ) = Real.exp ((n : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ n := Real.exp_natCast_mul _ _
      _ ≤ (68 / 25 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) he_lt.le n
      _ < x := hx
    exact (Real.log_exp (n : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_lt)
  have hrec := bc10e_explicit_crossover_receipts.2
  refine ⟨fun Q hQ => ?_, ?_⟩
  · have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hlog_gt2 : (2 : ℝ) < Real.log (4 * (Q : ℝ)) := by
      have hexp2 : Real.exp 2 < 4 * (Q : ℝ) := calc
        Real.exp 2 = Real.exp ((2 : ℕ) * (1 : ℝ)) := by simp
        _ = (Real.exp 1) ^ 2 := Real.exp_natCast_mul _ _
        _ ≤ (68 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) he_lt.le 2
        _ < 8 := by norm_num
        _ ≤ 4 * (Q : ℝ) := by linarith
      exact (Real.log_exp (2 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp2)
    have hlog_pos : 0 < Real.log (4 * (Q : ℝ)) := by linarith
    have hcap78 : (78 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) < dhContractBC10e.δ_abs := by
      rw [show dhContractBC10e.δ_abs = (1 / 120 : ℝ) from rfl]
      rw [show (78 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
        (78 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring, div_lt_iff₀ hlog_pos]
      linarith
    have hcap260 : (260 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) < dhContractBC10e.δ_abs := by
      rw [show dhContractBC10e.δ_abs = (1 / 120 : ℝ) from rfl]
      rw [show (260 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
        (260 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring, div_lt_iff₀ hlog_pos]
      linarith
    have hdiv78 : (78 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        (dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ((10 : ℝ) ^ (-35 : ℤ)))) /
          Real.log (4 * (Q : ℝ)) := by
      rw [show (78 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
        ((78 : ℝ) * (1 / 18732 : ℝ)) / Real.log (4 * (Q : ℝ)) by ring]
      exact div_lt_div_of_pos_right hrec.1 hlog_pos
    have hdiv260 : (260 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) <
        (dhContractBC10e.c₁ * Real.log (dhContractBC10e.c₂ / ((10 : ℝ) ^ (-50 : ℤ)))) /
          Real.log (4 * (Q : ℝ)) := by
      rw [show (260 : ℝ) * (1 / (18732 * Real.log (4 * (Q : ℝ)))) =
        ((260 : ℝ) * (1 / 18732 : ℝ)) / Real.log (4 * (Q : ℝ)) by ring]
      exact div_lt_div_of_pos_right hrec.2 hlog_pos
    exact ⟨lt_min hcap78 hdiv78, lt_min hcap260 hdiv260⟩
  · have hl5 : (5 : ℝ) < Real.log (dhContractHadamardBench.c₂ / ((10 : ℝ) ^ (-20 : ℤ))) :=
      hlog_ge_pow _ 5 (by dsimp only [dhContractHadamardBench]; norm_num)
    have hsat_of : ∀ (Q : ℝ), 4 * Q ≤ 652 → 0 < 4 * Q → 1 < 4 * Q →
        dhWidth dhContractHadamardBench ((10 : ℝ) ^ (-20 : ℤ)) Q = 1 / 120 := by
      intro Q hQ_le h4Q_pos h4Q_gt1
      have hlog_lt7 : Real.log (4 * Q) < 7 := by
        have hlt_exp : 4 * Q < Real.exp 7 := calc
          4 * Q ≤ 652 := hQ_le
          _ < (27 / 10 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he_gt.le 7
          _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul _ _).symm
          _ = Real.exp 7 := by norm_num
        exact (Real.log_lt_log h4Q_pos hlt_exp).trans_eq (Real.log_exp 7)
      have hlog4Q_pos : 0 < Real.log (4 * Q) := Real.log_pos h4Q_gt1
      dsimp only [dhWidth, dhContractHadamardBench] at hl5 ⊢
      refine min_eq_left ?_
      rw [le_div_iff₀ hlog4Q_pos]
      calc (1 / 120 : ℝ) * Real.log (4 * Q) ≤ (1 / 120 : ℝ) * 7 := by gcongr
        _ ≤ (1 / 71 : ℝ) * 5 := by norm_num
        _ ≤ (1 / 71 : ℝ) * Real.log (355 / 10 ^ 15 / ((10 : ℝ) ^ (-20 : ℤ))) := by gcongr
    exact ⟨hsat_of 2 (by norm_num) (by norm_num) (by norm_num),
      hsat_of 163 (by norm_num) (by norm_num) (by norm_num)⟩

-- ============================================================================
-- SECTION 4: `RH-GUARD-23b..e` FORMAL GUARDRAILS
-- ============================================================================

/-- **`RH-GUARD-23b` (Unshifted Pólya–Convex Critical-Strip Positivity vs. Hadamard Floor):**
    (1) The unshifted Pólya tent `g(t) = 1 - t / L₀` on `[0, L₀]` (`g(0) = 1 > 0`) satisfies
        `Re ∫₀^{L₀} (1 - t / L₀) e^{(-α + i ω) t} dt = ∫₀^{L₀} (1 - t / L₀) e^{-α t} cos(ω t) dt ≥ 0`
        unconditionally across the entire half-plane `α ≥ 0, ω ∈ ℝ`, allowing all non-Siegel zeros
        to be dropped from positivity bounds.
    (2) Nevertheless, at `ω = 0`, `G(-a) ≤ min L₀ (1 / a)` while the `g(0) = 1` small-`n` /
        conductor spike contributes an irreducible `O(g(0) log Q)` boundary floor: even if
        `L₀ ≥ 2 / a` (`G(-a) ≥ 1 / (4 * a)`), a Hadamard inequality `G(-a) ≤ (1 - β₁) L₀^2 / 6 + C log Q`
        cannot cancel the `C log Q` spike as `β₁ → 1⁻`, capping `1 - β` at `1 / (4 * C * log Q)`. -/
public theorem rh_guard_23b_unshifted_polya_hadamard_floor {L₀ α : ℝ} (hL₀ : 0 < L₀) (hα : 0 ≤ α) :
    (∀ ω : ℝ, 0 ≤ ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-α * t) * Real.cos (ω * t)) ∧
    (∀ a : ℝ, 0 < a → 2 / a ≤ L₀ →
      1 / (4 * a) ≤ ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) ∧
      ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) ≤ 1 / a) := by
  refine ⟨fun ω => ?_, fun a ha hL_ge => ?_⟩
  · by_cases hω : ω = 0
    · subst hω
      refine intervalIntegral.integral_nonneg hL₀.le fun t ht => ?_
      rw [zero_mul, Real.cos_zero, mul_one]
      have h1mt : 0 ≤ 1 - t / L₀ := sub_nonneg.mpr ((div_le_one hL₀).mpr ht.2)
      exact mul_nonneg h1mt (Real.exp_pos _).le
    · let f : ℝ → ℝ := fun t => (1 - t / L₀) * Real.exp (-α * t)
      let f' : ℝ → ℝ := fun t => (-1 / L₀ - α * (1 - t / L₀)) * Real.exp (-α * t)
      let f'' : ℝ → ℝ := fun t => (α ^ 2 * (1 - t / L₀) + 2 * α / L₀) * Real.exp (-α * t)
      let F : ℝ → ℝ := fun t => f' t * ((1 - Real.cos (ω * t)) / ω ^ 2) - f t * (Real.sin (ω * t) / ω)
      have hf_d : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
        have h1 : HasDerivAt (fun x => 1 - x / L₀) (-1 / L₀) t :=
          (((hasDerivAt_id' t).div_const L₀).const_sub 1).congr_deriv (by ring)
        have h2 : HasDerivAt (fun x => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t :=
          (((hasDerivAt_id' t).const_mul (-α)).exp).congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by dsimp only [f']; ring)
      have hf'_d : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t => by
        have h1 : HasDerivAt (fun x => -1 / L₀ - α * (1 - x / L₀)) (α / L₀) t :=
          ((((((hasDerivAt_id' t).div_const L₀).const_sub 1).const_mul α).const_sub (-1 / L₀))).congr_deriv
            (by ring)
        have h2 : HasDerivAt (fun x => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t :=
          (((hasDerivAt_id' t).const_mul (-α)).exp).congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by dsimp only [f'']; ring)
      have hF_d : ∀ t : ℝ, HasDerivAt F
          (f'' t * ((1 - Real.cos (ω * t)) / ω ^ 2) - f t * Real.cos (ω * t)) t := fun t => by
        have hcos1 : HasDerivAt (fun x => (1 - Real.cos (ω * x)) / ω ^ 2) (Real.sin (ω * t) / ω) t := by
          have hc : HasDerivAt (fun x => Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
            (((hasDerivAt_id' t).const_mul ω).cos).congr_deriv (by ring)
          exact ((hc.const_sub 1).div_const (ω ^ 2)).congr_deriv (by field_simp [hω])
        have hsin1 : HasDerivAt (fun x => Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := by
          have hs : HasDerivAt (fun x => Real.sin (ω * x)) (Real.cos (ω * t) * ω) t :=
            (((hasDerivAt_id' t).const_mul ω).sin).congr_deriv (by ring)
          exact (hs.div_const ω).congr_deriv (by field_simp [hω])
        exact ((hf'_d t).mul hcos1).sub ((hf_d t).mul hsin1) |>.congr_deriv (by ring)
      have hcont_exp : Continuous (fun t => Real.exp (-α * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hcont_cos : Continuous (fun t => (1 - Real.cos (ω * t)) / ω ^ 2) :=
        (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _
      have hcont1 : Continuous (fun t => f'' t * ((1 - Real.cos (ω * t)) / ω ^ 2)) :=
        (((continuous_const.mul (continuous_const.sub (continuous_id.div_const _))).add continuous_const).mul
          hcont_exp).mul hcont_cos
      have hcont2 : Continuous (fun t => f t * Real.cos (ω * t)) :=
        ((continuous_const.sub (continuous_id.div_const _)).mul hcont_exp).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hF_d t) ((hcont1.sub hcont2).intervalIntegrable 0 L₀)
      have hF0 : F 0 = 0 := by simp [F]
      have hfL : f L₀ = 0 := by simp [f, div_self hL₀.ne']
      have hf'L : f' L₀ = -(1 / L₀) * Real.exp (-α * L₀) := by
        dsimp only [f']; rw [div_self hL₀.ne']; ring
      have hFL_le : F L₀ ≤ 0 := by
        dsimp only [F]; rw [hfL, zero_mul, sub_zero, hf'L]
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 L₀) (hcont2.intervalIntegrable 0 L₀),
        hF0, sub_zero] at hftc
      have hI1_nn : 0 ≤ ∫ t in (0 : ℝ)..L₀, f'' t * ((1 - Real.cos (ω * t)) / ω ^ 2) := by
        refine intervalIntegral.integral_nonneg hL₀.le fun t ht => ?_
        have h1mt : 0 ≤ 1 - t / L₀ := sub_nonneg.mpr ((div_le_one hL₀).mpr ht.2)
        have hf''_nn : 0 ≤ f'' t := by
          dsimp only [f'']; exact mul_nonneg (by positivity) (Real.exp_pos _).le
        exact mul_nonneg hf''_nn (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))
      have heq_f : (∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-α * t) * Real.cos (ω * t)) =
          ∫ t in (0 : ℝ)..L₀, f t * Real.cos (ω * t) := rfl
      rw [heq_f]; linarith
  · have hhalf_le : 1 / a ≤ L₀ := by
      have h12 : 1 / a ≤ 2 / a := div_le_div_of_nonneg_right (by norm_num) ha.le
      linarith
    have hcont_exp : Continuous (fun t => Real.exp (-a * t)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hcont_g : Continuous (fun t => (1 - t / L₀) * Real.exp (-a * t)) :=
      (continuous_const.sub (continuous_id.div_const _)).mul hcont_exp
    have h_ftc : ∀ x : ℝ, (∫ t in (0 : ℝ)..x, Real.exp (-a * t)) = (1 - Real.exp (-a * x)) / a := fun x => by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun y => -Real.exp (-a * y) / a) (Real.exp (-a * t)) t := fun t => by
        have hd : HasDerivAt (fun y => Real.exp (-a * y)) (Real.exp (-a * t) * (-a)) t :=
          (((hasDerivAt_id' t).const_mul (-a)).exp).congr_deriv (by ring)
        exact (hd.neg.div_const a).congr_deriv (by field_simp [ha.ne'])
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont_exp.intervalIntegrable 0 x)
      rw [h]; simp only [mul_zero, Real.exp_zero]; ring
    have h_ub : ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) ≤ 1 / a := by
      have hle_exp : ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) ≤ ∫ t in (0 : ℝ)..L₀, Real.exp (-a * t) := by
        refine intervalIntegral.integral_mono_on hL₀.le (hcont_g.intervalIntegrable 0 L₀)
          (hcont_exp.intervalIntegrable 0 L₀) fun t ht => ?_
        have hle1 : 1 - t / L₀ ≤ 1 := by linarith [div_nonneg ht.1 hL₀.le]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hle1
      rw [h_ftc L₀] at hle_exp
      calc ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) ≤ (1 - Real.exp (-a * L₀)) / a := hle_exp
        _ ≤ 1 / a := div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * L₀)]) ha.le
    have h_lb : 1 / (4 * a) ≤ ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) := by
      have ha1_pos : (0 : ℝ) ≤ 1 / a := by positivity
      have hsplit : (∫ t in (0 : ℝ)..1 / a, (1 - t / L₀) * Real.exp (-a * t)) +
          (∫ t in 1 / a..L₀, (1 - t / L₀) * Real.exp (-a * t)) =
          ∫ t in (0 : ℝ)..L₀, (1 - t / L₀) * Real.exp (-a * t) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont_g.intervalIntegrable 0 (1 / a)) (hcont_g.intervalIntegrable (1 / a) L₀)
      have htail_nn : 0 ≤ ∫ t in 1 / a..L₀, (1 - t / L₀) * Real.exp (-a * t) := by
        refine intervalIntegral.integral_nonneg hhalf_le fun t ht => ?_
        have h1mt : 0 ≤ 1 - t / L₀ := sub_nonneg.mpr ((div_le_one hL₀).mpr ht.2)
        exact mul_nonneg h1mt (Real.exp_pos _).le
      have hfront_ge : ∫ t in (0 : ℝ)..(1 / a), (1 / 2 : ℝ) * Real.exp (-a * t) ≤
          ∫ t in (0 : ℝ)..(1 / a), (1 - t / L₀) * Real.exp (-a * t) := by
        refine intervalIntegral.integral_mono_on ha1_pos
          (((continuous_const (y := (1 / 2 : ℝ))).mul hcont_exp).intervalIntegrable 0 (1 / a))
          (hcont_g.intervalIntegrable 0 (1 / a)) fun t ht => ?_
        have ht_le : t / L₀ ≤ 1 / 2 := by
          rw [div_le_iff₀ hL₀]
          calc t ≤ 1 / a := ht.2
            _ = (1 / 2 : ℝ) * (2 / a) := by ring
            _ ≤ (1 / 2 : ℝ) * L₀ := by gcongr
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have h_ftc1 : (∫ t in (0 : ℝ)..(1 / a), (1 / 2 : ℝ) * Real.exp (-a * t)) =
          (1 / 2 : ℝ) * ((1 - Real.exp (-1)) / a) := by
        rw [intervalIntegral.integral_const_mul, h_ftc (1 / a)]
        have ha_inv : -a * (1 / a) = -1 := by field_simp [ha.ne']
        rw [ha_inv]
      have hexp_1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
        calc Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2_lt_e.le
          _ = 1 / 2 := by norm_num
      have h14_le : 1 / (4 * a) ≤ (1 / 2 : ℝ) * ((1 - Real.exp (-1)) / a) := by
        rw [show (1 / (4 * a) : ℝ) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) / a) by ring]
        gcongr; linarith
      linarith
    exact ⟨h_lb, h_ub⟩

/-- **`RH-GUARD-23c` (Shifted Fejér Phase-Flip Obstruction):**
    Although shifted Fejér kernels `G(z) = e^{z L_c} (sinh(z B / 2) / (z B / 2))^2` eliminate
    the `g(0)` Hadamard floor, `Re G(-α + i ω)` flips strictly negative for complex zeros near
    `ω ~ π / L_c`: explicitly, at `B = 1, L_c = 2, z = -1/2 + i π/2`, `(e^{2z} * (sinh(z/2) / (z/2))^2).re < 0`
    (Phase 1 exact probe: `-0.30249666`). Thus shifted pointwise kernels cannot drop complex zeros
    unconditionally; closing Deuring–Heilbronn unconditionally requires a Linnik–Turán power-sum family. -/
public theorem rh_guard_23c_shifted_fejer_phase_flip :
    let z : ℂ := (-1 / 2 : ℝ) + Complex.I * (Real.pi / 2)
    (Complex.exp (z * 2) * (Complex.sinh (z / 2) / (z / 2)) ^ 2).re < 0 := by
  intro z
  set w : ℂ := z / 2
  have hw_eq : w = (-(1 / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) := by
    dsimp only [w, z]; apply Complex.ext <;> simp <;> ring
  have hexp2z : Complex.exp (z * 2) = ((-Real.exp (-1) : ℝ) : ℂ) := by
    have hz2 : z * 2 = (-1 : ℂ) + Complex.I * Real.pi := by
      dsimp only [z]; apply Complex.ext <;> simp
    rw [hz2, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_mul_I,
      Complex.cos_pi, Complex.sin_pi, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    push_cast; ring
  have hsinh_w : Complex.sinh w =
      (((Real.cos (Real.pi / 4) : ℝ) : ℂ) *
        ((-(Real.sinh (1 / 4)) : ℝ) + Complex.I * (Real.cosh (1 / 4) : ℝ))) := by
    rw [hw_eq, Complex.sinh_add, mul_comm Complex.I ((Real.pi / 4 : ℝ) : ℂ),
      Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.sin_pi_div_four, Real.cos_pi_div_four,
      ← Complex.ofReal_neg, ← Complex.ofReal_sinh, Real.sinh_neg,
      ← Complex.ofReal_cosh, Real.cosh_neg]
    push_cast; ring
  set r : ℝ := Real.sinh (1 / 4)
  set c : ℝ := Real.cosh (1 / 4)
  have hc_pos : 0 < c := Real.cosh_pos _
  have hr_pos : 0 < r := Real.sinh_pos_iff.mpr (by norm_num)
  have hcsq_sub : c ^ 2 - r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  set K : ℝ := (4 * Real.cos (Real.pi / 4)) / (1 + Real.pi ^ 2)
  have hK_pos : 0 < K := by
    have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    positivity
  have hden_ne : (-(1 : ℂ) + Complex.I * (Real.pi : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hu_eq : Complex.sinh w / w =
      (K : ℂ) * (((r + Real.pi * c : ℝ) : ℂ) + Complex.I * ((Real.pi * r - c : ℝ) : ℂ)) := by
    rw [hsinh_w]
    have hw_f : w = ((1 / 4 : ℝ) : ℂ) * (-(1 : ℂ) + Complex.I * (Real.pi : ℂ)) := by
      rw [hw_eq]; push_cast; ring
    rw [hw_f]
    have hnorm_pos : (1 + Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    apply (div_eq_iff (mul_ne_zero (by norm_num) hden_ne)).mpr
    have h_alg : ((K : ℂ) * (((r + Real.pi * c : ℝ) : ℂ) + Complex.I * ((Real.pi * r - c : ℝ) : ℂ))) *
        (((1 / 4 : ℝ) : ℂ) * (-(1 : ℂ) + Complex.I * (Real.pi : ℂ))) =
        ((Real.cos (Real.pi / 4) : ℂ) * (((-r : ℝ) : ℂ) + Complex.I * (c : ℂ))) := by
      dsimp only [K]
      apply Complex.ext <;>
        (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
          mul_zero, zero_mul, sub_zero, add_zero, zero_add];
          field_simp [hnorm_pos]; ring)
    exact h_alg.symm
  have hre_sq_pos : 0 < ((Complex.sinh w / w) ^ 2).re := by
    rw [hu_eq, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hsq_re : ((((r + Real.pi * c : ℝ) : ℂ) + Complex.I * ((Real.pi * r - c : ℝ) : ℂ)) ^ 2).re =
        (r + Real.pi * c) ^ 2 - (Real.pi * r - c) ^ 2 := by
      simp [pow_two]
    rw [hsq_re]
    have hdiff : (r + Real.pi * c) ^ 2 - (Real.pi * r - c) ^ 2 =
        (Real.pi ^ 2 - 1) * (c ^ 2 - r ^ 2) + 4 * Real.pi * r * c := by ring
    have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have hpos2 : 0 < (Real.pi ^ 2 - 1) * (c ^ 2 - r ^ 2) + 4 * Real.pi * r * c := by
      rw [hcsq_sub]
      have hpi2 : 0 < Real.pi ^ 2 - 1 := by nlinarith
      linarith [hpi2, mul_pos (mul_pos (by positivity : 0 < 4 * Real.pi) hr_pos) hc_pos]
    exact mul_pos (sq_pos_of_pos hK_pos) (hdiff ▸ hpos2)
  rw [hexp2z, Complex.re_ofReal_mul]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hre_sq_pos

/-- **`RH-GUARD-23d` (Finite-`Q` Crossover & `#085` Strip-Saturation Ceiling):**
    (1) Below the asymptotic crossover `C.c₂ * Real.exp (-(1 / 766) / C.c₁) ≤ ε`, Page's
        `1 / (383 * Real.log (Q ^ 2))` strictly beats `dhWidth C ε Q` across all `Q ≥ 2`;
        below `C.c₂ * Real.exp (-(1 / 18732) / C.c₁) ≤ ε`, `#085` `1 / (18732 * Real.log (4 * Q))`
        beats `dhWidth C ε Q`.
    (2) Across ALL `Q ≥ 2` and ALL `ε > 0`, `dhWidth C ε Q ≤ C.δ_abs` caps the South-Pole disk
        at `δ_abs = 1 / 120` (for both `dhContractBC10e` and `dhContractHadamardBench`). -/
public theorem rh_guard_23d_finite_Q_crossover_and_saturation
    (C : DeuringHeilbronnStripContract) {Q : ℕ} (hQ : 2 ≤ Q) {ε : ℝ} (hε_pos : 0 < ε) :
    (C.c₂ * Real.exp (-(1 / 766 : ℝ) / C.c₁) ≤ ε →
      dhWidth C ε Q ≤ (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2)) ∧
    (C.c₂ * Real.exp (-(1 / 18732 : ℝ) / C.c₁) ≤ ε →
      dhWidth C ε Q ≤ 1 / (18732 * Real.log (4 * (Q : ℝ)))) ∧
    (dhWidth dhContractBC10e ε Q ≤ 1 / 120 ∧
     dhWidth dhContractHadamardBench ε Q ≤ 1 / 120) := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (4 * (Q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hle_exp : ∀ (A : ℝ), C.c₂ * Real.exp (-A / C.c₁) ≤ ε →
      C.c₁ * Real.log (C.c₂ / ε) ≤ A := by
    intro A hge
    have hc2_div : C.c₂ / ε ≤ Real.exp (A / C.c₁) := by
      rw [div_le_iff₀ hε_pos]
      calc C.c₂ = (C.c₂ * Real.exp (-A / C.c₁)) * Real.exp (A / C.c₁) := by
            rw [mul_assoc, ← Real.exp_add, show -A / C.c₁ + A / C.c₁ = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ ε * Real.exp (A / C.c₁) := mul_le_mul_of_nonneg_right hge (Real.exp_pos _).le
        _ = Real.exp (A / C.c₁) * ε := mul_comm _ _
    have hlog_le : Real.log (C.c₂ / ε) ≤ A / C.c₁ :=
      (Real.log_le_log (div_pos C.hc₂_pos hε_pos) hc2_div).trans_eq (Real.log_exp _)
    exact (le_div_iff₀' C.hc₁_pos).mp hlog_le
  refine ⟨fun h766 => ?_, fun h18732 => ?_, ?_⟩
  · have hA := hle_exp (1 / 766) h766
    refine (min_le_right _ _).trans ?_
    have hQ2_eq : Real.log ((Q : ℝ) ^ 2) = 2 * Real.log (Q : ℝ) := by rw [Real.log_pow]; ring
    rw [hQ2_eq]
    calc (C.c₁ * Real.log (C.c₂ / ε)) / Real.log (4 * (Q : ℝ))
        ≤ (1 / 766 : ℝ) / Real.log (4 * (Q : ℝ)) := div_le_div_of_nonneg_right hA hlog4Q_pos.le
      _ ≤ (1 / 766 : ℝ) / Real.log (Q : ℝ) := div_le_div_of_nonneg_left (by norm_num) hlogQ_pos hlogQ_le
      _ = (1 / 383 : ℝ) / (2 * Real.log (Q : ℝ)) := by ring
  · have hA := hle_exp (1 / 18732) h18732
    refine (min_le_right _ _).trans ?_
    rw [show (1 : ℝ) / (18732 * Real.log (4 * (Q : ℝ))) = (1 / 18732 : ℝ) / Real.log (4 * (Q : ℝ)) by ring]
    exact div_le_div_of_nonneg_right hA hlog4Q_pos.le
  · exact ⟨min_le_left _ _, min_le_left _ _⟩

/-- **`RH-GUARD-23e` (Rotation Isolation on the `F₁` Branch of `dirichlet_coupled_iteratedDeriv_nonneg`):**
    In the coupled kernel `(1 + χ₁(n)) * (1 + e^{-i θ} χ₂(n) n^{-i γ})`, varying the Linnik–Turán
    phase `θ ↦ θ + π` reverses the sign of `e^{-i θ} * (A₂ + A₁₂)` completely while leaving the
    `(ζ + χ₁)` term `A_ζ + A₁` at `s₁ = 1 + δ` strictly invariant — confirming why an auxiliary
    non-`β₁` zero of `χ₁` inside `F₁` cannot be cancelled via `θ` alone and must be separated first. -/
public theorem rh_guard_23e_coupled_f1_continuous_rotation_obstruction
    (Aζ A₁ A₂ A₁₂ : ℂ) (θ : ℝ) :
    let F := fun t : ℝ => Aζ + A₁ + Complex.exp (-Complex.I * (t : ℂ)) * (A₂ + A₁₂)
    Complex.exp (-Complex.I * ((θ + Real.pi : ℝ) : ℂ)) * (A₂ + A₁₂) =
      -(Complex.exp (-Complex.I * (θ : ℂ)) * (A₂ + A₁₂)) ∧
    F (θ + Real.pi) + F θ = 2 * (Aζ + A₁) := by
  intro F
  have hexp_pi : Complex.exp (-Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (θ : ℂ)) := by
    have hadd : -Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
        (-Complex.I * (θ : ℂ)) + (Real.pi : ℂ) * (-Complex.I) := by push_cast; ring
    rw [hadd, Complex.exp_add]
    have hneg_pi : Complex.exp ((Real.pi : ℂ) * (-Complex.I)) = -1 := by
      have h1 : ((Real.pi : ℂ) * (-Complex.I)) = (-(Real.pi : ℂ)) * Complex.I := by ring
      rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi, Complex.sin_pi]
      simp
    rw [hneg_pi]; ring
  refine ⟨by rw [hexp_pi, neg_mul], ?_⟩
  dsimp only [F]
  rw [hexp_pi]
  ring

#print axioms canonical_inert_extinction_d3_d4_d163
#print axioms rh_guard_23a_damped_weight_trap
#print axioms smoothed_kernel_deuring_heilbronn_repels_past_page
#print axioms bc10e_explicit_crossover_receipts
#print axioms generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero
#print axioms south_pole_half_disk_imag_bound
#print axioms deuring_heilbronn_hemisphere_widening_of_strip
#print axioms deuring_heilbronn_window_hemisphere_widening
#print axioms concrete_hemisphere_widening_receipts
#print axioms rh_guard_23b_unshifted_polya_hadamard_floor
#print axioms rh_guard_23c_shifted_fejer_phase_flip
#print axioms rh_guard_23d_finite_Q_crossover_and_saturation
#print axioms rh_guard_23e_coupled_f1_continuous_rotation_obstruction

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
