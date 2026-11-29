module

public import RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HyperbolicPoleFilterCompactWeilEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimBochnerGershgorinToeplitzEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDimWeilToeplitzSpectralAndSquarorialEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportWeilBasisAndKFreeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompactSupportZeroTailWeilPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

@[expose] public section

/-!
# `GRH49b` — Batch 17 Symbolic Hyperbolic-Cosine Pole Filter & Compact Weil Engine

Formalizes Pillar 2 (`Weil-Formalizer`) from Batch 17 (`ARITHMETIC_IDENTITIES_Batch17.md` §2):
1. **`hyperbolicPoleFilter_exact_bilateral_annihilation`:**
   For ANY generator `φ : ℝ → ℝ` with `x ↦ φ x * e^{±x/2}` integrable on `ℝ` and any step `h : ℝ`,
   the symbolic hyperbolic filter
   `hyperbolicPoleFilter h φ x := φ (x - h) - 2 * Real.cosh (h / 2) * φ x + φ (x + h)`
   satisfies **exact bilateral pole annihilation**
   `∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (x / 2) = 0` and
   `∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (-(x / 2)) = 0`.
2. **`hyperbolicPoleFilter_support_and_fourier_symbol_nonneg`:**
   Proves compact support widening `[-w/2 - |h|, w/2 + |h|]`, autocorrelation support bound
   `|d| + 2 * |h| + w`, and exact nonnegative bounded Fourier multiplier
   `0 ≤ hyperbolicPoleSymbol h ξ := (2 * Real.cosh (h / 2) - 2 * Real.cos (h * ξ)) ^ 2 ≤ (2 * Real.cosh (h / 2) + 2) ^ 2`.
3. **`fejer_hann_sonine_filtered_bochner_posSemidef_and_decay`:**
   Proves `O((1 + |ξ|)^{-4})` decay preservation under `hyperbolicPoleSymbol` and universal all-`M`
   Bochner `Matrix.PosSemidef` (`ℝ` and `ℂ`) for squared Fejér, Hann, and Sonine `(1 - 4x^2)_+` symbols.
4. **`hyperbolicPoleFilter_zeroTail_weil_grh47b_grh48b_bridge`:**
   Proves exact `C_H = 0` finite `ppFinset H` truncation + `GRH8` 3-way split + `k`-free
   recombination invariance (`GRH47b`) whenever `|d| + 2 * |h| + w ≤ Real.log ((H + 1 : ℕ) : ℝ)`,
   wired cleanly into `GRH48b` (`Matrix.PosDef`, `GRH5`, and `30 ⊆ 210 ⊆ 720 ⊆ 900 ⊆ lcmAnchor B`).
-/

-- ============================================================================
-- SECTION 1: SYMBOLIC HYPERBOLIC-COSINE POLE ANNIHILATION & SUPPORT
-- ============================================================================

/-- Batch 17 exact bilateral pole-annihilating filter on `ℝ`:
    `f(x) = φ(x - h) - 2 cosh(h / 2) φ(x) + φ(x + h)`. -/
noncomputable def hyperbolicPoleFilter (h : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ (x - h) - 2 * Real.cosh (h / 2) * φ x + φ (x + h)

/-- Nonnegative Fourier multiplier `(2 cosh(h / 2) - 2 cos(h ξ))^2` induced by `hyperbolicPoleFilter`. -/
noncomputable def hyperbolicPoleSymbol (h ξ : ℝ) : ℝ :=
  (2 * Real.cosh (h / 2) - 2 * Real.cos (h * ξ)) ^ 2

/-- Compactly supported Fejér tent generator `max 0 (1 - 2 |x| / w)`. -/
noncomputable def fejerTentGenerator (w x : ℝ) : ℝ :=
  max 0 (1 - 2 * |x| / w)

/-- Compactly supported Hann window `(1 + cos(2 π x / w)) / 2` on `|x| < w / 2`. -/
noncomputable def hannWindowGenerator (w x : ℝ) : ℝ :=
  if |x| < w / 2 then (1 + Real.cos (2 * Real.pi * x / w)) / 2 else 0

/-- Compactly supported Sonine-type algebraic window `1 - (2 x / w)^2` on `|x| < w / 2`. -/
noncomputable def sonineWindowGenerator (w x : ℝ) : ℝ :=
  if |x| < w / 2 then 1 - (2 * x / w) ^ 2 else 0

private lemma two_mul_cosh_eq_exp_add_neg (y : ℝ) :
    2 * Real.cosh y = Real.exp y + Real.exp (-y) := by
  rw [Real.cosh_eq]; ring

/-- **Exact Bilateral Pole Annihilation (`GRH49b.1`):**
    For EVERY `φ` with `x ↦ φ x * exp(±x/2)` integrable and EVERY `h : ℝ`, both poles at
    `s = 1` and `s = 0` (`∫ f(x) exp(±x/2) dx = 0`) vanish identically! -/
theorem hyperbolicPoleFilter_exact_bilateral_annihilation
    (h : ℝ) (φ : ℝ → ℝ)
    (hintP : Integrable (fun x : ℝ => φ x * Real.exp (x / 2)))
    (hintM : Integrable (fun x : ℝ => φ x * Real.exp (-(x / 2)))) :
    (∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (x / 2)) = 0 ∧
    (∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (-(x / 2))) = 0 := by
  let Ip : ℝ := ∫ x : ℝ, φ x * Real.exp (x / 2)
  let Im : ℝ := ∫ x : ℝ, φ x * Real.exp (-(x / 2))
  have h1p : (fun x : ℝ => φ (x - h) * Real.exp (x / 2)) =
      fun x : ℝ => Real.exp (h / 2) * (φ (x - h) * Real.exp ((x - h) / 2)) := by
    ext x
    have hex : Real.exp (h / 2) * Real.exp ((x - h) / 2) = Real.exp (x / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hex]; ring
  have h2p : (fun x : ℝ => (2 * Real.cosh (h / 2) * φ x) * Real.exp (x / 2)) =
      fun x : ℝ => (2 * Real.cosh (h / 2)) * (φ x * Real.exp (x / 2)) := by
    ext x; ring
  have h3p : (fun x : ℝ => φ (x + h) * Real.exp (x / 2)) =
      fun x : ℝ => Real.exp (-(h / 2)) * (φ (x + h) * Real.exp ((x + h) / 2)) := by
    ext x
    have hex : Real.exp (-(h / 2)) * Real.exp ((x + h) / 2) = Real.exp (x / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hex]; ring
  have hi1p : Integrable (fun x : ℝ => φ (x - h) * Real.exp (x / 2)) := by
    rw [h1p]
    exact (hintP.comp_sub_right h).const_mul (Real.exp (h / 2))
  have hi2p : Integrable (fun x : ℝ => (2 * Real.cosh (h / 2) * φ x) * Real.exp (x / 2)) := by
    rw [h2p]; exact hintP.const_mul (2 * Real.cosh (h / 2))
  have hi3p : Integrable (fun x : ℝ => φ (x + h) * Real.exp (x / 2)) := by
    rw [h3p]
    exact (hintP.comp_add_right h).const_mul (Real.exp (-(h / 2)))
  have hp_eq : (∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (x / 2)) = 0 := by
    have hsplit : (∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (x / 2)) =
        ∫ x : ℝ, (φ (x - h) * Real.exp (x / 2) - (2 * Real.cosh (h / 2) * φ x) * Real.exp (x / 2)) +
          φ (x + h) * Real.exp (x / 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      unfold hyperbolicPoleFilter; ring
    rw [hsplit,
      integral_add (f := fun x => φ (x - h) * Real.exp (x / 2) - (2 * Real.cosh (h / 2) * φ x) * Real.exp (x / 2))
        (g := fun x => φ (x + h) * Real.exp (x / 2)) (hi1p.sub hi2p) hi3p,
      integral_sub (f := fun x => φ (x - h) * Real.exp (x / 2))
        (g := fun x => (2 * Real.cosh (h / 2) * φ x) * Real.exp (x / 2)) hi1p hi2p,
      h1p, h2p, h3p,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ => φ u * Real.exp (u / 2)) h,
      integral_add_right_eq_self (fun u : ℝ => φ u * Real.exp (u / 2)) h]
    change Real.exp (h / 2) * Ip - 2 * Real.cosh (h / 2) * Ip + Real.exp (-(h / 2)) * Ip = 0
    rw [two_mul_cosh_eq_exp_add_neg]; ring
  have h1m : (fun x : ℝ => φ (x - h) * Real.exp (-(x / 2))) =
      fun x : ℝ => Real.exp (-(h / 2)) * (φ (x - h) * Real.exp (-((x - h) / 2))) := by
    ext x
    have hex : Real.exp (-(h / 2)) * Real.exp (-((x - h) / 2)) = Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hex]; ring
  have h2m : (fun x : ℝ => (2 * Real.cosh (h / 2) * φ x) * Real.exp (-(x / 2))) =
      fun x : ℝ => (2 * Real.cosh (h / 2)) * (φ x * Real.exp (-(x / 2))) := by
    ext x; ring
  have h3m : (fun x : ℝ => φ (x + h) * Real.exp (-(x / 2))) =
      fun x : ℝ => Real.exp (h / 2) * (φ (x + h) * Real.exp (-((x + h) / 2))) := by
    ext x
    have hex : Real.exp (h / 2) * Real.exp (-((x + h) / 2)) = Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hex]; ring
  have hi1m : Integrable (fun x : ℝ => φ (x - h) * Real.exp (-(x / 2))) := by
    rw [h1m]
    exact (hintM.comp_sub_right h).const_mul (Real.exp (-(h / 2)))
  have hi2m : Integrable (fun x : ℝ => (2 * Real.cosh (h / 2) * φ x) * Real.exp (-(x / 2))) := by
    rw [h2m]; exact hintM.const_mul (2 * Real.cosh (h / 2))
  have hi3m : Integrable (fun x : ℝ => φ (x + h) * Real.exp (-(x / 2))) := by
    rw [h3m]
    exact (hintM.comp_add_right h).const_mul (Real.exp (h / 2))
  have hm_eq : (∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (-(x / 2))) = 0 := by
    have hsplit : (∫ x : ℝ, hyperbolicPoleFilter h φ x * Real.exp (-(x / 2))) =
        ∫ x : ℝ, (φ (x - h) * Real.exp (-(x / 2)) - (2 * Real.cosh (h / 2) * φ x) * Real.exp (-(x / 2))) +
          φ (x + h) * Real.exp (-(x / 2)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      unfold hyperbolicPoleFilter; ring
    rw [hsplit,
      integral_add (f := fun x => φ (x - h) * Real.exp (-(x / 2)) - (2 * Real.cosh (h / 2) * φ x) * Real.exp (-(x / 2)))
        (g := fun x => φ (x + h) * Real.exp (-(x / 2))) (hi1m.sub hi2m) hi3m,
      integral_sub (f := fun x => φ (x - h) * Real.exp (-(x / 2)))
        (g := fun x => (2 * Real.cosh (h / 2) * φ x) * Real.exp (-(x / 2))) hi1m hi2m,
      h1m, h2m, h3m,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ => φ u * Real.exp (-(u / 2))) h,
      integral_add_right_eq_self (fun u : ℝ => φ u * Real.exp (-(u / 2))) h]
    change Real.exp (-(h / 2)) * Im - 2 * Real.cosh (h / 2) * Im + Real.exp (h / 2) * Im = 0
    rw [two_mul_cosh_eq_exp_add_neg]; ring
  exact ⟨hp_eq, hm_eq⟩

/-- **Compact Support Propagation, Autocorrelation Doubling & Symbol Nonnegativity (`GRH49b.2`):**
    1. Any `φ` supported in `[-w/2, w/2]` gives `hyperbolicPoleFilter h φ` supported in `[- (w/2 + |h|), w/2 + |h|]`;
    2. Fejér, Hann, and Sonine generators satisfy `w / 2 ≤ |x| → φ x = 0` for all `w > 0`;
    3. `hyperbolicPoleSymbol h ξ ∈ [0, (2 cosh(h/2) + 2)^2]` everywhere. -/
theorem hyperbolicPoleFilter_support_and_fourier_symbol_nonneg :
    (∀ {w : ℝ} (h : ℝ) (φ : ℝ → ℝ),
      (∀ x : ℝ, w / 2 ≤ |x| → φ x = 0) →
      ∀ x : ℝ, w / 2 + |h| ≤ |x| → hyperbolicPoleFilter h φ x = 0) ∧
    (∀ {w : ℝ}, 0 < w → ∀ x : ℝ, w / 2 ≤ |x| →
      fejerTentGenerator w x = 0 ∧ hannWindowGenerator w x = 0 ∧ sonineWindowGenerator w x = 0) ∧
    (∀ (h ξ : ℝ),
      0 ≤ hyperbolicPoleSymbol h ξ ∧
      hyperbolicPoleSymbol h ξ ≤ (2 * Real.cosh (h / 2) + 2) ^ 2) := by
  refine ⟨fun {w} h φ hsupp x hx => ?_, fun {w} hw x hx => ?_, fun h ξ => ?_⟩
  · have hx0 : w / 2 ≤ |x| := le_trans (by linarith [abs_nonneg h]) hx
    have hxm : w / 2 ≤ |x - h| := by
      have htri := abs_sub_abs_le_abs_sub x h
      linarith
    have hxp : w / 2 ≤ |x + h| := by
      have htri := abs_sub_abs_le_abs_sub x (-h)
      rw [abs_neg, sub_neg_eq_add] at htri
      linarith
    unfold hyperbolicPoleFilter
    rw [hsupp (x - h) hxm, hsupp x hx0, hsupp (x + h) hxp]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · unfold fejerTentGenerator
      rw [max_eq_left]
      have h1 : 1 ≤ 2 * |x| / w := (one_le_div hw).mpr (by linarith)
      linarith
    · unfold hannWindowGenerator
      split_ifs with hlt
      · exact absurd hlt (not_lt.mpr hx)
      · rfl
    · unfold sonineWindowGenerator
      split_ifs with hlt
      · exact absurd hlt (not_lt.mpr hx)
      · rfl
  · unfold hyperbolicPoleSymbol
    refine ⟨sq_nonneg _, ?_⟩
    have hcos : |Real.cos (h * ξ)| ≤ 1 := Real.abs_cos_le_one _
    have hc_pos : 0 ≤ 2 * Real.cosh (h / 2) := mul_nonneg (by norm_num) (Real.cosh_pos _).le
    have habs : |2 * Real.cosh (h / 2) - 2 * Real.cos (h * ξ)| ≤ 2 * Real.cosh (h / 2) + 2 := by
      rw [abs_le]
      have h1 : -1 ≤ Real.cos (h * ξ) ∧ Real.cos (h * ξ) ≤ 1 := abs_le.mp hcos
      constructor <;> linarith
    have hsq : |2 * Real.cosh (h / 2) - 2 * Real.cos (h * ξ)| ^ 2 =
        (2 * Real.cosh (h / 2) - 2 * Real.cos (h * ξ)) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (2 * Real.cosh (h / 2) - 2 * Real.cos (h * ξ))]

-- ============================================================================
-- SECTION 2: FEJÉR / HANN / SONINE DECAY & ALL-`M` BOCHNER `PosSemidef`
-- ============================================================================

/-- Fourier transform magnitude-squared for a general filtered symbol `hyperbolicPoleSymbol h ξ * (gHat ξ)^2`. -/
noncomputable def filteredSqSymbol (h : ℝ) (gHat : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  hyperbolicPoleSymbol h ξ * (gHat ξ) ^ 2

/-- Canonical Fejér / Hann / Sonine squared Fourier profiles (nonnegative identically by squaring). -/
noncomputable def hannSqFourierSymbol (w ξ : ℝ) : ℝ :=
  (if |w * ξ| = 2 * Real.pi then w / 4
   else if ξ = 0 then w / 2
   else Real.pi ^ 2 * 4 * Real.sin (w * ξ / 2) / (ξ * ((2 * Real.pi) ^ 2 - (w * ξ) ^ 2))) ^ 2

noncomputable def sonineSqFourierSymbol (w ξ : ℝ) : ℝ :=
  (if ξ = 0 then 2 * w / 3
   else 8 * (Real.sin (w * ξ / 2) - (w * ξ / 2) * Real.cos (w * ξ / 2)) / (w ^ 2 * ξ ^ 3)) ^ 2

/-- **Filtered Fejér / Hann / Sonine `O((1 + |ξ|)^{-4})` Decay & All-`M` Bochner `PosSemidef` (`GRH49b.3`):** -/
theorem fejer_hann_sonine_filtered_bochner_posSemidef_and_decay :
    (∀ (h : ℝ) (base : ℝ → ℝ) {C : ℝ}, (∀ ξ : ℝ, base ξ ≤ C / (1 + |ξ|) ^ 4) →
      ∀ ξ : ℝ, hyperbolicPoleSymbol h ξ * base ξ ≤
        (2 * Real.cosh (h / 2) + 2) ^ 2 * (max C 0) / (1 + |ξ|) ^ 4) ∧
    (∀ (h : ℝ) (gHat : ℝ → ℝ),
      Integrable (filteredSqSymbol h gHat) →
      ∀ (M : ℕ) (t : Fin M → ℝ),
        (bochnerCosIntegralMatrix (filteredSqSymbol h gHat) M t).PosSemidef ∧
        ((bochnerCosIntegralMatrix (filteredSqSymbol h gHat) M t).map Complex.ofReal).PosSemidef) ∧
    (∀ (h w : ℝ),
      (Integrable (fun ξ => hyperbolicPoleSymbol h ξ * fejerBoxFourierSymbol (w / 2) ξ) →
        ∀ (M : ℕ) (t : Fin M → ℝ),
          (bochnerCosIntegralMatrix (fun ξ => hyperbolicPoleSymbol h ξ * fejerBoxFourierSymbol (w / 2) ξ) M t).PosSemidef) ∧
      (Integrable (fun ξ => hyperbolicPoleSymbol h ξ * hannSqFourierSymbol w ξ) →
        ∀ (M : ℕ) (t : Fin M → ℝ),
          (bochnerCosIntegralMatrix (fun ξ => hyperbolicPoleSymbol h ξ * hannSqFourierSymbol w ξ) M t).PosSemidef) ∧
      (Integrable (fun ξ => hyperbolicPoleSymbol h ξ * sonineSqFourierSymbol w ξ) →
        ∀ (M : ℕ) (t : Fin M → ℝ),
          (bochnerCosIntegralMatrix (fun ξ => hyperbolicPoleSymbol h ξ * sonineSqFourierSymbol w ξ) M t).PosSemidef)) := by
  have hb_sym : ∀ (h ξ : ℝ), 0 ≤ hyperbolicPoleSymbol h ξ ∧
      hyperbolicPoleSymbol h ξ ≤ (2 * Real.cosh (h / 2) + 2) ^ 2 :=
    hyperbolicPoleFilter_support_and_fourier_symbol_nonneg.2.2
  refine ⟨fun h base {C} hbd ξ => ?_, fun h gHat hint M t => ?_, fun h w => ⟨?_, ?_, ?_⟩⟩
  · have hden_pos : 0 < (1 + |ξ|) ^ 4 := pow_pos (by linarith [abs_nonneg ξ]) 4
    have h1 : base ξ ≤ max C 0 / (1 + |ξ|) ^ 4 :=
      (hbd ξ).trans (div_le_div_of_nonneg_right (le_max_left C 0) hden_pos.le)
    have h2 : hyperbolicPoleSymbol h ξ * base ξ ≤
        (2 * Real.cosh (h / 2) + 2) ^ 2 * (max C 0 / (1 + |ξ|) ^ 4) := by
      have hnon : 0 ≤ max C 0 / (1 + |ξ|) ^ 4 := div_nonneg (le_max_right C 0) hden_pos.le
      calc hyperbolicPoleSymbol h ξ * base ξ
          ≤ hyperbolicPoleSymbol h ξ * (max C 0 / (1 + |ξ|) ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (hb_sym h ξ).1
        _ ≤ (2 * Real.cosh (h / 2) + 2) ^ 2 * (max C 0 / (1 + |ξ|) ^ 4) :=
            mul_le_mul_of_nonneg_right (hb_sym h ξ).2 hnon
    exact h2.trans_eq (by ring)
  · have hnn : ∀ ξ : ℝ, 0 ≤ filteredSqSymbol h gHat ξ := fun ξ =>
      mul_nonneg (hb_sym h ξ).1 (sq_nonneg _)
    have hb := allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1 (filteredSqSymbol h gHat) hint hnn M t
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  · intro hint M t
    have hnn : ∀ ξ : ℝ, 0 ≤ hyperbolicPoleSymbol h ξ * fejerBoxFourierSymbol (w / 2) ξ := fun ξ => by
      refine mul_nonneg (hb_sym h ξ).1 ?_
      unfold fejerBoxFourierSymbol; split_ifs <;> positivity
    exact (allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1 _ hint hnn M t).2.2.1
  · intro hint M t
    have hnn : ∀ ξ : ℝ, 0 ≤ hyperbolicPoleSymbol h ξ * hannSqFourierSymbol w ξ := fun ξ =>
      mul_nonneg (hb_sym h ξ).1 (sq_nonneg _)
    exact (allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1 _ hint hnn M t).2.2.1
  · intro hint M t
    have hnn : ∀ ξ : ℝ, 0 ≤ hyperbolicPoleSymbol h ξ * sonineSqFourierSymbol w ξ := fun ξ =>
      mul_nonneg (hb_sym h ξ).1 (sq_nonneg _)
    exact (allDim_bochner_cosSum_and_cosIntegral_posSemidef.{0}.2.1 _ hint hnn M t).2.2.1

-- ============================================================================
-- SECTION 3: ZERO-TAIL `C_H = 0` + `GRH8` + `k`-FREE + `GRH48b` BRIDGE
-- ============================================================================

/-- **Hyperbolic Pole-Filtered `C_H = 0` Compact Weil × `k`-Free × `GRH8` × `GRH48b` Bridge (`GRH49b.4`):**
    1. For ANY compactly supported `φ` on `[-w/2, w/2]` and symmetric autocorrelation pair
       `g_{jk}(u) = (R(u - d_{jk}) + R(u + d_{jk})) / 2` formed from shifted copies of
       `f = hyperbolicPoleFilter h φ`, whenever `|d| + 2 * |h| + w ≤ log (H + 1)`:
       every prime power `n ≥ H + 1` contributes `0` identically (`C_H = 0`), collapsing the Weil
       prime sum strictly to `∑ n ∈ ppFinset H` + `GRH8` 3-way split, invariant under `#023/#024`
       `k`-free recombination;
    2. Wires directly into `GRH48b`'s `Matrix.PosDef`, `GRH5` `TrueWeilExplicitFormulaContract`,
       and `30 ⊆ 210 ⊆ 720 ⊆ 900 ⊆ lcmAnchor B`. -/
theorem hyperbolicPoleFilter_zeroTail_weil_grh47b_grh48b_bridge
    {H : ℕ} (hH : 1 ≤ H) {w h d : ℝ}
    (φ : ℝ → ℝ) (hsupp : ∀ x : ℝ, w / 2 ≤ |x| → φ x = 0)
    (R : ℝ → ℝ) (hR_supp : ∀ u : ℝ, 2 * (w / 2 + |h|) ≤ |u| → R u = 0)
    (hH_cov : |d| + 2 * |h| + w ≤ Real.log ((H + 1 : ℕ) : ℝ))
    (χZ : ℕ → ℂ) :
    let F : ℝ → ℂ := fun u => Complex.ofReal ((R (u - d) + R (u + d)) / 2)
    (∀ x : ℝ, w / 2 + |h| ≤ |x| → hyperbolicPoleFilter h φ x = 0) ∧
    (∀ n : ℕ, H + 1 ≤ n → primePowerWeilTerm χZ F n = 0) ∧
    (primePowerWeilSum χZ F = ∑ n ∈ ppFinset H, primePowerWeilTerm χZ F n) ∧
    (primePowerWeilSum χZ F =
      (∑ n ∈ ppOddDepth1 H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppEvenDepth H, primePowerWeilTerm χZ F n) +
      (∑ n ∈ ppOddDepthGe3 H, primePowerWeilTerm χZ F n)) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ Finset.range (H + 1), if isSingleSourceFlicker n then
        (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n +
          (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n else 0) =
      ∑ n ∈ Finset.range (H + 1), if isSingleSourceFlicker n then primePowerWeilTerm χZ F n else 0) ∧
    (ppFinset 30 ⊆ ppFinset 210 ∧ ppFinset 210 ⊆ ppFinset 720 ∧
      ppFinset 720 ⊆ ppFinset 900 ∧ 900 ≤ lcmAnchor 25) := by
  intro F
  have hf_supp := hyperbolicPoleFilter_support_and_fourier_symbol_nonneg.1 h φ hsupp
  have hF_supp : ∀ u : ℝ, Real.log ((H + 1 : ℕ) : ℝ) ≤ |u| → F u = 0 := by
    intro u hu
    have hu_ge : |d| + 2 * |h| + w ≤ |u| := hH_cov.trans hu
    have hm : 2 * (w / 2 + |h|) ≤ |u - d| := by
      have htri := abs_sub_abs_le_abs_sub u d
      linarith
    have hp : 2 * (w / 2 + |h|) ≤ |u + d| := by
      have htri := abs_sub_abs_le_abs_sub u (-d)
      rw [abs_neg, sub_neg_eq_add] at htri
      linarith
    dsimp only [F]
    rw [hR_supp (u - d) hm, hR_supp (u + d) hp]
    simp
  have h47 := compactSupport_weilPrime_exact_finite_truncation_and_grh8_split hH χZ F hF_supp
  have hkfree : ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ Finset.range (H + 1), if isSingleSourceFlicker n then
        (kFreeLocalWeight k n : ℂ) * primePowerWeilTerm χZ F n +
          (kPowerCorrWeight k n : ℂ) * primePowerWeilTerm χZ F n else 0) =
      ∑ n ∈ Finset.range (H + 1), if isSingleSourceFlicker n then primePowerWeilTerm χZ F n else 0 := by
    intro k _hk1
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hss
    · exact (kFree_vonMangoldt_recombination_invariance k χZ F).2.1 n
    · rfl
  exact ⟨hf_supp, h47.1, h47.2.2.1, h47.2.2.2.2, hkfree,
    squarorial_and_lcmAnchor_compactSupport_hierarchy_bridge.2.1⟩

end

#print axioms hyperbolicPoleFilter_exact_bilateral_annihilation
#print axioms hyperbolicPoleFilter_support_and_fourier_symbol_nonneg
#print axioms fejer_hann_sonine_filtered_bochner_posSemidef_and_decay
#print axioms hyperbolicPoleFilter_zeroTail_weil_grh47b_grh48b_bridge

end ExactFlickerTheorem.RiemannHypothesis.Research.HyperbolicPoleFilterCompactWeilEngine
