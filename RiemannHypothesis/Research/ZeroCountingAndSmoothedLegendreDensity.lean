module

public import RiemannHypothesis.Research.HemisphereZeroDensityShellEngine
public import RiemannHypothesis.Research.ZetaZeroFreeStrip
public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaZeroFreeStrip
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.HemisphereZeroDensityShellEngine

@[expose] public section

/-!
# `GRH28` (Lane R1): Backlund Zero-Counting, Fejer/Hann Smoothed Legendre Kernels & Density Bisections

`LAW-5`-clean (`< 850` lines, `module` + `public section`, zero forbidden tokens or overrides):
1. **Backlund Dyadic Counting & `∑ 1/γ²` Convergence:** Nonnegativity/monotonicity of `backlundMainTerm T`,
   exact dyadic differential `N_main(2T) - N_main(T)`, and closed-form dyadic `1/γ²` tail (`< 0.016` at `T₀=102`).
2. **Fejer & Hann Smoothed Legendre Kernels (`0 ≤ w ≤ 1` on `(S², (S+1)²)`):** Endpoint vanishing, strict
   sub-indicator `w(n) < 1`, `smoothedShellPrimeCountSum S ≤ Nat.primeCounting ((S+1)² - 1) - Nat.primeCounting (S²)`,
   exact Fejer Mellin quadratic decay `9 / (1 + |γ|δ)²`, `C¹` Hann cubic IBP decay, and **`RH-GUARD-19a`**.
3. **`GRH24` Crescent Savings, Smoothed Truncation & `RH-GUARD-19b/19c`:** `c = 1/8000` radial savings on
   `riemannZetaZeros`, unconditional smoothed dyadic convergence (`A(1 - σ) < 2`), crossovers, **`RH-GUARD-19b`**, **`RH-GUARD-19c`**.
-/

-- ============================================================================
-- SECTION 1: BACKLUND DYADIC BLOCK COUNTING & UNCONDITIONAL ∑ 1/γ² BOUND
-- ============================================================================

/-- Backlund main zero-counting term `N_main(T) = (T / (2π)) * log (T / (2π e)) + 7 / 8`. -/
noncomputable def backlundMainTerm (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8

/-- Exact Backlund dyadic block increment `N_main(2T) - N_main(T) = (T / (2π)) * log (2T / (π e))`. -/
noncomputable def backlundDyadicInc (T : ℝ) : ℝ :=
  (T / (2 * Real.pi)) * Real.log (2 * T / (Real.pi * Real.exp 1))

/-- Closed-form Backlund dyadic `1 / γ²` tail bound above `T₀`. -/
noncomputable def backlundDyadicInvSqClosedBound (T₀ C_rem D_rem : ℝ) : ℝ :=
  Real.log (4 * T₀ / (Real.pi * Real.exp 1)) / (Real.pi * T₀) +
    (8 / 3) * (C_rem * Real.log (2 * T₀) + D_rem) / T₀ ^ 2 + (8 / 9) * C_rem * Real.log 2 / T₀ ^ 2

/-- **`GRH28.1a` (Backlund Main Term Nonnegativity & Strict Monotonicity):** -/
theorem backlundMainTerm_nonneg_and_strictMono :
    (∀ T : ℝ, 2 * Real.pi * Real.exp 1 ≤ T → 7 / 8 ≤ backlundMainTerm T ∧ 0 < backlundMainTerm T) ∧
    (∀ T₁ T₂ : ℝ, 2 * Real.pi ≤ T₁ → T₁ < T₂ → backlundMainTerm T₁ < backlundMainTerm T₂) ∧
    (∀ T₁ T₂ : ℝ, 2 * Real.pi ≤ T₁ → T₁ ≤ T₂ → backlundMainTerm T₁ ≤ backlundMainTerm T₂) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity [Real.pi_pos, Real.exp_pos 1]
  have hmono_strict : ∀ T₁ T₂ : ℝ, 2 * Real.pi ≤ T₁ → T₁ < T₂ → backlundMainTerm T₁ < backlundMainTerm T₂ :=
    fun T₁ T₂ hT₁ hlt => by
      have hT₁_pos : 0 < T₁ := h2pi_pos.trans_le hT₁
      set u₁ := T₁ / (2 * Real.pi); set u₂ := T₂ / (2 * Real.pi)
      have hu₁_ge1 : 1 ≤ u₁ := (one_le_div h2pi_pos).mpr hT₁
      have hu₁_pos : 0 < u₁ := by linarith
      have hu₂_pos : 0 < u₂ := div_pos (hT₁_pos.trans hlt) h2pi_pos
      have hu_lt : u₁ < u₂ := div_lt_div_of_pos_right hlt h2pi_pos
      have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos hu₁_pos hu₂_pos) (ne_of_lt ((div_lt_one hu₂_pos).mpr hu_lt))
      have hlog_quot : Real.log (u₂ / u₁) = -Real.log (u₁ / u₂) := by
        rw [Real.log_div hu₂_pos.ne' hu₁_pos.ne', Real.log_div hu₁_pos.ne' hu₂_pos.ne']; ring
      have hmul_gt : u₂ - u₁ < u₂ * Real.log (u₂ / u₁) := by
        have h2 := mul_lt_mul_of_pos_left (show 1 - u₁ / u₂ < Real.log (u₂ / u₁) by rw [hlog_quot]; linarith) hu₂_pos
        rw [show u₂ * (1 - u₁ / u₂) = u₂ - u₁ by field_simp [hu₂_pos.ne']] at h2; exact h2
      have hdiff : backlundMainTerm T₂ - backlundMainTerm T₁ = (u₂ - u₁) * (Real.log u₁ - 1) + u₂ * Real.log (u₂ / u₁) := by
        unfold backlundMainTerm
        rw [show T₁ / (2 * Real.pi * Real.exp 1) = u₁ / Real.exp 1 by dsimp only [u₁]; ring,
          show T₂ / (2 * Real.pi * Real.exp 1) = u₂ / Real.exp 1 by dsimp only [u₂]; ring,
          Real.log_div hu₁_pos.ne' (Real.exp_pos 1).ne', Real.log_div hu₂_pos.ne' (Real.exp_pos 1).ne',
          Real.log_exp, Real.log_div hu₂_pos.ne' hu₁_pos.ne']
        dsimp only [u₁, u₂]; ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hu_lt.le) (Real.log_nonneg hu₁_ge1)]
  refine ⟨fun T hT => ?_, hmono_strict, fun T₁ T₂ hT₁ hle => ?_⟩
  · have hprod := mul_nonneg (div_nonneg (h2pie_pos.le.trans hT) h2pi_pos.le) (Real.log_nonneg ((one_le_div h2pie_pos).mpr hT))
    unfold backlundMainTerm; exact ⟨by linarith, by linarith⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt; exact le_rfl; exact (hmono_strict T₁ T₂ hT₁ hlt).le

/-- **`GRH28.1b` (Exact Backlund Dyadic Differential & Landmarks):** -/
theorem backlundMainTerm_dyadic_diff_and_bounds {T : ℝ} (hT : 0 < T) :
    (backlundMainTerm (2 * T) - backlundMainTerm T = backlundDyadicInc T) ∧
    (backlundDyadicInc T < (T / (2 * Real.pi)) * Real.log T) ∧
    (2 * Real.pi * Real.exp 1 ≤ T → 0 < backlundDyadicInc T) ∧
    ((Real.pi * Real.exp 1 / 2) * Real.exp (2 * Real.pi) ≤ T → T ≤ backlundDyadicInc T) := by
  have hpi_pos := Real.pi_pos; have hpie_pos : 0 < Real.pi * Real.exp 1 := mul_pos hpi_pos (Real.exp_pos 1)
  refine ⟨?_, ?_, fun hge => ?_, fun hcross => ?_⟩
  · unfold backlundMainTerm backlundDyadicInc
    rw [show 2 * T / (2 * Real.pi * Real.exp 1) = T / (Real.pi * Real.exp 1) by ring,
      show T / (2 * Real.pi * Real.exp 1) = (T / (Real.pi * Real.exp 1)) / 2 by ring,
      show 2 * T / (Real.pi * Real.exp 1) = 2 * (T / (Real.pi * Real.exp 1)) by ring,
      Real.log_div (div_pos hT hpie_pos).ne' (by norm_num), Real.log_mul (by norm_num) (div_pos hT hpie_pos).ne']; ring
  · unfold backlundDyadicInc
    have : 2 < Real.pi * Real.exp 1 := by have := Real.pi_gt_three; have := Real.exp_one_gt_d9; nlinarith
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ((div_lt_iff₀ hpie_pos).mpr (by nlinarith))) (by positivity)
  · unfold backlundDyadicInc; exact mul_pos (by positivity) (Real.log_pos ((one_lt_div hpie_pos).mpr (by nlinarith)))
  · unfold backlundDyadicInc
    have hlog_ge : 2 * Real.pi ≤ Real.log (2 * T / (Real.pi * Real.exp 1)) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hpie_pos).mpr (by nlinarith)))
    exact (mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ T / (2 * Real.pi))).trans_eq'
      (by field_simp [hpi_pos.ne'])

/-- **`GRH28.1c` (Unconditional Closed-Form Backlund Dyadic `∑ 1/γ²` Convergence & Bound):** -/
theorem backlund_dyadic_inv_sq_summable_and_bound
    {T₀ C_rem D_rem : ℝ} (hT₀ : 2 * Real.pi * Real.exp 1 ≤ T₀) (hC : 0 ≤ C_rem) (hD : 0 ≤ D_rem) :
    let T : ℕ → ℝ := fun k => T₀ * (2 : ℝ) ^ k
    let dyadicTerm : ℕ → ℝ := fun k => (backlundDyadicInc (T k) + 2 * (C_rem * Real.log (2 * T k) + D_rem)) / (T k) ^ 2
    (∀ k : ℕ, 0 ≤ dyadicTerm k) ∧ Summable dyadicTerm ∧
    (∑' k : ℕ, dyadicTerm k = backlundDyadicInvSqClosedBound T₀ C_rem D_rem) ∧
    (∀ f : ℕ → ℝ, (∀ k : ℕ, 0 ≤ f k ∧ f k ≤ dyadicTerm k) →
      Summable f ∧ ∑' k : ℕ, f k ≤ backlundDyadicInvSqClosedBound T₀ C_rem D_rem) ∧
    backlundDyadicInvSqClosedBound 102 (3 / 5) (435 / 100) < (16 / 1000 : ℝ) := by
  dsimp only; set T : ℕ → ℝ := fun k => T₀ * (2 : ℝ) ^ k
  set dyadicTerm : ℕ → ℝ := fun k => (backlundDyadicInc (T k) + 2 * (C_rem * Real.log (2 * T k) + D_rem)) / (T k) ^ 2
  have hpi_pos := Real.pi_pos; have hpie_pos : 0 < Real.pi * Real.exp 1 := mul_pos hpi_pos (Real.exp_pos 1)
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hT₀_pos : 0 < T₀ := h2pie_pos.trans_le hT₀
  have hT_ge : ∀ k : ℕ, 2 * Real.pi * Real.exp 1 ≤ T k := fun k => hT₀.trans (le_mul_of_one_le_right hT₀_pos.le (one_le_pow₀ (by norm_num)))
  have hnn : ∀ k : ℕ, 0 ≤ dyadicTerm k := fun k => div_nonneg (by
    have hinc := (backlundMainTerm_dyadic_diff_and_bounds (h2pie_pos.trans_le (hT_ge k))).2.2.1 (hT_ge k)
    have hlog2T : 0 ≤ Real.log (2 * T k) := Real.log_nonneg (by
      have : 1 ≤ 2 * Real.pi * Real.exp 1 := by have := Real.pi_gt_three; have := Real.exp_one_gt_d9; nlinarith
      linarith [hT_ge k])
    nlinarith) (sq_nonneg _)
  set A₁ := Real.log (2 * T₀ / (Real.pi * Real.exp 1)) / (2 * Real.pi * T₀); set B₁ := Real.log 2 / (2 * Real.pi * T₀)
  set A₂ := 2 * (C_rem * Real.log (2 * T₀) + D_rem) / T₀ ^ 2; set B₂ := 2 * C_rem * Real.log 2 / T₀ ^ 2
  have hdecomp : ∀ k : ℕ, dyadicTerm k =
      A₁ * (1 / 2 : ℝ) ^ k + B₁ * ((k : ℝ) * (1 / 2 : ℝ) ^ k) + A₂ * (1 / 4 : ℝ) ^ k + B₂ * ((k : ℝ) * (1 / 4 : ℝ) ^ k) := fun k => by
    have hpow2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have hlog1 : Real.log (2 * T k / (Real.pi * Real.exp 1)) = Real.log (2 * T₀ / (Real.pi * Real.exp 1)) + (k : ℝ) * Real.log 2 := by
      rw [show 2 * T k / (Real.pi * Real.exp 1) = (2 * T₀ / (Real.pi * Real.exp 1)) * (2 : ℝ) ^ k by dsimp only [T]; ring,
        Real.log_mul (div_pos (by positivity) hpie_pos).ne' hpow2, Real.log_pow]
    have hlog2 : Real.log (2 * T k) = Real.log (2 * T₀) + (k : ℝ) * Real.log 2 := by
      rw [show 2 * T k = (2 * T₀) * (2 : ℝ) ^ k by dsimp only [T]; ring, Real.log_mul (by positivity) hpow2, Real.log_pow]
    have hhalf : ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]
    have hquat : (((2 : ℝ) ^ k) ^ 2)⁻¹ = (1 / 4 : ℝ) ^ k := by
      rw [show (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow],
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm k 2]
    unfold dyadicTerm backlundDyadicInc; rw [hlog1, hlog2]; dsimp only [T, A₁, B₁, A₂, B₂]
    rw [← hhalf, ← hquat]; field_simp [hT₀_pos.ne', hpi_pos.ne', hpow2]; ring
  have hs_g2 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hs_kg2 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
  have hs_g4 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hs_kg4 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).summable
  have hsumm : Summable dyadicTerm :=
    ((((hs_g2.mul_left A₁).add (hs_kg2.mul_left B₁)).add (hs_g4.mul_left A₂)).add (hs_kg4.mul_left B₂)).congr fun k => (hdecomp k).symm
  have htsum_eq : ∑' k : ℕ, dyadicTerm k = backlundDyadicInvSqClosedBound T₀ C_rem D_rem := by
    rw [tsum_congr hdecomp,
      Summable.tsum_add (((hs_g2.mul_left A₁).add (hs_kg2.mul_left B₁)).add (hs_g4.mul_left A₂)) (hs_kg4.mul_left B₂),
      Summable.tsum_add ((hs_g2.mul_left A₁).add (hs_kg2.mul_left B₁)) (hs_g4.mul_left A₂),
      Summable.tsum_add (hs_g2.mul_left A₁) (hs_kg2.mul_left B₁), tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num), tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num), tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)]
    have hlog4 : Real.log (4 * T₀ / (Real.pi * Real.exp 1)) = Real.log (2 * T₀ / (Real.pi * Real.exp 1)) + Real.log 2 := by
      rw [show 4 * T₀ / (Real.pi * Real.exp 1) = (2 * T₀ / (Real.pi * Real.exp 1)) * 2 by ring,
        Real.log_mul (div_pos (by positivity) hpie_pos).ne' two_ne_zero]
    unfold backlundDyadicInvSqClosedBound; rw [hlog4]; dsimp only [A₁, B₁, A₂, B₂]; field_simp [hpi_pos.ne', hT₀_pos.ne']; ring
  have h102 : backlundDyadicInvSqClosedBound 102 (3 / 5) (435 / 100) < (16 / 1000 : ℝ) := by
    unfold backlundDyadicInvSqClosedBound
    have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hlog408 : Real.log (4 * 102 / (Real.pi * Real.exp 1)) < (42 / 10 : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) ((div_lt_iff₀ hpie_pos).mpr (by nlinarith : 4 * 102 < (2 : ℝ) ^ 6 * (Real.pi * Real.exp 1)))
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hlog204 : Real.log (2 * 102) < (56 / 10 : ℝ) := by
      have h1 := Real.log_lt_log (by norm_num) (by norm_num : (2 * 102 : ℝ) < 2 ^ 8); rw [Real.log_pow] at h1; norm_num at h1; linarith
    have ht1 : Real.log (4 * 102 / (Real.pi * Real.exp 1)) / (Real.pi * 102) < (42 / 10) / ((314 / 100) * 102) :=
      (div_lt_div_of_pos_right hlog408 (by positivity)).trans_le (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    nlinarith
  refine ⟨hnn, hsumm, htsum_eq, fun f hf => ?_, h102⟩
  have hfs := Summable.of_nonneg_of_le (fun k => (hf k).1) (fun k => (hf k).2) hsumm
  exact ⟨hfs, htsum_eq ▸ hfs.tsum_le_tsum (fun k => (hf k).2) hsumm⟩

-- ============================================================================
-- SECTION 2: FEJER / HANN KERNELS, primeCounting, MELLIN DECAY & RH-GUARD-19a
-- ============================================================================

/-- Symmetric Fejer tent kernel on `(a, b)`, vanishing at `a` and `b` with `∫ = (b - a) / 2`. -/
noncomputable def fejerTent (a b x : ℝ) : ℝ := max 0 (1 - |x - (a + b) / 2| / ((b - a) / 2))

/-- Fejer weight specialized to the open Legendre shell `(S², (S+1)²)`. -/
noncomputable def fejerShellWeight (S : ℕ) (x : ℝ) : ℝ := fejerTent ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ) x

/-- Smooth `C¹` raised-cosine (Hann) tent on `[a, b]` (`0` outside, `f(a)=f(b)=f'(a)=f'(b)=0`). -/
noncomputable def hannTent (a b x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then (1 + Real.cos (Real.pi * (x - (a + b) / 2) / ((b - a) / 2))) / 2 else 0

/-- Fejer-smoothed prime counting sum on `(S², (S+1)²)`. -/
noncomputable def smoothedShellPrimeCountSum (S : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, fejerShellWeight S (p : ℝ)

/-- Fejer-smoothed Chebyshev `θ` sum on `(S², (S+1)²)`. -/
noncomputable def smoothedShellThetaSum (S : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, fejerShellWeight S (p : ℝ) * Real.log (p : ℝ)

/-- Fejer-smoothed Chebyshev `ψ` sum on `(S², (S+1)²)`. -/
noncomputable def smoothedShellPsiSum (S : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioo (S * S) ((S + 1) * (S + 1)), fejerShellWeight S (n : ℝ) * ArithmeticFunction.vonMangoldt n

/-- Complex Mellin transform `∫_a^b w_Fej(x) x^(ρ - 1) dx`. -/
noncomputable def fejerMellinTransform (a b : ℝ) (ρ : ℂ) : ℂ := ∫ x in a..b, ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)

private theorem fejerTent_continuous (a b : ℝ) : Continuous (fejerTent a b) := by
  unfold fejerTent; exact continuous_const.max (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))

private theorem fejerTent_side {a b x : ℝ} (hab : a < b) :
    (a ≤ x → x ≤ (a + b) / 2 → fejerTent a b x = (x - a) / ((b - a) / 2)) ∧
    ((a + b) / 2 ≤ x → x ≤ b → fejerTent a b x = (b - x) / ((b - a) / 2)) := by
  have hD : 0 < (b - a) / 2 := by linarith
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h3 : |x - (a + b) / 2| = (a + b) / 2 - x := by rw [abs_of_nonpos (by linarith)]; ring
    have h4 : 1 - ((a + b) / 2 - x) / ((b - a) / 2) = (x - a) / ((b - a) / 2) := by field_simp [hD.ne']; ring
    unfold fejerTent; rw [h3, h4]; exact max_eq_right (div_nonneg (by linarith) hD.le)
  · have h3 : |x - (a + b) / 2| = x - (a + b) / 2 := abs_of_nonneg (by linarith)
    have h4 : 1 - (x - (a + b) / 2) / ((b - a) / 2) = (b - x) / ((b - a) / 2) := by field_simp [hD.ne']; ring
    unfold fejerTent; rw [h3, h4]; exact max_eq_right (div_nonneg (by linarith) hD.le)

private theorem continuousOn_ofReal_cpow {u v : ℝ} (z : ℂ) (hu : 0 < u) (huv : u ≤ v) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ z) (Set.uIcc u v) := by
  by_cases hz : z = 0
  · subst hz; simp only [Complex.cpow_zero]; exact continuousOn_const
  · intro x hx; rw [Set.uIcc_of_le huv] at hx
    exact (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hu hx.1).ne' hz).continuousAt.continuousWithinAt

private theorem ofReal_mul_cpow {c : ℝ} (hc : 0 < c) (z : ℂ) : (c : ℂ) * (c : ℂ) ^ z = (c : ℂ) ^ (z + 1) := by
  conv_lhs => arg 1; rw [← Complex.cpow_one (c : ℂ)]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne'), add_comm]

private theorem fejerTent_props (a b x : ℝ) (hab : a < b) :
    0 ≤ fejerTent a b x ∧ fejerTent a b x ≤ 1 ∧ (x ≤ a → fejerTent a b x = 0) ∧
    (b ≤ x → fejerTent a b x = 0) ∧ (a < x → x < b → 0 < fejerTent a b x) ∧ ∫ t in a..b, fejerTent a b t = (b - a) / 2 := by
  set M := (a + b) / 2; set D := (b - a) / 2; have hD : 0 < D := by dsimp only [D]; linarith
  have haM : a ≤ M := by dsimp only [M]; linarith
  have hMb : M ≤ b := by dsimp only [M]; linarith
  have hint : ∫ t in a..b, fejerTent a b t = D := by
    have hL : ∫ t in a..M, fejerTent a b t = D / 2 := by
      rw [intervalIntegral.integral_congr fun t ht => (fejerTent_side hab).1 ((Set.uIcc_of_le haM ▸ ht).1) ((Set.uIcc_of_le haM ▸ ht).2)]
      have hd : ∀ t ∈ Set.uIcc a M, HasDerivAt (fun y : ℝ => (y - a) ^ 2 / (2 * D)) ((t - a) / D) t := fun t _ =>
        ((((hasDerivAt_id t).sub_const a).pow 2).div_const (2 * D)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp) |>.congr_deriv (by field_simp [hD.ne']; dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by continuity) a M)]
      dsimp only [M, D]; field_simp [hD.ne']; ring
    have hR : ∫ t in M..b, fejerTent a b t = D / 2 := by
      rw [intervalIntegral.integral_congr fun t ht => (fejerTent_side hab).2 ((Set.uIcc_of_le hMb ▸ ht).1) ((Set.uIcc_of_le hMb ▸ ht).2)]
      have hd : ∀ t ∈ Set.uIcc M b, HasDerivAt (fun y : ℝ => -((b - y) ^ 2) / (2 * D)) ((b - t) / D) t := fun t _ =>
        (((((hasDerivAt_const t b).sub (hasDerivAt_id t)).pow 2).neg).div_const (2 * D)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp) |>.congr_deriv (by field_simp [hD.ne']; simp only [Pi.sub_apply, id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by continuity) M b)]
      dsimp only [M, D]; field_simp [hD.ne']; ring
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((fejerTent_continuous a b).intervalIntegrable a M) ((fejerTent_continuous a b).intervalIntegrable M b)]
  refine ⟨le_max_left 0 _, max_le (by norm_num) (by have hdiv : 0 ≤ |x - M| / D := div_nonneg (abs_nonneg _) hD.le; dsimp only [M, D] at hdiv; linarith),
    fun hxa => max_eq_left (by have h1 : 1 ≤ |x - M| / D := (one_le_div hD).mpr (by rw [abs_of_nonpos (by dsimp only [M]; linarith)]; dsimp only [M, D]; linarith); dsimp only [M, D] at h1; linarith),
    fun hbx => max_eq_left (by have h1 : 1 ≤ |x - M| / D := (one_le_div hD).mpr (by rw [abs_of_nonneg (by dsimp only [M]; linarith)]; dsimp only [M, D]; linarith); dsimp only [M, D] at h1; linarith),
    fun hax hxb => lt_max_of_lt_right (by have h1 : |x - M| / D < 1 := (div_lt_one hD).mpr (abs_lt.mpr ⟨by dsimp only [M, D]; linarith, by dsimp only [M, D]; linarith⟩); dsimp only [M, D] at h1; linarith), hint⟩

/-- **`GRH28.2a` (Fejer Support, Endpoint Vanishing, Strict Sub-Indicator & Main Term `S + 1/2`):** -/
theorem fejerShellWeight_bounds_and_support :
    (∀ a b x : ℝ, a < b →
      0 ≤ fejerTent a b x ∧ fejerTent a b x ≤ 1 ∧ (x ≤ a → fejerTent a b x = 0) ∧
      (b ≤ x → fejerTent a b x = 0) ∧ (a < x → x < b → 0 < fejerTent a b x) ∧ ∫ t in a..b, fejerTent a b t = (b - a) / 2) ∧
    (∀ S : ℕ, 1 ≤ S → fejerShellWeight S ((S * S : ℕ) : ℝ) = 0 ∧ fejerShellWeight S (((S + 1) * (S + 1) : ℕ) : ℝ) = 0 ∧
      (∀ n : ℕ, fejerShellWeight S (n : ℝ) < 1) ∧ ∫ t in ((S * S : ℕ) : ℝ)..(((S + 1) * (S + 1) : ℕ) : ℝ), fejerShellWeight S t = (S : ℝ) + 1 / 2) := by
  refine ⟨fun a b x hab => fejerTent_props a b x hab, fun S _ => ?_⟩
  set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  have ha_eq : a = (S : ℝ) ^ 2 := by dsimp only [a]; push_cast; ring
  have hb_eq : b = (S : ℝ) ^ 2 + 2 * (S : ℝ) + 1 := by dsimp only [b]; push_cast; ring
  have hab : a < b := by rw [ha_eq, hb_eq]; linarith [Nat.cast_nonneg (α := ℝ) S]
  have hM_half : ∀ n : ℕ, (n : ℝ) ≠ (a + b) / 2 := fun n heq => by
    have hnat : 2 * n = 2 * S * S + 2 * S + 1 := by
      exact_mod_cast (by rw [ha_eq, hb_eq] at heq; push_cast; linarith : ((2 * n : ℕ) : ℝ) = ((2 * S * S + 2 * S + 1 : ℕ) : ℝ))
    have hmod := congrArg (· % 2) hnat
    rw [Nat.mul_mod_right, show 2 * S * S + 2 * S + 1 = 2 * (S * S + S) + 1 by ring, Nat.mul_add_mod] at hmod; linarith
  have hlt1 : ∀ n : ℕ, fejerShellWeight S (n : ℝ) < 1 := fun n =>
    max_lt (by norm_num) (by have := div_pos (abs_pos.mpr (sub_ne_zero.mpr (hM_half n))) (show 0 < (b - a) / 2 by linarith); linarith)
  have hintS : ∫ t in a..b, fejerShellWeight S t = (S : ℝ) + 1 / 2 := by
    change ∫ t in a..b, fejerTent a b t = (S : ℝ) + 1 / 2; rw [(fejerTent_props a b a hab).2.2.2.2.2, ha_eq, hb_eq]; ring
  exact ⟨(fejerTent_props a b a hab).2.2.1 le_rfl, (fejerTent_props a b b hab).2.2.2.1 le_rfl, hlt1, hintS⟩

/-- **`GRH28.2b` (Unconditional `Nat.primeCounting` Upper Bound & Chebyshev Comparison):** -/
theorem smoothedShellPrimeCountSum_le_primeCounting (S : ℕ) :
    let P_set := (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime
    (P_set.card : ℝ) = ((Nat.primeCounting ((S + 1) * (S + 1) - 1) - Nat.primeCounting (S * S) : ℕ) : ℝ) ∧
    smoothedShellPrimeCountSum S ≤ ((Nat.primeCounting ((S + 1) * (S + 1) - 1) - Nat.primeCounting (S * S) : ℕ) : ℝ) ∧
    ((∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) →
      smoothedShellPrimeCountSum S < ((Nat.primeCounting ((S + 1) * (S + 1) - 1) - Nat.primeCounting (S * S) : ℕ) : ℝ)) ∧
    smoothedShellThetaSum S ≤ Real.log (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) * smoothedShellPrimeCountSum S ∧
    (0 < smoothedShellThetaSum S → 0 < smoothedShellPrimeCountSum S ∧
      Nat.primeCounting (S * S) < Nat.primeCounting ((S + 1) * (S + 1) - 1) ∧ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) ∧
    smoothedShellThetaSum S ≤ Chebyshev.theta (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) ∧
    smoothedShellPsiSum S ≤ Chebyshev.psi (((S + 1) * (S + 1) - 1 : ℕ) : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) := by
  dsimp only; set hi := (S + 1) * (S + 1) - 1; set P_set := (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hS2_le_hi : S * S ≤ hi := by nlinarith
  have hab : ((S * S : ℕ) : ℝ) < (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have hset_eq : P_set = Nat.primesLE hi \ Nat.primesLE (S * S) := by
    ext p; simp only [P_set, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨hlo, hhi⟩, hp⟩ => ⟨⟨by linarith, hp⟩, fun ⟨hle, _⟩ => by linarith⟩,
      fun ⟨⟨hle, hp⟩, hnot⟩ => ⟨⟨by by_contra hle2; exact hnot ⟨not_lt.mp hle2, hp⟩, by linarith⟩, hp⟩⟩
  have hcard : P_set.card = Nat.primeCounting hi - Nat.primeCounting (S * S) := by
    rw [hset_eq, Finset.card_sdiff_of_subset (Nat.primesLE_mono hS2_le_hi), Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hw_le1 : ∀ n : ℕ, fejerShellWeight S (n : ℝ) ≤ 1 := fun n => (fejerTent_props _ _ (n : ℝ) hab).2.1
  have hw_nn : ∀ n : ℕ, 0 ≤ fejerShellWeight S (n : ℝ) := fun n => (fejerTent_props _ _ (n : ℝ) hab).1
  have hle_card : smoothedShellPrimeCountSum S ≤ (P_set.card : ℝ) :=
    (Finset.sum_le_sum fun p _ => hw_le1 p).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have hstrict : (∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) → smoothedShellPrimeCountSum S < (P_set.card : ℝ) := by
    rintro ⟨p, hlo, hhi, hp⟩
    have hw_lt1 : fejerShellWeight S (p : ℝ) < 1 := by
      rcases eq_or_ne S 0 with rfl | hS0; exact False.elim (by linarith [hp.two_le, hhi])
      exact (fejerShellWeight_bounds_and_support.2 S (Nat.pos_of_ne_zero hS0)).2.2.1 p
    simpa [smoothedShellPrimeCountSum, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum (fun q _ => hw_le1 q) ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, hp⟩, hw_lt1⟩
  have htheta_log : smoothedShellThetaSum S ≤ Real.log (hi : ℝ) * smoothedShellPrimeCountSum S := by
    unfold smoothedShellThetaSum smoothedShellPrimeCountSum; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_; obtain ⟨hioo, hpr⟩ := Finset.mem_filter.mp hp
    rw [mul_comm (Real.log (hi : ℝ))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (by linarith [(Finset.mem_Ioo.mp hioo).2] : p ≤ hi))) (hw_nn p)
  have hpos_imp : 0 < smoothedShellThetaSum S → 0 < smoothedShellPrimeCountSum S ∧
      Nat.primeCounting (S * S) < Nat.primeCounting hi ∧ ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime := fun hth => by
    have hPne : P_set.Nonempty := by
      by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
      unfold smoothedShellThetaSum at hth; change ∑ p ∈ P_set, _ > 0 at hth; rw [he, Finset.sum_empty] at hth; linarith
    obtain ⟨p, hp⟩ := hPne; obtain ⟨hioo, hpr⟩ := Finset.mem_filter.mp hp
    have hcnt_pos : 0 < P_set.card := Finset.card_pos.mpr ⟨p, hp⟩
    have hlt_cnt : Nat.primeCounting (S * S) < Nat.primeCounting hi := by
      have hm := Nat.monotone_primeCounting hS2_le_hi; rw [hcard] at hcnt_pos; linarith [Nat.sub_add_cancel hm]
    refine ⟨Finset.sum_pos' (fun q _ => hw_nn q) ⟨p, hp, (fejerTent_props _ _ (p : ℝ) hab).2.2.2.2.1
      (by exact_mod_cast (Finset.mem_Ioo.mp hioo).1) (by exact_mod_cast (Finset.mem_Ioo.mp hioo).2)⟩,
      hlt_cnt, p, (Finset.mem_Ioo.mp hioo).1, (Finset.mem_Ioo.mp hioo).2, hpr⟩
  have hIoc_split : Finset.Ioc 0 hi = Finset.Ioc 0 (S * S) ∪ Finset.Ioo (S * S) ((S + 1) * (S + 1)) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ => by by_cases hle : m ≤ S * S; exact Or.inl ⟨h1, hle⟩; exact Or.inr ⟨Nat.lt_of_not_ge hle, by linarith⟩,
      fun hm => by rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨by nlinarith, by linarith⟩⟩
  have hdisj : Disjoint (Finset.Ioc 0 (S * S)) (Finset.Ioo (S * S) ((S + 1) * (S + 1))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Ioc.mp h1).2
  have htheta_le : smoothedShellThetaSum S ≤ Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) := by
    have htd : Chebyshev.theta (hi : ℝ) - Chebyshev.theta ((S * S : ℕ) : ℝ) = ∑ p ∈ P_set, Real.log (p : ℝ) := by
      unfold Chebyshev.theta; rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
    rw [htd]; refine Finset.sum_le_sum fun p hp => by simpa using mul_le_mul_of_nonneg_right (hw_le1 p) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
  have hpsi_le : smoothedShellPsiSum S ≤ Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) := by
    have hpd : Chebyshev.psi (hi : ℝ) - Chebyshev.psi ((S * S : ℕ) : ℝ) = ∑ n ∈ Finset.Ioo (S * S) ((S + 1) * (S + 1)), ArithmeticFunction.vonMangoldt n := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast, Nat.floor_natCast, hIoc_split, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hpd]; exact Finset.sum_le_sum fun n _ => by simpa using mul_le_mul_of_nonneg_right (hw_le1 n) ArithmeticFunction.vonMangoldt_nonneg
  exact ⟨by rw [hcard], by rw [← hcard]; exact hle_card, fun hex => by rw [← hcard]; exact hstrict hex, htheta_log, hpos_imp, htheta_le, hpsi_le⟩

/-- **`GRH28.2c` (Exact Fejer Mellin Formula & Universal `9 / (1 + |γ| δ)²` Quadratic Decay):** -/
theorem fejerMellinTransform_exact_and_quadratic_decay {a b : ℝ} (ha : 0 < a) (hab : a < b) {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    let M := (a + b) / 2; let D := (b - a) / 2; let δ := D / b
    fejerMellinTransform a b ρ = ((b : ℂ) ^ (ρ + 1) - 2 * (M : ℂ) ^ (ρ + 1) + (a : ℂ) ^ (ρ + 1)) / ((D : ℂ) * ρ * (ρ + 1)) ∧
    ‖fejerMellinTransform a b ρ‖ ≤ D * a ^ (ρ.re - 1) ∧ ‖fejerMellinTransform a b ρ‖ ≤ 4 * b ^ (ρ.re + 1) / (D * ‖ρ‖ * ‖ρ + 1‖) ∧
    ‖fejerMellinTransform a b ρ‖ ≤ 9 * D * a ^ (ρ.re - 1) / (1 + |ρ.im| * δ) ^ 2 := by
  dsimp only; set M := (a + b) / 2; set D := (b - a) / 2; set δ := D / b
  have hD : 0 < D := by dsimp only [D]; linarith
  have hb : 0 < b := ha.trans hab; have hM : 0 < M := by dsimp only [M]; linarith
  have haM : a ≤ M := by dsimp only [M]; linarith
  have hMb : M ≤ b := by dsimp only [M]; linarith
  have hρ_ne : ρ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hρ0; linarith
  have hρ1_ne : ρ + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hr0 : (-1 : ℝ) < (ρ - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hr1 : (-1 : ℝ) < ρ.re := by linarith
  have hmul_cpow : ∀ x : ℝ, 0 < x → (x : ℂ) * (x : ℂ) ^ (ρ - 1) = (x : ℂ) ^ ρ := fun x hx => (ofReal_mul_cpow hx (ρ - 1)).trans (by congr 1; ring)
  have hint_full : IntervalIntegrable (fun x : ℝ => ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)) volume a b :=
    ((Complex.continuous_ofReal.comp (fejerTent_continuous a b)).continuousOn.mul (continuousOn_ofReal_cpow (ρ - 1) ha hab.le)).intervalIntegrable
  have hD_cast : (D : ℂ) = ((b : ℂ) - (a : ℂ)) / 2 := by dsimp only [D]; push_cast; ring
  have hintL_eq : ∫ x in a..M, ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) =
      (1 / (D : ℂ)) * ((((M : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ + 1)) - (a : ℂ) * (((M : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)) := by
    have hcon : ∫ x in a..M, ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) = ∫ x in a..M, (1 / (D : ℂ)) * ((x : ℂ) ^ ρ - (a : ℂ) * (x : ℂ) ^ (ρ - 1)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_; rw [Set.uIcc_of_le haM] at hx; rw [(fejerTent_side hab).1 hx.1 hx.2]
      push_cast; rw [← hD_cast, ← hmul_cpow x (lt_of_lt_of_le ha hx.1)]; field_simp [hD_ne]
    rw [hcon, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (continuousOn_ofReal_cpow ρ ha haM).intervalIntegrable
        ((continuousOn_ofReal_cpow (ρ - 1) ha haM).intervalIntegrable.const_mul (a : ℂ)),
      intervalIntegral.integral_const_mul, integral_cpow (Or.inl hr1), integral_cpow (Or.inl hr0), sub_add_cancel]
  have hintR_eq : ∫ x in M..b, ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) =
      (1 / (D : ℂ)) * ((b : ℂ) * (((b : ℂ) ^ ρ - (M : ℂ) ^ ρ) / ρ) - (((b : ℂ) ^ (ρ + 1) - (M : ℂ) ^ (ρ + 1)) / (ρ + 1))) := by
    have hcon : ∫ x in M..b, ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) = ∫ x in M..b, (1 / (D : ℂ)) * ((b : ℂ) * (x : ℂ) ^ (ρ - 1) - (x : ℂ) ^ ρ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_; rw [Set.uIcc_of_le hMb] at hx; rw [(fejerTent_side hab).2 hx.1 hx.2]
      push_cast; rw [← hD_cast, ← hmul_cpow x (lt_of_lt_of_le hM hx.1)]; field_simp [hD_ne]
    rw [hcon, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((continuousOn_ofReal_cpow (ρ - 1) hM hMb).intervalIntegrable.const_mul (b : ℂ))
        (continuousOn_ofReal_cpow ρ hM hMb).intervalIntegrable, intervalIntegral.integral_const_mul, integral_cpow (Or.inl hr0), integral_cpow (Or.inl hr1), sub_add_cancel]
  have hexact : fejerMellinTransform a b ρ = ((b : ℂ) ^ (ρ + 1) - 2 * (M : ℂ) ^ (ρ + 1) + (a : ℂ) ^ (ρ + 1)) / ((D : ℂ) * ρ * (ρ + 1)) := by
    unfold fejerMellinTransform
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le haM hMb)))
      (hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le haM hMb))), hintL_eq, hintR_eq]
    have hM_pow : ((a : ℂ) + (b : ℂ)) * (M : ℂ) ^ ρ = 2 * (M : ℂ) ^ (ρ + 1) := by
      rw [show (a : ℂ) + (b : ℂ) = 2 * (M : ℂ) by dsimp only [M]; push_cast; ring, mul_assoc, ofReal_mul_cpow hM ρ]
    field_simp [hD_ne, hρ_ne, hρ1_ne]; linear_combination (ρ + 1) * (ofReal_mul_cpow ha ρ + ofReal_mul_cpow hb ρ - hM_pow)
  have hbd_len : ‖fejerMellinTransform a b ρ‖ ≤ D * a ^ (ρ.re - 1) := by
    unfold fejerMellinTransform
    have hg_int : IntervalIntegrable (fun x : ℝ => fejerTent a b x * a ^ (ρ.re - 1)) volume a b :=
      ((fejerTent_continuous a b).mul continuous_const).intervalIntegrable a b
    have hnorm_le : ∀ x ∈ Set.Ioc a b, ‖((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)‖ ≤ fejerTent a b x * a ^ (ρ.re - 1) := fun x hx => by
      have hx_pos : 0 < x := lt_trans ha hx.1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerTent_props a b x hab).1, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos (ρ - 1), Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1.le (by linarith)) (fejerTent_props a b x hab).1
    have hmono := intervalIntegral.norm_integral_le_of_norm_le hab.le (Eventually.of_forall hnorm_le) hg_int
    rwa [intervalIntegral.integral_mul_const, (fejerTent_props a b a hab).2.2.2.2.2] at hmono
  have hbd_sq : ‖fejerMellinTransform a b ρ‖ ≤ 4 * b ^ (ρ.re + 1) / (D * ‖ρ‖ * ‖ρ + 1‖) := by
    rw [hexact, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := norm_add_le ((b : ℂ) ^ (ρ + 1) - 2 * (M : ℂ) ^ (ρ + 1)) ((a : ℂ) ^ (ρ + 1))
    have h2 := norm_sub_le ((b : ℂ) ^ (ρ + 1)) (2 * (M : ℂ) ^ (ρ + 1))
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos hb (ρ + 1),
      Complex.norm_cpow_eq_rpow_re_of_pos hM (ρ + 1), show (ρ + 1).re = ρ.re + 1 by simp] at h2
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha (ρ + 1), show (ρ + 1).re = ρ.re + 1 by simp] at h1
    have hM_le : M ^ (ρ.re + 1) ≤ b ^ (ρ.re + 1) := Real.rpow_le_rpow hM.le hMb (by linarith)
    have ha_le : a ^ (ρ.re + 1) ≤ b ^ (ρ.re + 1) := Real.rpow_le_rpow ha.le hab.le (by linarith)
    linarith
  refine ⟨hexact, hbd_len, hbd_sq, ?_⟩
  have hδ_pos : 0 < δ := div_pos hD hb; have hbase_nn : 0 ≤ D * a ^ (ρ.re - 1) := by positivity [Real.rpow_nonneg ha.le (ρ.re - 1)]
  have hden_pos : 0 < (1 + |ρ.im| * δ) ^ 2 := by positivity
  by_cases hle_t : |ρ.im| * δ ≤ 2
  · calc ‖fejerMellinTransform a b ρ‖ ≤ D * a ^ (ρ.re - 1) := hbd_len
      _ ≤ (D * a ^ (ρ.re - 1)) * (9 / (1 + |ρ.im| * δ) ^ 2) := le_mul_of_one_le_right hbase_nn ((one_le_div hden_pos).mpr (by nlinarith [mul_nonneg (abs_nonneg ρ.im) hδ_pos.le]))
      _ = 9 * D * a ^ (ρ.re - 1) / (1 + |ρ.im| * δ) ^ 2 := by ring
  · have hgt_t : 2 < |ρ.im| * δ := not_le.mp hle_t
    have him_pos : 0 < |ρ.im| := lt_of_le_of_ne (abs_nonneg _) (fun h => by rw [← h, zero_mul] at hgt_t; linarith)
    have hb_exp : b ^ (ρ.re + 1) = b ^ 2 * b ^ (ρ.re - 1) := by rw [show ρ.re + 1 = 2 + (ρ.re - 1) by ring, Real.rpow_add hb, Real.rpow_two]
    have hb_le_a : b ^ (ρ.re - 1) ≤ a ^ (ρ.re - 1) := Real.rpow_le_rpow_of_nonpos ha hab.le (by linarith)
    have hden : D * |ρ.im| ^ 2 ≤ D * ‖ρ‖ * ‖ρ + 1‖ := by
      have : |ρ.im| * |ρ.im| ≤ ‖ρ‖ * ‖ρ + 1‖ := mul_le_mul (Complex.abs_im_le_norm ρ) (by simpa using Complex.abs_im_le_norm (ρ + 1)) (abs_nonneg _) (norm_nonneg _)
      nlinarith [hD]
    have h4 : 4 * b ^ (ρ.re + 1) / (D * ‖ρ‖ * ‖ρ + 1‖) ≤ (D * a ^ (ρ.re - 1)) * (4 / (|ρ.im| * δ) ^ 2) :=
      calc 4 * b ^ (ρ.re + 1) / (D * ‖ρ‖ * ‖ρ + 1‖)
          ≤ 4 * (b ^ 2 * a ^ (ρ.re - 1)) / (D * |ρ.im| ^ 2) :=
            div_le_div₀ (by positivity [Real.rpow_nonneg hb.le (ρ.re + 1)]) (by rw [hb_exp]; gcongr) (by positivity) hden
        _ = (D * a ^ (ρ.re - 1)) * (4 / (|ρ.im| * δ) ^ 2) := by dsimp only [δ]; field_simp [hD.ne', hb.ne', him_pos.ne']
    have h9_cmp : 4 / (|ρ.im| * δ) ^ 2 ≤ 9 / (1 + |ρ.im| * δ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (1 + |ρ.im| * δ)) (by linarith : 2 * (1 + |ρ.im| * δ) ≤ 3 * (|ρ.im| * δ)) 2]
    calc ‖fejerMellinTransform a b ρ‖ ≤ (D * a ^ (ρ.re - 1)) * (4 / (|ρ.im| * δ) ^ 2) := hbd_sq.trans h4
      _ ≤ (D * a ^ (ρ.re - 1)) * (9 / (1 + |ρ.im| * δ) ^ 2) := mul_le_mul_of_nonneg_left h9_cmp hbase_nn
      _ = 9 * D * a ^ (ρ.re - 1) / (1 + |ρ.im| * δ) ^ 2 := by ring

private theorem mellin_ibp_complex {a b : ℝ} (ha : 0 < a) (hab : a < b) (g g' : ℝ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x) (hc' : ContinuousOn g' (Set.uIcc a b)) :
    ∫ x in a..b, g x * (x : ℂ) ^ (z - 1) = (g b * (b : ℂ) ^ z - g a * (a : ℂ) ^ z) / z - (1 / z) * ∫ x in a..b, g' x * (x : ℂ) ^ z := by
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => (y : ℂ) ^ z / z) ((x : ℂ) ^ (z - 1)) x := fun x hx =>
    ((hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le ha (Set.uIcc_of_le hab.le ▸ hx).1).ne' hz).div_const z).congr_deriv (by field_simp [hz])
  have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hv hc'.intervalIntegrable (continuousOn_ofReal_cpow (z - 1) ha hab.le).intervalIntegrable
  have hpull : ∫ x in a..b, g' x * ((x : ℂ) ^ z / z) = (1 / z) * ∫ x in a..b, g' x * (x : ℂ) ^ z := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun x _ => by ring
  rw [hmul, hpull]; ring

/-- **`GRH28.2d` (IBP Boundary-Jump Law & `C¹` Hann Cubic `O(1 / (‖ρ‖ ‖ρ+1‖ ‖ρ+2‖))` Decay):** -/
theorem smoothed_ibp_eliminates_endpoint_jump {a b : ℝ} (ha : 0 < a) (hab : a < b) {ρ : ℂ} (hρ0 : 0 < ρ.re) :
    (∀ (f f' : ℝ → ℝ), (∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) → ContinuousOn f' (Set.uIcc a b) →
      ∫ x in a..b, ((f x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) =
        (((f b : ℝ) : ℂ) * (b : ℂ) ^ ρ - ((f a : ℝ) : ℂ) * (a : ℂ) ^ ρ) / ρ - (1 / ρ) * ∫ x in a..b, ((f' x : ℝ) : ℂ) * (x : ℂ) ^ ρ) ∧
    (let D := (b - a) / 2
     ‖∫ x in a..b, ((hannTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)‖ ≤ (Real.pi ^ 2 + Real.pi ^ 3) * b ^ (ρ.re + 2) / (D ^ 2 * ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖)) := by
  have hb : 0 < b := ha.trans hab
  have hρ_ne : ρ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hρ0; linarith
  have hρ1_ne : ρ + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hρ2_ne : ρ + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  refine ⟨fun f f' hf hc' => mellin_ibp_complex ha hab _ _ hρ_ne (fun x hx => (hf x hx).ofReal_comp) (Complex.continuous_ofReal.comp_continuousOn hc'), ?_⟩
  dsimp only; set M := (a + b) / 2; set D := (b - a) / 2; have hD : 0 < D := by dsimp only [D]; linarith
  set θ : ℝ → ℝ := fun x => Real.pi * (x - M) / D; set c_th : ℝ := Real.pi / D
  set f0 : ℝ → ℝ := fun x => (1 + Real.cos (θ x)) / 2; set f1 : ℝ → ℝ := fun x => -(c_th / 2) * Real.sin (θ x)
  set f2 : ℝ → ℝ := fun x => -(c_th ^ 2 / 2) * Real.cos (θ x); set f3 : ℝ → ℝ := fun x => (c_th ^ 3 / 2) * Real.sin (θ x)
  have hθ_deriv : ∀ x : ℝ, HasDerivAt θ c_th x := fun x => (((hasDerivAt_id x).sub_const M).const_mul Real.pi).div_const D |>.congr_deriv (by dsimp only [c_th]; ring)
  have hθa : θ a = -Real.pi := by dsimp only [θ, M, D]; field_simp [hD.ne']; ring
  have hθb : θ b = Real.pi := by dsimp only [θ, M, D]; field_simp [hD.ne']; ring
  have hcθ : Continuous θ := by dsimp only [θ]; continuity
  have hibp1 := mellin_ibp_complex ha hab (fun y => (f0 y : ℂ)) (fun y => (f1 y : ℂ)) hρ_ne (fun x _ =>
    ((((hasDerivAt_const x 1).add ((Real.hasDerivAt_cos (θ x)).comp x (hθ_deriv x))).div_const 2).congr_deriv (by dsimp only [f1]; ring)).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sin.comp hcθ))).continuousOn
  have hibp2 := mellin_ibp_complex ha hab (fun y => (f1 y : ℂ)) (fun y => (f2 y : ℂ)) hρ1_ne (fun x _ =>
    ((((Real.hasDerivAt_sin (θ x)).comp x (hθ_deriv x)).const_mul (-(c_th / 2))).congr_deriv (by dsimp only [f2]; ring)).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_cos.comp hcθ))).continuousOn
  have hibp3 := mellin_ibp_complex ha hab (fun y => (f2 y : ℂ)) (fun y => (f3 y : ℂ)) hρ2_ne (fun x _ =>
    ((((Real.hasDerivAt_cos (θ x)).comp x (hθ_deriv x)).const_mul (-(c_th ^ 2 / 2))).congr_deriv (by dsimp only [f3]; ring)).ofReal_comp)
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sin.comp hcθ))).continuousOn
  have hf0a : f0 a = 0 := by dsimp only [f0]; rw [hθa, Real.cos_neg, Real.cos_pi]; ring
  have hf0b : f0 b = 0 := by dsimp only [f0]; rw [hθb, Real.cos_pi]; ring
  have hf1a : f1 a = 0 := by dsimp only [f1]; rw [hθa, Real.sin_neg, Real.sin_pi]; ring
  have hf1b : f1 b = 0 := by dsimp only [f1]; rw [hθb, Real.sin_pi]; ring
  have hf2a : f2 a = c_th ^ 2 / 2 := by dsimp only [f2]; rw [hθa, Real.cos_neg, Real.cos_pi]; ring
  have hf2b : f2 b = c_th ^ 2 / 2 := by dsimp only [f2]; rw [hθb, Real.cos_pi]; ring
  rw [hf0a, hf0b] at hibp1; simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_div, zero_sub] at hibp1
  rw [hf1a, hf1b] at hibp2; simp only [Complex.ofReal_zero, zero_mul, sub_self, zero_div, zero_sub, show (ρ + 1 : ℂ) - 1 = ρ by ring] at hibp2
  rw [hf2a, hf2b, show (ρ + 2 : ℂ) - 1 = ρ + 1 by ring] at hibp3
  have hcon : ∫ x in a..b, ((hannTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) = ∫ x in a..b, ((f0 x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) :=
    intervalIntegral.integral_congr fun x hx => by rw [Set.uIcc_of_le hab.le] at hx; unfold hannTent; simp only [hx.1, hx.2, and_self, ↓reduceIte]; rfl
  have htot : ∫ x in a..b, ((hannTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1) =
      (1 / (ρ * (ρ + 1) * (ρ + 2))) * ((((c_th ^ 2 / 2 : ℝ) : ℂ) * ((b : ℂ) ^ (ρ + 2) - (a : ℂ) ^ (ρ + 2))) - ∫ x in a..b, ((f3 x : ℝ) : ℂ) * (x : ℂ) ^ (ρ + 2)) := by
    rw [hcon, hibp1, hibp2, hibp3]; field_simp [hρ_ne, hρ1_ne, hρ2_ne]
  have hbd_diff : ‖((c_th ^ 2 / 2 : ℝ) : ℂ) * ((b : ℂ) ^ (ρ + 2) - (a : ℂ) ^ (ρ + 2))‖ ≤ Real.pi ^ 2 / D ^ 2 * b ^ (ρ.re + 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsub := norm_sub_le ((b : ℂ) ^ (ρ + 2)) ((a : ℂ) ^ (ρ + 2))
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb (ρ + 2), Complex.norm_cpow_eq_rpow_re_of_pos ha (ρ + 2), show (ρ + 2).re = ρ.re + 2 by simp] at hsub
    have ha_le := Real.rpow_le_rpow ha.le hab.le (by linarith : 0 ≤ ρ.re + 2)
    nlinarith [show (0 : ℝ) ≤ c_th ^ 2 / 2 by positivity, show c_th ^ 2 / 2 * (2 * b ^ (ρ.re + 2)) = Real.pi ^ 2 / D ^ 2 * b ^ (ρ.re + 2) by dsimp only [c_th]; ring]
  have hf3_bd : ∀ x : ℝ, |f3 x| ≤ c_th ^ 3 / 2 := fun x => by
    dsimp only [f3]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c_th ^ 3 / 2)]; exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hbd_int : ‖∫ x in a..b, ((f3 x : ℝ) : ℂ) * (x : ℂ) ^ (ρ + 2)‖ ≤ Real.pi ^ 3 / D ^ 2 * b ^ (ρ.re + 2) := by
    have hni : ‖∫ x in a..b, ((f3 x : ℝ) : ℂ) * (x : ℂ) ^ (ρ + 2)‖ ≤ c_th ^ 3 / 2 * b ^ (ρ.re + 2) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [Set.uIoc_of_le hab.le] at hx; have hx_pos : 0 < x := lt_trans ha hx.1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos (ρ + 2), show (ρ + 2).re = ρ.re + 2 by simp]
        exact mul_le_mul (hf3_bd x) (Real.rpow_le_rpow hx_pos.le hx.2 (by linarith)) (Real.rpow_nonneg hx_pos.le _) (by positivity)
    rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at hni
    linarith [show c_th ^ 3 / 2 * b ^ (ρ.re + 2) * (b - a) = Real.pi ^ 3 / D ^ 2 * b ^ (ρ.re + 2) by dsimp only [c_th, D]; field_simp [hD.ne']]
  rw [htot, norm_mul, one_div, norm_inv, norm_mul, norm_mul, inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hbd_diff hbd_int)) (by positivity : 0 ≤ ‖ρ‖ * ‖ρ + 1‖ * ‖ρ + 2‖)).trans_eq (by ring)

/-- **`RH-GUARD-19a` (Smoothed Shell-Width / Triangle-Sum Barrier under Full RH):** -/
theorem rh_guard19a_fejer_low_zero_barrier {S : ℕ} (hS : 1 ≤ S) :
    let a : ℝ := ((S * S : ℕ) : ℝ); let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ); let D : ℝ := (b - a) / 2
    (D / b ≤ 1 / ((S : ℝ) + 1) ∧ 1 / ((S : ℝ) + 1) ≤ 1 / (S : ℝ)) ∧
    (∀ ρ : ℂ, ρ.re = 1 / 2 → |ρ.im| ≤ (S : ℝ) / 4 → (3 / 8 : ℝ) ≤ ‖fejerMellinTransform a b ρ‖) ∧
    (∀ Z : Finset ℂ,
      let Z_low := Z.filter (fun ρ => ρ.re = 1 / 2 ∧ |ρ.im| ≤ (S : ℝ) / 4)
      (3 / 8 : ℝ) * (Z_low.card : ℝ) ≤ ∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖ ∧
      (3 * S + 2 ≤ Z_low.card → (S : ℝ) + 1 / 2 < ∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖) ∧
      (5 ≤ S → 3 * S ≤ Z_low.card → (S : ℝ) + 1 / 2 < ∑ ρ ∈ Z, ‖fejerMellinTransform a b ρ‖)) := by
  dsimp only; set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  set M : ℝ := (a + b) / 2; set D : ℝ := (b - a) / 2
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have ha_eq : a = (S : ℝ) ^ 2 := by dsimp only [a]; push_cast; ring
  have hb_eq : b = ((S : ℝ) + 1) ^ 2 := by dsimp only [b]; push_cast; ring
  have hM_eq : M = (S : ℝ) ^ 2 + (S : ℝ) + 1 / 2 := by dsimp only [M]; rw [ha_eq, hb_eq]; ring
  have hD_eq : D = (S : ℝ) + 1 / 2 := by dsimp only [D]; rw [ha_eq, hb_eq]; ring
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hab : a < b := by rw [ha_eq, hb_eq]; nlinarith
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have hwidth : D / b ≤ 1 / ((S : ℝ) + 1) ∧ 1 / ((S : ℝ) + 1) ≤ 1 / (S : ℝ) :=
    ⟨by rw [hD_eq, hb_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith, one_div_le_one_div_of_le hS_pos (by linarith)⟩
  have hlow_zero : ∀ ρ : ℂ, ρ.re = 1 / 2 → |ρ.im| ≤ (S : ℝ) / 4 → (3 / 8 : ℝ) ≤ ‖fejerMellinTransform a b ρ‖ := fun ρ hre him => by
    set γ : ℝ := ρ.im; set z₀ : ℂ := ((M : ℝ) : ℂ) ^ (-Complex.I * (γ : ℂ))
    have hz₀_norm : ‖z₀‖ = 1 := by
      dsimp only [z₀]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hM_pos, show (-Complex.I * (γ : ℂ)).re = 0 by simp, Real.rpow_zero]
    have hre_le : (z₀ * fejerMellinTransform a b ρ).re ≤ ‖fejerMellinTransform a b ρ‖ :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_mul, hz₀_norm, one_mul])
    have hcon_int : ∀ x ∈ Set.Icc a b,
        (z₀ * (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))).re = fejerTent a b x * x ^ (-(1 / 2 : ℝ)) * Real.cos (γ * Real.log (x / M)) := fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      have hcpow_split : (x : ℂ) ^ (ρ - 1) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (x : ℂ) ^ (Complex.I * (γ : ℂ)) := by
        rw [show ρ - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + Complex.I * (γ : ℂ) by apply Complex.ext <;> [norm_num [hre]; simp [γ]],
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), Complex.ofReal_cpow hx_pos.le]
      have hphase : z₀ * (x : ℂ) ^ (Complex.I * (γ : ℂ)) = Complex.exp (Complex.I * ((γ * Real.log (x / M) : ℝ) : ℂ)) := by
        dsimp only [z₀]; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'), ← Complex.exp_add,
          ← Complex.ofReal_log hM_pos.le, ← Complex.ofReal_log hx_pos.le, Real.log_div hx_pos.ne' hM_pos.ne']
        congr 1; push_cast; ring
      have hre_exp : (Complex.exp (Complex.I * ((γ * Real.log (x / M) : ℝ) : ℂ))).re = Real.cos (γ * Real.log (x / M)) := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      calc (z₀ * (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))).re
          = (((fejerTent a b x * x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (z₀ * (x : ℂ) ^ (Complex.I * (γ : ℂ)))).re := by rw [hcpow_split]; congr 1; push_cast; ring
        _ = fejerTent a b x * x ^ (-(1 / 2 : ℝ)) * Real.cos (γ * Real.log (x / M)) := by rw [hphase, Complex.re_ofReal_mul, hre_exp]
    have hint_c : ContinuousOn (fun x : ℝ => z₀ * (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))) (Set.uIcc a b) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.comp (fejerTent_continuous a b)).continuousOn.mul (continuousOn_ofReal_cpow (ρ - 1) ha_pos hab.le))
    have hint_f : IntervalIntegrable (fun x : ℝ => ((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1)) volume a b :=
      ((Complex.continuous_ofReal.comp (fejerTent_continuous a b)).continuousOn.mul (continuousOn_ofReal_cpow (ρ - 1) ha_pos hab.le)).intervalIntegrable
    have hre_pull : (z₀ * fejerMellinTransform a b ρ).re = ∫ x in a..b, (z₀ * (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))).re := by
      unfold fejerMellinTransform; rw [← intervalIntegral.integral_const_mul]; exact (Complex.reCLM.intervalIntegral_comp_comm (hint_f.const_mul z₀)).symm
    have hpt_lb : ∀ x ∈ Set.Icc a b, (1 / 2 : ℝ) * (S + 1 : ℝ)⁻¹ * fejerTent a b x ≤ (z₀ * (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))).re := fun x hx => by
      rw [hcon_int x hx]; have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1; have hw_nn := (fejerTent_props a b x hab).1
      have hx_rpow : (S + 1 : ℝ)⁻¹ ≤ x ^ (-(1 / 2 : ℝ)) := by
        have hb_rpow : ((S + 1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (S + 1 : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast ((S : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]; norm_num; rw [Real.rpow_neg_one]
        rw [← hb_rpow, ← hb_eq]; exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by norm_num)
      have hlog_bound : |Real.log (x / M)| ≤ 2 / (S : ℝ) := by
        have h1 : Real.log (x / M) ≤ 2 / (S : ℝ) :=
          (Real.log_le_sub_one_of_pos (div_pos hx_pos hM_pos)).trans
            (by rw [div_sub_one hM_pos.ne']
                exact (div_le_div_of_nonneg_right (show x - M ≤ D by dsimp only [M, D]; linarith [hx.2]) hM_pos.le).trans
                  (by rw [hD_eq, hM_eq, div_le_div_iff₀ (by positivity) hS_pos]; nlinarith))
        have h2 : -Real.log (x / M) ≤ 2 / (S : ℝ) := by
          rw [← Real.log_inv, inv_div]
          exact (Real.log_le_sub_one_of_pos (div_pos hM_pos hx_pos)).trans
            (by rw [div_sub_one hx_pos.ne']
                exact ((div_le_div_of_nonneg_right (show M - x ≤ D by dsimp only [M, D]; linarith [hx.1]) hx_pos.le).trans
                  (div_le_div_of_nonneg_left (by rw [hD_eq]; positivity) ha_pos hx.1)).trans
                  (by rw [hD_eq, ha_eq, div_le_div_iff₀ (by positivity) hS_pos]; nlinarith))
        exact abs_le.mpr ⟨by linarith, h1⟩
      have harg_le : |γ * Real.log (x / M)| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul him hlog_bound (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hS_pos.ne']; ring)
      have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos (γ * Real.log (x / M)) := by
        have hsq := Real.one_sub_sq_div_two_le_cos (x := γ * Real.log (x / M))
        have : (γ * Real.log (x / M)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) harg_le 2
        linarith
      have hmul_prod : (1 / 2 : ℝ) * (S + 1 : ℝ)⁻¹ ≤ x ^ (-(1 / 2 : ℝ)) * Real.cos (γ * Real.log (x / M)) := by
        rw [mul_comm (1 / 2 : ℝ)]; exact mul_le_mul hx_rpow hcos_lb (by norm_num) (Real.rpow_nonneg hx_pos.le _)
      rw [mul_comm _ (fejerTent a b x)]
      exact (mul_le_mul_of_nonneg_left hmul_prod hw_nn).trans_eq (mul_assoc _ _ _).symm
    have hlb_int : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * (S + 1 : ℝ)⁻¹ * fejerTent a b x) volume a b :=
      (continuous_const.mul (fejerTent_continuous a b)).intervalIntegrable a b
    have hre_int : IntervalIntegrable (fun x : ℝ => (z₀ * (((fejerTent a b x : ℝ) : ℂ) * (x : ℂ) ^ (ρ - 1))).re) volume a b :=
      (Complex.continuous_re.comp_continuousOn hint_c).intervalIntegrable
    have hint_mono := intervalIntegral.integral_mono_on hab.le hlb_int hre_int hpt_lb
    have hint_lb_val : ∫ x in a..b, (1 / 2 : ℝ) * (S + 1 : ℝ)⁻¹ * fejerTent a b x = (1 / 2 : ℝ) * (S + 1 : ℝ)⁻¹ * D := by
      rw [intervalIntegral.integral_const_mul, (fejerTent_props a b a hab).2.2.2.2.2]
    have hD_frac : (3 / 8 : ℝ) ≤ (1 / 2 : ℝ) * (S + 1 : ℝ)⁻¹ * D := by
      have hmul : (3 / 8 : ℝ) * (2 * ((S : ℝ) + 1)) ≤ D := by rw [hD_eq]; nlinarith
      refine (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((S : ℝ) + 1))).mpr hmul |>.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv_rev]; ring
    linarith [hre_le, hre_pull, hint_lb_val, hint_mono, hD_frac]
  refine ⟨hwidth, hlow_zero, fun Z => ?_⟩
  set Z_low := Z.filter (fun ρ => ρ.re = 1 / 2 ∧ |ρ.im| ≤ (S : ℝ) / 4)
  have hlb : (3 / 8 : ℝ) * (Z_low.card : ℝ) ≤ ∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ := by
    calc (3 / 8 : ℝ) * (Z_low.card : ℝ) = ∑ _ρ ∈ Z_low, (3 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ ρ ∈ Z_low, ‖fejerMellinTransform a b ρ‖ := Finset.sum_le_sum fun ρ hρ => hlow_zero ρ (Finset.mem_filter.mp hρ).2.1 (Finset.mem_filter.mp hρ).2.2
  have hfinal := hlb.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)
  refine ⟨hfinal,
    fun hcard => by have hcr : 3 * (S : ℝ) + 2 ≤ (Z_low.card : ℝ) := by { exact_mod_cast hcard }; linarith,
    fun hS5 hcard => by have hS5r : (5 : ℝ) ≤ (S : ℝ) := by { exact_mod_cast hS5 }; have hcr : 3 * (S : ℝ) ≤ (Z_low.card : ℝ) := by { exact_mod_cast hcard }; linarith⟩

-- ============================================================================
-- SECTION 3: GRH24 CRESCENT SAVINGS, SMOOTHED DENSITY & RH-GUARD-19b/19c
-- ============================================================================

/-- Finite Fejer-smoothed explicit-formula zero sum over `Z : Finset ℂ`. -/
noncomputable def fejerZeroShellSum (Z : Finset ℂ) (a b : ℝ) : ℂ := ∑ ρ ∈ Z, fejerMellinTransform a b ρ

/-- Classical Ingham zero-density exponent `A_Ingham(σ) = 3 / (2 - σ)`. -/
noncomputable def inghamExp (σ : ℝ) : ℝ := 3 / (2 - σ)

/-- Huxley (1972) zero-density exponent `A_Huxley = 12 / 5`. -/
noncomputable def huxleyExp : ℝ := 12 / 5

/-- Guth–Maynard (2024) zero-density exponent `A_GM = 30 / 13`. -/
noncomputable def guthMaynardExp : ℝ := 30 / 13

/-- Critical Density Hypothesis exponent `A_crit = 2`. -/
noncomputable def densityHypothesisExp : ℝ := 2

private theorem grh24_crescent_single {ρ : ℂ} {T : ℝ}
    (hmem : ρ ∈ riemannZetaZeros) (hSH : InSouthernHemisphere ρ) (hT : |ρ.im| ≤ T) :
    ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)) ∧ ρ.re < 1 - 1 / (8000 * Real.log (T + 3)) ∧
    (1 / 9000 : ℝ) ≤ ‖mobiusUnitDiskU ρ‖ ∧ ‖mobiusUnitDiskU ρ‖ ≤ 1 ∧ (1 / 2 < ρ.re → ‖mobiusUnitDiskU ρ‖ < 1) ∧
    (∀ {a : ℝ}, 1 < a → a ^ (ρ.re - 1) < a ^ (-(1 / (8000 * Real.log (T + 3)))) ∧ a ^ (-(1 / (8000 * Real.log (T + 3)))) < 1) := by
  have hz0 : riemannZeta ρ = 0 := mem_riemannZetaZeros.mp hmem
  have hlt_ρ : ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)) := by by_contra hge; exact riemannZeta_deLaValleePoussin_zero_free (not_lt.mp hge) hz0
  have hlog_ρ : 0 < Real.log (|ρ.im| + 3) := Real.log_pos (by linarith [abs_nonneg ρ.im])
  have hlog_le : Real.log (|ρ.im| + 3) ≤ Real.log (T + 3) := Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
  have hlog_T : 0 < Real.log (T + 3) := hlog_ρ.trans_le hlog_le
  have hdiv_le : 1 / (8000 * Real.log (T + 3)) ≤ 1 / (8000 * Real.log (|ρ.im| + 3)) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hlt_T : ρ.re < 1 - 1 / (8000 * Real.log (T + 3)) := lt_of_lt_of_le hlt_ρ (by linarith)
  obtain ⟨hne0, hns_le1, _⟩ := (southernHemisphere_iff_mobius_and_spectralAbsorber ρ).1 hSH
  have hu_le1 : ‖mobiusUnitDiskU ρ‖ ≤ 1 := by rw [Complex.normSq_eq_norm_sq] at hns_le1; nlinarith [norm_nonneg (mobiusUnitDiskU ρ)]
  have hu_off : 1 / 2 < ρ.re → ‖mobiusUnitDiskU ρ‖ < 1 := fun hgt => by
    have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hne0).2.2.2.mp hgt
    rw [Complex.normSq_eq_norm_sq] at hns; nlinarith [norm_nonneg (mobiusUnitDiskU ρ)]
  have hge_ball : (1 / 9000 : ℝ) ≤ ‖mobiusUnitDiskU ρ‖ := by
    rcases eq_or_lt_of_le hSH.1 with heq | hgt
    · have hns := (mobiusUnitInversion_criticalLine_iff_unitCircle hne0).2.2.1.mpr heq.symm
      rw [Complex.normSq_eq_norm_sq] at hns; have : ‖mobiusUnitDiskU ρ‖ = 1 := by nlinarith [norm_nonneg (mobiusUnitDiskU ρ)]
      linarith
    · by_contra hlt_9000
      have hu_norm := not_le.mp hlt_9000; have hu_lt1 : ‖mobiusUnitDiskU ρ‖ < 1 := hu_norm.trans (by norm_num)
      have hs_eq : (1 : ℂ) / (1 - mobiusUnitDiskU ρ) = ρ := by unfold mobiusUnitDiskU; field_simp [hne0]; ring
      obtain ⟨_, hre_strict, _, him_small⟩ := mobius_south_pole_re_im_bounds hu_lt1; rw [hs_eq] at hre_strict him_small
      have hu_ne0 : mobiusUnitDiskU ρ ≠ 0 := fun h => by
        have hρ1 : ρ = 1 := by rw [← hs_eq, h]; norm_num
        linarith [hSH.2, show ρ.re = 1 by rw [hρ1]; simp]
      have him_lt : |ρ.im| < 1 / 1000 := him_small (by linarith)
      have hexp_gt : (3001 / 1000 : ℝ) < Real.exp (9 / 8) := by
        have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
        have h3 : Real.exp (9 / 8) = Real.exp 1 * Real.exp (1 / 8) := by rw [← Real.exp_add]; congr 1; norm_num
        nlinarith
      have hlog_lt : Real.log (|ρ.im| + 3) < 9 / 8 := (Real.log_lt_log (by linarith [abs_nonneg ρ.im]) (by linarith)).trans_eq (Real.log_exp _)
      have h1m_lt : 1 - ρ.re < 1 / (8000 * Real.log (|ρ.im| + 3)) :=
        (hre_strict hu_ne0).trans (hu_norm.trans (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)))
      exact riemannZeta_deLaValleePoussin_zero_free (by linarith) hz0
  exact ⟨hlt_ρ, hlt_T, hge_ball, hu_le1, hu_off, fun {a} ha =>
    ⟨Real.rpow_lt_rpow_of_exponent_lt ha (by linarith), Real.rpow_lt_one_of_one_lt_of_neg ha (by rw [neg_lt_zero]; positivity)⟩⟩

/-- **`GRH28.3a` (`GRH24` de la Vallée Poussin Crescent Savings & Zero-Filter Invariance):** -/
theorem grh24_crescent_zero_exclusion_and_damping :
    (∀ {ρ : ℂ} {T : ℝ}, ρ ∈ riemannZetaZeros → InSouthernHemisphere ρ → |ρ.im| ≤ T →
      ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)) ∧ ρ.re < 1 - 1 / (8000 * Real.log (T + 3)) ∧
      (1 / 9000 : ℝ) ≤ ‖mobiusUnitDiskU ρ‖ ∧ ‖mobiusUnitDiskU ρ‖ ≤ 1 ∧ (1 / 2 < ρ.re → ‖mobiusUnitDiskU ρ‖ < 1) ∧
      (∀ {a : ℝ}, 1 < a → a ^ (ρ.re - 1) < a ^ (-(1 / (8000 * Real.log (T + 3)))) ∧ a ^ (-(1 / (8000 * Real.log (T + 3)))) < 1)) ∧
    (∀ (Z : Finset ℂ) (a b : ℝ), (∀ ρ ∈ Z, ρ ∈ riemannZetaZeros ∧ InSouthernHemisphere ρ) →
      Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3))) = Z ∧
      fejerZeroShellSum (Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3)))) a b = fejerZeroShellSum Z a b) := by
  refine ⟨fun h1 h2 h3 => grh24_crescent_single h1 h2 h3, fun Z a b hZ => ?_⟩
  have hfilt : Z.filter (fun ρ => ρ.re < 1 - 1 / (8000 * Real.log (|ρ.im| + 3))) = Z :=
    Finset.filter_true_of_mem fun ρ hρ => (grh24_crescent_single (hZ ρ hρ).1 (hZ ρ hρ).2 le_rfl).1
  exact ⟨hfilt, by rw [hfilt]⟩

private theorem sum_biUnion_le_sum_r1 {ι α : Type*} (s : Finset ι) (Z : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion Z, f x ≤ ∑ k ∈ s, ∑ x ∈ Z k, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    linarith [Finset.sum_union_inter (s₁ := Z k) (s₂ := t.biUnion Z) (f := f), Finset.sum_nonneg (s := Z k ∩ t.biUnion Z) fun x _ => hf x]

/-- **`GRH28.3b` (Unconditional Fejer Layered Truncation & Infinite Smoothed Dyadic Convergence):** -/
theorem smoothed_allZero_layered_truncation_and_tail_convergence :
    (∀ {ι : Type*} (slices : Finset ι) (Z : ι → Finset ℂ) (σ γ : ι → ℝ) {a b : ℝ}, 1 ≤ a → a < b →
      (∀ k ∈ slices, 0 ≤ γ k) → (∀ k ∈ slices, ∀ ρ ∈ Z k, InSouthernHemisphere ρ ∧ ρ.re ≤ σ k ∧ γ k ≤ |ρ.im|) →
      let D := (b - a) / 2; let δ := D / b
      ‖fejerZeroShellSum (slices.biUnion Z) a b‖ ≤ ∑ k ∈ slices, 9 * D * ((Z k).card : ℝ) * a ^ (σ k - 1) / (1 + γ k * δ) ^ 2) ∧
    (∀ {T₀ δ C σ A : ℝ}, 0 < T₀ → 0 < δ → 0 ≤ C → 0 ≤ σ → σ < 1 → 0 ≤ A → A * (1 - σ) < 2 →
      let term : ℕ → ℝ := fun j => C * (T₀ * (2 : ℝ) ^ j) ^ (A * (1 - σ)) / (1 + (T₀ * (2 : ℝ) ^ j) * δ) ^ 2
      let r : ℝ := (2 : ℝ) ^ (A * (1 - σ) - 2)
      0 < r ∧ r < 1 ∧ Summable term ∧ ∑' j : ℕ, term j ≤ (C / δ ^ 2) * T₀ ^ (A * (1 - σ) - 2) / (1 - r)) := by
  refine ⟨fun slices Z σ γ a b ha1 hab hγ_nn hZ_mem => ?_, fun {T₀ δ C σ A} hT₀ hδ hC hσ0 hσ1 hA hlt2 => ?_⟩
  · dsimp only; set D := (b - a) / 2; set δ := D / b; have ha_pos : 0 < a := by linarith
    have hδ_pos : 0 < δ := div_pos (by dsimp only [D]; linarith) (ha_pos.trans hab)
    refine (norm_sum_le _ _).trans ((sum_biUnion_le_sum_r1 slices Z _ fun _ => norm_nonneg _).trans (Finset.sum_le_sum fun k hk => ?_))
    have hterm_le : ∀ ρ ∈ Z k, ‖fejerMellinTransform a b ρ‖ ≤ 9 * D * a ^ (σ k - 1) / (1 + γ k * δ) ^ 2 := fun ρ hρ => by
      obtain ⟨hSH, hσk, hγk⟩ := hZ_mem k hk ρ hρ
      have hquad := (fejerMellinTransform_exact_and_quadratic_decay ha_pos hab (by linarith [hSH.1]) hSH.2.le).2.2.2
      have hden_le : (1 + γ k * δ) ^ 2 ≤ (1 + |ρ.im| * δ) ^ 2 := by
        have h1 : 0 ≤ 1 + γ k * δ := by positivity [hγ_nn k hk];
        have h2 := mul_le_mul_of_nonneg_right hγk hδ_pos.le; nlinarith
      exact hquad.trans (div_le_div₀ (by positivity [Real.rpow_nonneg ha_pos.le (σ k - 1)])
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) (by positivity)) (by positivity [hγ_nn k hk]) hden_le)
    calc ∑ ρ ∈ Z k, ‖fejerMellinTransform a b ρ‖ ≤ ∑ _ρ ∈ Z k, (9 * D * a ^ (σ k - 1) / (1 + γ k * δ) ^ 2) := Finset.sum_le_sum hterm_le
      _ = 9 * D * ((Z k).card : ℝ) * a ^ (σ k - 1) / (1 + γ k * δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · dsimp only; set α : ℝ := A * (1 - σ); set r : ℝ := (2 : ℝ) ^ (α - 2)
    set term : ℕ → ℝ := fun j => C * (T₀ * (2 : ℝ) ^ j) ^ α / (1 + (T₀ * (2 : ℝ) ^ j) * δ) ^ 2
    have hα_nn : 0 ≤ α := mul_nonneg hA (by linarith); have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    set K := (C / δ ^ 2) * T₀ ^ (α - 2)
    have hterm_le : ∀ j : ℕ, term j ≤ K * r ^ j := fun j => by
      have hTj_pos : 0 < T₀ * (2 : ℝ) ^ j := by positivity
      have hden_ge : (T₀ * (2 : ℝ) ^ j * δ) ^ 2 ≤ (1 + (T₀ * (2 : ℝ) ^ j) * δ) ^ 2 := by
        have : 0 ≤ (T₀ * (2 : ℝ) ^ j) * δ := by positivity;
        nlinarith
      have hpow_eq : (T₀ * (2 : ℝ) ^ j) ^ α / (T₀ * (2 : ℝ) ^ j) ^ 2 = T₀ ^ (α - 2) * r ^ j := by
        rw [← Real.rpow_two (T₀ * (2 : ℝ) ^ j), ← Real.rpow_sub hTj_pos, Real.mul_rpow hT₀.le (by positivity)]
        congr 1; dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ) ^ (α - 2)) j, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm (j : ℝ)]
      calc term j ≤ C * (T₀ * (2 : ℝ) ^ j) ^ α / (T₀ * (2 : ℝ) ^ j * δ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity [Real.rpow_nonneg hTj_pos.le α]) (by positivity) hden_ge
        _ = (C / δ ^ 2) * ((T₀ * (2 : ℝ) ^ j) ^ α / (T₀ * (2 : ℝ) ^ j) ^ 2) := by field_simp [hδ.ne', hTj_pos.ne']
        _ = K * r ^ j := by rw [hpow_eq]; dsimp only [K]; ring
    have hs_geom := (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left K
    have hs_term := Summable.of_nonneg_of_le (fun j => by dsimp only [term]; positivity [Real.rpow_nonneg (by positivity : 0 ≤ T₀ * (2 : ℝ) ^ j) α]) hterm_le hs_geom
    refine ⟨hr_pos, hr_lt1, hs_term, ?_⟩
    calc ∑' j : ℕ, term j ≤ ∑' j : ℕ, K * r ^ j := hs_term.tsum_le_tsum hterm_le hs_geom
      _ = K / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, div_eq_mul_inv]

/-- **`GRH28.3c` (Zero-Density Crossovers, `θ = 0.58` GM-Only Window & `RH-GUARD-19b`):** -/
theorem zeroDensity_crossovers_and_rh_guard19b :
    (∀ σ : ℝ, σ < 2 → ((inghamExp σ = guthMaynardExp ↔ σ = 7 / 10) ∧ (inghamExp σ ≤ guthMaynardExp ↔ σ ≤ 7 / 10) ∧
      (inghamExp σ = huxleyExp ↔ σ = 3 / 4) ∧ (inghamExp σ ≤ huxleyExp ↔ σ ≤ 3 / 4))) ∧
    (1 - (1 - (29 / 50 : ℝ)) * guthMaynardExp = 2 / 65 ∧ 1 - (1 - (29 / 50 : ℝ)) * huxleyExp = -1 / 125 ∧ 1 - (1 - (29 / 50 : ℝ)) * 3 = -13 / 50) ∧
    (∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 → inghamExp σ * (1 - σ) - 2 ≤ -1 ∧ huxleyExp * (1 - σ) - 2 ≤ -4 / 5 ∧
      guthMaynardExp * (1 - σ) - 2 ≤ -11 / 13 ∧ densityHypothesisExp * (1 - σ) - 2 ≤ -1) ∧
    ((min (inghamExp (7 / 10)) guthMaynardExp - 2) * (1 - 7 / 10) = 6 / 65 ∧ (min (inghamExp (3 / 4)) huxleyExp - 2) * (1 - 3 / 4) = 1 / 10 ∧
     (∀ σ : ℝ, (densityHypothesisExp - 2) * (1 - σ) = 0) ∧ (∀ S : ℕ, 2 ^ 100 ≤ S → Real.log (S : ℝ) < (S : ℝ) ^ (6 / 65 : ℝ))) := by
  refine ⟨fun σ hσ2 => ?_, ?_, fun σ hσ_lo hσ_hi => ?_, ?_⟩
  · have hden : 0 < 2 - σ := by linarith
    unfold inghamExp guthMaynardExp huxleyExp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [div_eq_iff hden.ne']; rw [div_le_iff₀ hden]; rw [div_eq_iff hden.ne']; rw [div_le_iff₀ hden]] <;> constructor <;> intro h <;> linarith
  · unfold guthMaynardExp huxleyExp; norm_num
  · have hden : 0 < 2 - σ := by linarith
    unfold inghamExp huxleyExp guthMaynardExp densityHypothesisExp
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    have hmul : 3 * (1 - σ) / (2 - σ) ≤ 1 := (div_le_one hden).mpr (by linarith)
    rw [div_mul_eq_mul_div]; linarith
  · refine ⟨by unfold inghamExp guthMaynardExp; norm_num, by unfold inghamExp huxleyExp; norm_num, fun σ => by unfold densityHypothesisExp; ring, fun S hS => ?_⟩
    have hS_ge : (2 : ℝ) ^ 100 ≤ (S : ℝ) := by exact_mod_cast hS
    have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
    set u : ℝ := (S : ℝ) ^ (3 / 65 : ℝ)
    have hu_ge22 : (22 : ℝ) ≤ u := by
      have h13 : (22 : ℝ) ^ 13 ≤ (2 : ℝ) ^ 60 := by norm_num
      have hpow_le : (22 : ℝ) ^ 65 ≤ (S : ℝ) ^ 3 := calc
        (22 : ℝ) ^ 65 = ((22 : ℝ) ^ 13) ^ 5 := by ring
        _ ≤ ((2 : ℝ) ^ 60) ^ 5 := pow_le_pow_left₀ (by positivity) h13 5
        _ = ((2 : ℝ) ^ 100) ^ 3 := by ring
        _ ≤ (S : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hS_ge 3
      have h65 : (22 : ℝ) ^ (65 : ℝ) ≤ (S : ℝ) ^ (3 : ℝ) := by exact_mod_cast hpow_le
      have hr1 : ((22 : ℝ) ^ (65 : ℝ)) ^ (1 / 65 : ℝ) = 22 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have hr2 : ((S : ℝ) ^ (3 : ℝ)) ^ (1 / 65 : ℝ) = u := by dsimp only [u]; rw [← Real.rpow_mul hS_pos.le]; norm_num
      rw [← hr1, ← hr2]; exact Real.rpow_le_rpow (by positivity) h65 (by norm_num)
    have hlog_eq : Real.log (S : ℝ) = (65 / 3 : ℝ) * Real.log u := by dsimp only [u]; rw [Real.log_rpow hS_pos]; ring
    have hlog_u : Real.log u < u := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hS_pos _)).trans_lt (by linarith)
    have hu_sq : u ^ 2 = (S : ℝ) ^ (6 / 65 : ℝ) := by dsimp only [u]; rw [← Real.rpow_natCast ((S : ℝ) ^ (3 / 65 : ℝ)) 2, ← Real.rpow_mul hS_pos.le]; norm_num
    nlinarith [mul_lt_mul_of_pos_left hlog_u (show (0 : ℝ) < 65 / 3 by norm_num)]

/-- **`RH-GUARD-19c` (`GRH24` de la Vallée Poussin Edge Obstruction, `c = 1/8000`):** -/
theorem rh_guard19c_grh24_edge_obstruction {x θ κ : ℝ} (hx : 4 ≤ x) (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hκ : 0 < κ) :
    let T : ℝ := x ^ (1 - θ); let σ_dvp : ℝ := 1 - 1 / (8000 * Real.log (T + 3))
    (0 < Real.exp (-κ / (8000 * (1 - θ))) ∧ Real.exp (-κ / (8000 * (1 - θ))) ≤ x ^ (-κ * (1 - σ_dvp))) ∧
    (θ = 1 / 2 → κ = 1 → (3999 / 4000 : ℝ) ≤ x ^ (-(1 - σ_dvp))) ∧
    (∀ B M : ℝ, 0 < B → ∃ x₀ : ℝ, 4 ≤ x₀ ∧ ∀ x' : ℝ, x₀ ≤ x' →
      M < (Real.log (x' ^ (1 - θ))) ^ B * x' ^ (-κ * (1 - (1 - 1 / (8000 * Real.log (x' ^ (1 - θ) + 3)))))) := by
  dsimp only; have h1mθ_pos : 0 < 1 - θ := by linarith
  have hedge : ∀ y : ℝ, 4 ≤ y → Real.exp (-κ / (8000 * (1 - θ))) ≤ y ^ (-κ * (1 - (1 - 1 / (8000 * Real.log (y ^ (1 - θ) + 3))))) := fun y hy => by
    have hy_pos : 0 < y := by linarith
    have hlogT_pos : 0 < Real.log (y ^ (1 - θ)) := Real.log_pos (Real.one_lt_rpow (by linarith) h1mθ_pos)
    have hlogT3_ge : Real.log (y ^ (1 - θ)) ≤ Real.log (y ^ (1 - θ) + 3) := Real.log_le_log (by positivity) (by linarith)
    have hlogT_eq : Real.log (y ^ (1 - θ)) = (1 - θ) * Real.log y := Real.log_rpow hy_pos _
    have hnum_le : κ * Real.log y / (8000 * Real.log (y ^ (1 - θ) + 3)) ≤ κ / (8000 * (1 - θ)) := by
      have hlogT3_pos : 0 < Real.log (y ^ (1 - θ) + 3) := hlogT_pos.trans_le hlogT3_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log y * (1 - θ) ≤ Real.log (y ^ (1 - θ) + 3) by linarith) hκ.le]
    rw [Real.rpow_def_of_pos hy_pos, show Real.log y * (-κ * (1 - (1 - 1 / (8000 * Real.log (y ^ (1 - θ) + 3))))) =
      -(κ * Real.log y / (8000 * Real.log (y ^ (1 - θ) + 3))) by ring]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hnum_le)
  refine ⟨⟨Real.exp_pos _, hedge x hx⟩, fun hθh hκ1 => ?_, fun B M hB => ?_⟩
  · subst hθh; subst hκ1; have h1 := hedge x hx; rw [neg_one_mul] at h1
    linarith [Real.add_one_le_exp (-1 / (8000 * (1 - (1 / 2 : ℝ))))]
  · set c_floor := Real.exp (-κ / (8000 * (1 - θ))); have hc_pos : 0 < c_floor := Real.exp_pos _
    set M_req := max 1 ((max M 0 + 1) / c_floor); set L_req := M_req ^ (1 / B); set T_req := Real.exp L_req
    refine ⟨max 4 (T_req ^ (1 / (1 - θ)) + 1), le_max_left _ _, fun x' hx' => ?_⟩
    have hx'4 : 4 ≤ x' := (le_max_left _ _).trans hx'; have hT_pos : 0 < T_req := Real.exp_pos _
    have hx'T : T_req ^ (1 / (1 - θ)) < x' := by have := (le_max_right (4 : ℝ) (T_req ^ (1 / (1 - θ)) + 1)).trans hx'; linarith
    have hT_lt : T_req < x' ^ (1 - θ) := by
      have hr : (T_req ^ (1 / (1 - θ))) ^ (1 - θ) = T_req := by rw [← Real.rpow_mul hT_pos.le, one_div_mul_cancel h1mθ_pos.ne', Real.rpow_one]
      rw [← hr]; exact Real.rpow_lt_rpow (Real.rpow_nonneg hT_pos.le _) hx'T h1mθ_pos
    have hlog_gt : L_req < Real.log (x' ^ (1 - θ)) := by rw [show L_req = Real.log T_req from (Real.log_exp L_req).symm]; exact Real.log_lt_log hT_pos hT_lt
    have hpow_gt : M_req < (Real.log (x' ^ (1 - θ))) ^ B := by
      have hM_req_ge1 : 1 ≤ M_req := le_max_left _ _
      have hr : L_req ^ B = M_req := by dsimp only [L_req]; rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hB.ne', Real.rpow_one]
      rw [← hr]; exact Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) hlog_gt hB
    have hstep1 := mul_lt_mul_of_pos_right hpow_gt hc_pos
    have hstep2 := mul_le_mul_of_nonneg_left (hedge x' hx'4) (by linarith [le_max_left (1 : ℝ) ((max M 0 + 1) / c_floor)])
    have hMc : max M 0 + 1 ≤ M_req * c_floor := (div_le_iff₀ hc_pos).mp (le_max_right _ _)
    linarith [le_max_left M 0]

end

#print axioms backlundMainTerm_nonneg_and_strictMono
#print axioms backlundMainTerm_dyadic_diff_and_bounds
#print axioms backlund_dyadic_inv_sq_summable_and_bound
#print axioms fejerShellWeight_bounds_and_support
#print axioms smoothedShellPrimeCountSum_le_primeCounting
#print axioms fejerMellinTransform_exact_and_quadratic_decay
#print axioms smoothed_ibp_eliminates_endpoint_jump
#print axioms rh_guard19a_fejer_low_zero_barrier
#print axioms grh24_crescent_zero_exclusion_and_damping
#print axioms smoothed_allZero_layered_truncation_and_tail_convergence
#print axioms zeroDensity_crossovers_and_rh_guard19b
#print axioms rh_guard19c_grh24_edge_obstruction

end ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
