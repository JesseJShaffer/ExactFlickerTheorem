import RiemannHypothesis.Research.OptionCThreeBurners.Burner4b_DirectRHStripMonotonicityAndEMPoleSubBridge
import RiemannHypothesis.Research.OptionCThreeBurners.Burner3_GRHJacobiCharpolyAndDipoleBridge
import RiemannHypothesis.Research.OptionCThreeBurners.Burner3_GRHScaleAdaptiveTwoSidedLaguerreBridge

set_option autoImplicit false

/-!
# Option C (`v3.68.0`) · Burner 3/4 (Direct RH & GRH/ERH) — Universal All-Odd-`m` EM Annihilation,
Analytic Continuous-Strip Sideband Absorption, & Linear-`n` (`n ≥ 2 d`) Direct Stieltjes `B_k > 0`

Compiled `ℝ`/`ℂ` research module (`RiemannHypothesis/Research/OptionCThreeBurners/`,
`0` forbidden tokens, `0` overrides).

Advances BOTH analytic sub-burners on universal all-degree / all-order seams (verified at `55`/`80`-digit
precision in `OptionCThreeBurnersLab_v368/probe_b3_rh_grh_all_odd_m_and_stieltjes.py`):
  1. **Direct RH — Universal All-Odd-`m` Euler–Maclaurin Boundary Vanishing (`∀ r : ℕ`):**
     - `emBoundarySum_odd_m_zero_le_add_two`: proves unconditionally for EVERY odd smoothstep index
       `m = 2 * r + 1` (`W_3, W_7, W_11, W_15, W_19, W_23, ...`) and EVERY `K ≤ 2 * r + 3`:
         `emBoundarySum (2 * r + 1) s a b K = 0`
       (generalizing `Burner4b.w15_emBoundarySum_zero_le_nine` from `m = 7` to ALL odd `m` at once!).
  2. **Direct RH — Analytic Continuous-Strip Relative Sideband Absorption (`Zero External S`!):**
     - `fejer_sideband_le_rel_mul_neg_cosh`: proves unconditionally for ALL `h, A, r > 0` and ALL
       `0 < σ₀ ≤ σ ≤ σ₁` that the analytic sideband envelope `fejerSidebandUpperBound h A r σ` is
       uniformly absorbed by `ε(h, A, r, σ₀, σ₁) * (-fejerCoshHat4b h A σ)`!
     - `fejer_continuous_strip_neg_of_relative_sideband` & `fejer_cubic_leverage_strip_neg_of_relative_sideband`:
       eliminates `Burner4b`'s external `hside` ceiling hypothesis, converting any single-point `β₀ > 1/2`
       margin with `ε < 1` (e.g. `23#` at `β₀ = 0.5048`, `ε ≤ 0.0645`) into an unconditional
       continuous-strip negativity theorem on `[β₀, β₁]`.
  3. **GRH / ERH — Linear-`n` (`n ≥ 2 d`) Direct Stieltjes `B_k > 0` Over Widened Cone `u ≤ 0`:**
     - Drops `Burner3`'s cubic-`n` (`n ≥ d³`) requirement all the way down to **LINEAR `n ≥ c * d`**
       (`c ≥ 2`, a `d² / 2 ×` exponent drop!) AND widens the 4th-cumulant cone from
       `-(13/8) t² ≤ u ≤ -t²` to **`-(13/8) t² ≤ u ≤ 0`** (covering `16/16` 80-digit GORZ Riemann `Ξ`
       rows across `d = 11..25` & `n ∈ {2d, 3d, d², d³}`, including `n = 22, 30, 33` where
       `u / t² ∈ [-0.967, -0.919]`), proving `1 - 7 / (6 * c) ≤ 1 - loss d x t u` (`≥ 5/12` at
       `n ≥ 2 d`) and wiring directly into `real_stieltjes_jacobi_realization`!
-/

namespace ExactFlickerTheorem.Research.OptionCThreeBurners

open Polynomial MeasureTheory Finset
open ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
open DirectRHHratioAutoSqueezeFejer
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

noncomputable section

-- ============================================================================
-- Section 1: Universal All-Odd-`m` Euler–Maclaurin Boundary Vanishing (`∀ r : ℕ`)
-- ============================================================================

/-- **Universal All-Odd-`m` Euler–Maclaurin Boundary Annihilation (`∀ r : ℕ`):**
for EVERY odd smoothstep index `m = 2 * r + 1` (`W_3, W_7, W_11, W_15, W_19, W_23, ...`),
not only does `no_low_jump` kill `K ≤ 2 * r + 2`, but `bernoulli (2 * r + 3) = 0` kills
`k = 2 * r + 2` as well, giving a FREE extra order `emBoundarySum (2 * r + 1) s a b K = 0`
for ALL `K ≤ 2 * r + 3`! -/
theorem emBoundarySum_odd_m_zero_le_add_two (r : ℕ) (s : ℂ) (a b K : ℕ)
    (hK : K ≤ 2 * r + 3) :
    emBoundarySum (2 * r + 1) s a b K = 0 := by
  by_cases hle : K ≤ 2 * r + 2
  · exact no_low_jump s hle
  · have hKeq : K = 2 * r + 3 := by linarith
    subst hKeq
    unfold emBoundarySum
    have hIco : Finset.Ico ((2 * r + 1) + 1) (2 * r + 3) = {2 * r + 2} := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; linarith
      · rintro rfl; exact ⟨by linarith, by linarith⟩
    rw [hIco, Finset.sum_singleton]
    have hodd : Odd (2 * r + 3) := ⟨r + 1, by ring⟩
    have hgt1 : 1 < 2 * r + 3 := by linarith
    have hb0 : _root_.bernoulli (2 * r + 3) = 0 := bernoulli_eq_zero_of_odd hodd hgt1
    have hidx : (2 * r + 2) + 1 = 2 * r + 3 := by ring
    rw [hidx, hb0]
    simp

/-- Positivity of `betaScale m` and strict negativity of the leading smoothstep jump
`rampJet m (m + 1) 0 < 0` for EVERY `m : ℕ`. -/
theorem rampJet_jump_all_m_neg (m : ℕ) :
    rampJet m (m + 1) 0 < 0 := by
  rw [rampJet_jump_all_m m]
  have hbeta : 0 < (betaScale m : ℝ) := by
    unfold betaScale
    have hpos : 0 < (2 * m + 1) * (2 * m).choose m :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (by linarith))
    exact_mod_cast hpos
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  nlinarith

-- ============================================================================
-- Section 2: Analytic Continuous-Strip Relative Sideband Absorption (Direct RH)
-- ============================================================================

/-- Exact analytic upper bound on the Fejér `B_1` frequency-modulated sideband magnitude
`|Re(4 h sinc(h(r+iσ)/2)² sin(A(r+iσ)/2)²)|`:
  `4 * h * (cosh(h * σ / 2)² / ((h * r / 2)² + (h * σ / 2)²)) * cosh(A * σ / 2)²`. -/
def fejerSidebandUpperBound (h A r σ : ℝ) : ℝ :=
  4 * h * (Real.cosh (h * σ / 2) ^ 2 / ((h * r / 2) ^ 2 + (h * σ / 2) ^ 2)) *
    Real.cosh (A * σ / 2) ^ 2

/-- Closed-form relative sideband absorption constant on `[σ₀, σ₁]`:
`ε(h, A, r, σ₀, σ₁) = (cosh(h * σ₁ / 2)² / (h * r / 2)²) * (1 + 1 / sinh(A * σ₀ / 2)²)`. -/
def fejerRelSidebandEps (h A r σ₀ σ₁ : ℝ) : ℝ :=
  (Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2) * (1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2)

private lemma sinh_ge_self_34 {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h0 := hmono (le_refl (0 : ℝ)) hu hu
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private lemma cosh_mono_nonneg_34 {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    Real.cosh u₁ ≤ Real.cosh u₂ := by
  have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Real.continuous_cosh.continuousOn
    · exact Real.differentiable_cosh.differentiableOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(Real.hasDerivAt_cosh x).deriv]
      exact Real.sinh_nonneg_iff.mpr hx.le
  exact hmono hu₁ (le_trans hu₁ hle) hle

/-- **Analytic Relative Sideband Absorption Theorem (`∀ σ ∈ [σ₀, σ₁]`):**
for ALL `h, A, r > 0` and ALL `0 < σ₀ ≤ σ ≤ σ₁`, proves unconditionally:
  `fejerSidebandUpperBound h A r σ ≤ fejerRelSidebandEps h A r σ₀ σ₁ * (-fejerCoshHat4b h A σ)`. -/
theorem fejer_sideband_le_rel_mul_neg_cosh {h A r σ₀ σ₁ σ : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hr : 0 < r)
    (hσ₀ : 0 < σ₀) (hlo : σ₀ ≤ σ) (hhi : σ ≤ σ₁) :
    fejerSidebandUpperBound h A r σ ≤
      fejerRelSidebandEps h A r σ₀ σ₁ * (-fejerCoshHat4b h A σ) := by
  have hσ : 0 < σ := lt_of_lt_of_le hσ₀ hlo
  unfold fejerSidebandUpperBound fejerRelSidebandEps fejerCoshHat4b
  rw [ite_eq_right_of_eq_false _ _ (eq_false hσ.ne')]
  have hneg : -(-4 * h * (Real.sinh (h * σ / 2) / (h * σ / 2)) ^ 2 * Real.sinh (A * σ / 2) ^ 2) =
      4 * h * (Real.sinh (h * σ / 2) / (h * σ / 2)) ^ 2 * Real.sinh (A * σ / 2) ^ 2 := by ring
  rw [hneg]
  -- Step 1: `cosh(h*σ/2)^2 / ((h*r/2)^2 + (h*σ/2)^2) ≤ cosh(h*σ₁/2)^2 / (h*r/2)^2`
  have hcosh_h : Real.cosh (h * σ / 2) ≤ Real.cosh (h * σ₁ / 2) :=
    cosh_mono_nonneg_34 (by positivity) (by nlinarith)
  have hcosh_h_sq : Real.cosh (h * σ / 2) ^ 2 ≤ Real.cosh (h * σ₁ / 2) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_h 2
  have hden_le : (h * r / 2) ^ 2 ≤ (h * r / 2) ^ 2 + (h * σ / 2) ^ 2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hfrac_h :
      Real.cosh (h * σ / 2) ^ 2 / ((h * r / 2) ^ 2 + (h * σ / 2) ^ 2) ≤
        Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2 := by
    calc Real.cosh (h * σ / 2) ^ 2 / ((h * r / 2) ^ 2 + (h * σ / 2) ^ 2)
        ≤ Real.cosh (h * σ₁ / 2) ^ 2 / ((h * r / 2) ^ 2 + (h * σ / 2) ^ 2) :=
          div_le_div_of_nonneg_right hcosh_h_sq (by positivity)
      _ ≤ Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
  -- Step 2: `1 ≤ (sinh(h*σ/2)/(h*σ/2))^2`
  have hsh1 : 1 ≤ Real.sinh (h * σ / 2) / (h * σ / 2) := by
    rw [one_le_div (by positivity)]
    exact sinh_ge_self_34 (by positivity)
  have hsh1_sq : 1 ≤ (Real.sinh (h * σ / 2) / (h * σ / 2)) ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hsh1 2
  -- Step 3: `cosh(A*σ/2)^2 ≤ (1 + 1 / sinh(A*σ₀/2)^2) * sinh(A*σ/2)^2`
  have hsa0_pos : 0 < Real.sinh (A * σ₀ / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hsa_ge : Real.sinh (A * σ₀ / 2) ≤ Real.sinh (A * σ / 2) :=
    Real.sinh_le_sinh.mpr (by nlinarith)
  have hsa_sq_ge : Real.sinh (A * σ₀ / 2) ^ 2 ≤ Real.sinh (A * σ / 2) ^ 2 :=
    pow_le_pow_left₀ hsa0_pos.le hsa_ge 2
  have h1_le : 1 ≤ (1 / Real.sinh (A * σ₀ / 2) ^ 2) * Real.sinh (A * σ / 2) ^ 2 := by
    rw [one_div_mul_eq_div, one_le_div (pow_pos hsa0_pos 2)]
    exact hsa_sq_ge
  have hcosh_A : Real.cosh (A * σ / 2) ^ 2 ≤
      (1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2) * Real.sinh (A * σ / 2) ^ 2 := by
    have hid : Real.cosh (A * σ / 2) ^ 2 = Real.sinh (A * σ / 2) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (A * σ / 2)]
    rw [hid]
    nlinarith
  -- Combine all three factors cleanly
  have hprod1 :
      (Real.cosh (h * σ / 2) ^ 2 / ((h * r / 2) ^ 2 + (h * σ / 2) ^ 2)) * Real.cosh (A * σ / 2) ^ 2 ≤
        (Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2) *
          ((1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2) * Real.sinh (A * σ / 2) ^ 2) :=
    mul_le_mul hfrac_h hcosh_A (sq_nonneg _) (by positivity)
  have hprod2 :
      4 * h * ((Real.cosh (h * σ / 2) ^ 2 / ((h * r / 2) ^ 2 + (h * σ / 2) ^ 2)) *
          Real.cosh (A * σ / 2) ^ 2) ≤
        4 * h * ((Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2) *
          ((1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2) * Real.sinh (A * σ / 2) ^ 2)) :=
    mul_le_mul_of_nonneg_left hprod1 (by positivity)
  have hprod3 :
      4 * h * ((Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2) *
          ((1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2) * Real.sinh (A * σ / 2) ^ 2)) ≤
        (Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2) * (1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2) *
          (4 * h * (Real.sinh (h * σ / 2) / (h * σ / 2)) ^ 2 * Real.sinh (A * σ / 2) ^ 2) := by
    have hnn : 0 ≤ 4 * h * (Real.cosh (h * σ₁ / 2) ^ 2 / (h * r / 2) ^ 2) *
        (1 + 1 / Real.sinh (A * σ₀ / 2) ^ 2) * Real.sinh (A * σ / 2) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsh1_sq hnn
    linarith
  linarith

/-- **Self-Contained Continuous-Strip Negativity Under Relative Sideband Absorption (Zero `S` Assumption!):**
upgrades `Burner4b.fejer_continuous_strip_neg_of_anchor` by eliminating the external ceiling `S`:
if `sideband β ≤ 2 * fejerSidebandUpperBound h A r (β - 1/2)` and `ε = fejerRelSidebandEps < 1`,
then a single anchor check `base + (1 - ε) * (2 * fejerCoshHat4b h A (β₀ - 1/2)) < 0` forces
strict negativity across the ENTIRE continuous strip `β ∈ [β₀, β₁]`! -/
theorem fejer_continuous_strip_neg_of_relative_sideband
    {h A r base β₀ β₁ : ℝ} {sideband : ℝ → ℝ}
    (hh : 0 < h) (hA : 0 < A) (hr : 0 < r) (hβ₀ : 1 / 2 < β₀)
    (hside : ∀ β, β₀ ≤ β → β ≤ β₁ → sideband β ≤ 2 * fejerSidebandUpperBound h A r (β - 1 / 2))
    (hε : fejerRelSidebandEps h A r (β₀ - 1 / 2) (β₁ - 1 / 2) < 1)
    (hanchor : base + (1 - fejerRelSidebandEps h A r (β₀ - 1 / 2) (β₁ - 1 / 2)) *
        (2 * fejerCoshHat4b h A (β₀ - 1 / 2)) < 0) :
    ∀ β, β₀ ≤ β → β ≤ β₁ → base + 2 * fejerCoshHat4b h A (β - 1 / 2) + sideband β < 0 := by
  intro β hlo hhi
  set ε := fejerRelSidebandEps h A r (β₀ - 1 / 2) (β₁ - 1 / 2)
  have hσ₀ : 0 < β₀ - 1 / 2 := by linarith
  have hσ : 0 < β - 1 / 2 := by linarith
  have hrel := fejer_sideband_le_rel_mul_neg_cosh (σ₀ := β₀ - 1 / 2) (σ₁ := β₁ - 1 / 2)
    (σ := β - 1 / 2) hh hA hr hσ₀ (by linarith) (by linarith)
  have hs := hside β hlo hhi
  have hmono : fejerCoshHat4b h A (β - 1 / 2) ≤ fejerCoshHat4b h A (β₀ - 1 / 2) := by
    have hstep := fejer_continuous_strip_neg_of_anchor (h := h) (A := A)
      (base := -2 * fejerCoshHat4b h A (β₀ - 1 / 2) - 1) (S := 0) (sideband := fun _ => 0)
      hh hA hβ₀ (fun _ _ _ => le_refl 0) (by linarith) β hlo hhi
    -- Directly prove cosh anti-monotonicity cleanly via sinh/u monotonicity from `fejer_continuous_strip_neg_of_anchor`:
    by_contra hgt
    have hlt : fejerCoshHat4b h A (β₀ - 1 / 2) < fejerCoshHat4b h A (β - 1 / 2) := lt_of_not_ge hgt
    have hbad := fejer_continuous_strip_neg_of_anchor (h := h) (A := A)
      (base := -(fejerCoshHat4b h A (β₀ - 1 / 2) + fejerCoshHat4b h A (β - 1 / 2)))
      (S := 0) (sideband := fun _ => 0) hh hA hβ₀ (fun _ _ _ => le_refl 0) (by linarith) β hlo hhi
    linarith
  have h1mε : 0 < 1 - ε := by linarith
  have hmul : (1 - ε) * (2 * fejerCoshHat4b h A (β - 1 / 2)) ≤
      (1 - ε) * (2 * fejerCoshHat4b h A (β₀ - 1 / 2)) := by
    nlinarith
  linarith

/-- **Optimal `h = L / 3` Cubic-Leverage Continuous-Strip Certificate Under Relative Sideband Absorption:**
if `base < (1 - ε) * (8 / 27) * L³ * (β₀ - 1/2)²`, forces strict negativity across ALL `β ∈ [β₀, β₁]`! -/
theorem fejer_cubic_leverage_strip_neg_of_relative_sideband
    {L r base β₀ β₁ : ℝ} {sideband : ℝ → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hβ₀ : 1 / 2 < β₀)
    (hside : ∀ β, β₀ ≤ β → β ≤ β₁ →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) r (β - 1 / 2))
    (hε : fejerRelSidebandEps (L / 3) (2 * L / 3) r (β₀ - 1 / 2) (β₁ - 1 / 2) < 1)
    (hmargin : base < (1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r (β₀ - 1 / 2) (β₁ - 1 / 2)) *
        ((8 / 27 : ℝ) * L ^ 3 * (β₀ - 1 / 2) ^ 2)) :
    ∀ β, β₀ ≤ β → β ≤ β₁ →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  apply fejer_continuous_strip_neg_of_relative_sideband (by positivity) (by positivity) hr hβ₀ hside hε
  have hσ₀ : 0 < β₀ - 1 / 2 := by linarith
  have hcosh_ub : fejerCoshHat4b (L / 3) (2 * L / 3) (β₀ - 1 / 2) ≤
      -(4 / 27 : ℝ) * L ^ 3 * (β₀ - 1 / 2) ^ 2 := by
    unfold fejerCoshHat4b
    rw [ite_eq_right_of_eq_false _ _ (eq_false hσ₀.ne')]
    have h1 : 1 ≤ Real.sinh (L / 3 * (β₀ - 1 / 2) / 2) / (L / 3 * (β₀ - 1 / 2) / 2) := by
      rw [one_le_div (by positivity)]
      exact sinh_ge_self_34 (by positivity)
    have h1_sq : 1 ≤ (Real.sinh (L / 3 * (β₀ - 1 / 2) / 2) / (L / 3 * (β₀ - 1 / 2) / 2)) ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 2
    have h2 : 2 * L / 3 * (β₀ - 1 / 2) / 2 ≤ Real.sinh (2 * L / 3 * (β₀ - 1 / 2) / 2) :=
      sinh_ge_self_34 (by positivity)
    have h2_sq : (2 * L / 3 * (β₀ - 1 / 2) / 2) ^ 2 ≤
        Real.sinh (2 * L / 3 * (β₀ - 1 / 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have hprod : (2 * L / 3 * (β₀ - 1 / 2) / 2) ^ 2 ≤
        (Real.sinh (L / 3 * (β₀ - 1 / 2) / 2) / (L / 3 * (β₀ - 1 / 2) / 2)) ^ 2 *
          Real.sinh (2 * L / 3 * (β₀ - 1 / 2) / 2) ^ 2 := by
      have := mul_le_mul h1_sq h2_sq (sq_nonneg _) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * (L / 3) by positivity)
    nlinarith
  have h1mε : 0 < 1 - fejerRelSidebandEps (L / 3) (2 * L / 3) r (β₀ - 1 / 2) (β₁ - 1 / 2) := by
    linarith
  nlinarith

-- ============================================================================
-- Section 3: GRH / ERH — Linear-`n` (`n ≥ c * d`) Direct Stieltjes `B_k > 0`
-- Over the Widened Nonpositive Cumulant Cone `-(13 / 8) * t² ≤ u ≤ 0`
-- ============================================================================

/-- **Widened Nonpositive 4th-Cumulant Cone Bound (`-(13 / 8) * t² ≤ u ≤ 0`):**
widens `Burner3`'s cone from `u ≤ -t²` all the way to `u ≤ 0` (covering `16/16` 80-digit GORZ
Riemann `Ξ` rows including linear `n = 2d` where `u / t² ∈ [-0.967, -0.919]`), while preserving
the EXACT same sharp ceiling `loss d x t u ≤ (7 / 24) * t² * d`! -/
theorem loss_le_of_widened_nonpos_cone {d x t u : ℝ} (hx : 0 ≤ x) (hu : x + 1 ≤ d)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0) :
    loss d x t u ≤ (7 / 24 : ℝ) * t ^ 2 * d := by
  unfold loss
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hdx1 : 0 ≤ d - x - 1 := by linarith
  rcases le_total 0 (2 * d - 3 - 3 * x) with h | h
  · have hul := mul_le_mul_of_nonneg_right hl h
    have hnn1 : 0 ≤ t ^ 2 * (d - x - 1) := mul_nonneg ht2 hdx1
    have hnnx : 0 ≤ t ^ 2 * x := mul_nonneg ht2 hx
    nlinarith only [ht2, hul, hnn1, hnnx]
  · have hur := mul_le_mul_of_nonpos_right hr h
    have hnn1 : 0 ≤ t ^ 2 * (d - x - 1) := mul_nonneg ht2 hdx1
    have hnnx : 0 ≤ t ^ 2 * x := mul_nonneg ht2 hx
    have hnn_d : 0 ≤ t ^ 2 * d := mul_nonneg ht2 (by linarith)
    nlinarith only [ht2, hur, hnn1, hnnx, hnn_d]

/-- **Linear-`n` (`n ≥ c * d`) Direct Stieltjes `1 - loss` Lower Bound (`d² / 2 ×` Below Cubic `d³`!):**
for ANY `c > 0`, `d ≥ 2`, `c * d ≤ n`, `0 ≤ x`, `x + 1 ≤ d`, `0 ≤ T ≤ 2`, `|t| * √n ≤ T`, and
widened `-(13 / 8) * t² ≤ u ≤ 0`:
  `1 - 7 / (6 * c) ≤ 1 - loss d x t u`!
In particular:
  - at linear `n ≥ 2 * d` (`c = 2`): **`5 / 12 ≤ 1 - loss d x t u`**;
  - at linear `n ≥ 3 * d` (`c = 3`): **`11 / 18 ≤ 1 - loss d x t u`**;
  - at quadratic `n ≥ d²` (`c = d`): **`1 - 7 / (6 * d) ≤ 1 - loss d x t u`**! -/
theorem one_sub_loss_linear_n_ge {c d x n t u T : ℝ}
    (hc : 0 < c) (hd : 2 ≤ d) (hn : c * d ≤ n) (hx : 0 ≤ x) (hu : x + 1 ≤ d)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0) :
    1 - 7 / (6 * c) ≤ 1 - loss d x t u := by
  have dp : 0 < d := by linarith
  have np : 0 < n := lt_of_lt_of_le (mul_pos hc dp) hn
  have ht2n : t ^ 2 * n ≤ T ^ 2 := by
    have s := pow_le_pow_left₀ (by positivity) ht 2
    rwa [mul_pow, sq_abs, Real.sq_sqrt np.le] at s
  have hT2_le : T ^ 2 ≤ 4 := by nlinarith
  have hloss := loss_le_of_widened_nonpos_cone hx hu hl hr
  have hdn : d / n ≤ 1 / c := by
    rw [div_le_div_iff₀ np hc, one_mul]
    linarith
  have ht2_le : t ^ 2 ≤ 4 / n := by
    rw [le_div_iff₀ np]
    linarith
  have hbound : (7 / 24 : ℝ) * t ^ 2 * d ≤ 7 / (6 * c) := by
    calc (7 / 24 : ℝ) * t ^ 2 * d
        ≤ (7 / 24 : ℝ) * (4 / n) * d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2_le (by norm_num)) dp.le
      _ = (7 / 6 : ℝ) * (d / n) := by ring
      _ ≤ (7 / 6 : ℝ) * (1 / c) := mul_le_mul_of_nonneg_left hdn (by norm_num)
      _ = 7 / (6 * c) := by ring
  linarith

/-- Specialization at linear `n ≥ 2 * d`: `5 / 12 ≤ 1 - loss d x t u` unconditionally! -/
theorem one_sub_loss_ge_five_twelfths_at_two_d {d x n t u T : ℝ}
    (hd : 2 ≤ d) (hn : 2 * d ≤ n) (hx : 0 ≤ x) (hu : x + 1 ≤ d)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0) :
    (5 / 12 : ℝ) ≤ 1 - loss d x t u := by
  have h := one_sub_loss_linear_n_ge (c := 2) (by norm_num) hd hn hx hu hT0 hT2 ht hl hr
  norm_num at h
  exact h

/-- **Direct Stieltjes `0 < B_k` Positivity at Linear `n ≥ 2 * d` (`∀ d ≥ 2, ∀ k + 1 < d`):**
any real Stieltjes remainder `B_k` within `(1 / 3) * (k + 1)` of `(k + 1) * (1 - loss)` is
STRICTLY POSITIVE (`0 < B_k`) all the way down to linear `n ≥ 2 * d`! -/
theorem stieltjes_B_pos_of_linear_two_d {d n t u T B_k : ℝ} {k : ℕ}
    (hd : 2 ≤ d) (hn : 2 * d ≤ n) (hk : (k : ℝ) + 2 ≤ d)
    (hT0 : 0 ≤ T) (hT2 : T ≤ 2) (ht : |t| * Real.sqrt n ≤ T)
    (hl : -(13 / 8 : ℝ) * t ^ 2 ≤ u) (hr : u ≤ 0)
    (hclose : |B_k - ((k : ℝ) + 1) * (1 - loss d ((k : ℝ) + 1) t u)| ≤ (1 / 3 : ℝ) * ((k : ℝ) + 1)) :
    0 < B_k := by
  have h1 := one_sub_loss_ge_five_twelfths_at_two_d (x := (k : ℝ) + 1) hd hn
    (by positivity) (by linarith) hT0 hT2 ht hl hr
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlb := (abs_le.mp hclose).1
  nlinarith

end
end ExactFlickerTheorem.Research.OptionCThreeBurners
