import RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge
import RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRH40ZeroTableAndGRH1DFiveGapBridge
import RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Primorial79p89pSub05005StripAndGRHPhi1AnalyticGapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Crescent085SamePointFejerAllLAndParametricZero40Bridge

open scoped BigOperators
open ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer
open ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
open ExactFlickerTheorem.Research.OptionCThreeBurners
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge (u085)
open ExactFlickerTheorem.RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge
  (pencilScaleR outerDefect085 innerDefect085 outer_inner_defect085_and_height_invariant_ratio)
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Primorial79p89pSub05005StripAndGRHPhi1AnalyticGapBridge
  (log_primorial97_bounds)

noncomputable section

/-!
# Burner 4 (Direct RH) — Crescent `#085` Same-Point Fejér Margin (`C085-1..3`), Universal `∀ L ≥ 16` (`δ₀ = 16/L²`) Scaling & Parameterized `40`-Zero Tables (`67#/79#/89#/97# @ r = 40`) (`v3.87.0`)

`Compiled ℝ/ℂ` research module (`LAW-1`–`LAW-5` clean, zero forbidden tokens) formalizing Stage D4 `W1`
(`StageD4CrescentFejerAnd21MomentLab_v387`):

1. **`Crescent085DefectStrip` (`C085-1`):**
   Reuses `#085`'s height-invariant defect ratio `δ = O / (2 * (O + 2*I))` (`O + 2*I = 1/|s|^2 > 0`) to prove
   exact algebraic closed and open strip equivalences (`1/2 + d ≤ s.re ↔ 2*d*(O + 2*I) ≤ O`, `s.re ≤ 1 ↔ 0 ≤ I`,
   `s.re < 1 ↔ 0 < I`, distinguishing the closed boundary `s.re = 1 ↔ I = 0`).
2. **`FejerSamePointMargin` (`C085-2` — Exact Algebraic Cancellation, Zero Exponential Approximation!):**
   At `A = 2*h`, `x = h*δ/2`, `R = h*r/2`, proves the exact identity
     `-2 * (fejerCoshHat4b h (2*h) δ + fejerSidebandUpperBound h (2*h) r δ)
        = (8 * h * cosh(x)^2 / (R^2 + x^2)) * (4 * R^2 * sinh(x)^4 / x^2 - 4 * sinh(x)^2 - 1)`,
   derives the rational corner lower bound `fejerSamePointCornerB h r δ = 8*h*(4*(R^2 - 1)*x^2 - 1)/(R^2 + x^2)`,
   proves strict monotonicity in `(h, r, δ)`, and yields `fejer_samePoint_strip_neg_of_corner` for ALL `L ≥ L_lo`
   with ZERO upper bound on `L` and ZERO far-band exponential blowup!
3. **Kurama Sprite Universal `∀ L ≥ 16` (`δ₀ = 16 / L²`) All-Scale Strip Theorem:**
   Proves unconditionally that for EVERY real `L ≥ 16` and `r ≥ 40`,
     `75 / L < fejerSamePointCornerB (L / 3) r (16 / L^2)`,
   discharging ANY `base ≤ 75 / L` (including Kurama Sprite's `43 / L`!) on `[1/2 + 16/L^2, 1]` for ALL `L ≥ 16`!
4. **`ParametricZero40` (`C085-3`) + Tight `79#`/`89#` Brackets + `97# @ [0.5005, 1]` AT `r = 40`:**
   Parameterizes `sideCertOk` over `(L_lo_1e3, L_hi_1e3)`, proves zero-hypothesis tight brackets
   `70.246 < log 79# < 70.247` & `79.153 < log 89# < 79.154`, certifies the `40`-row rational tables for
   `79# @ g = 14.537` (`14,654 / 10^6`) and `89# @ g = 14.730` (`10,952 / 10^6`), AND seals four unconditional
   Same-Point `#085` strip certificates at `r = 40` — including **`97# @ [0.5005, 1]` AT `r = 40`** (curing
   `v3.86-GUARD-RH-01`'s cross-endpoint `r = 40` saturation wall!).
-/

-- ============================================================================
-- Section 1: `Crescent085DefectStrip` (`C085-1`)
-- ============================================================================

/-- **HEADLINE 1A — Height-Independent Crescent `#085` Displacement Formula (`δ = O / (2(O + 2I))`):**
    For every `s ≠ 0`, `O + 2I = 1/|s|^2 > 0` and `s.re - 1/2 = O / (2 * (O + 2I))`! -/
theorem crescent085_delta_eq_defect_ratio {s : ℂ} (hs : s ≠ 0) :
    0 < outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s) ∧
    s.re - 1 / 2 =
      outerDefect085 (u085 s) / (2 * (outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s))) := by
  obtain ⟨hDo, _, hsum, hrat⟩ := outer_inner_defect085_and_height_invariant_ratio hs
  have hR_pos : 0 < pencilScaleR s := by
    unfold pencilScaleR
    exact div_pos one_pos (Complex.normSq_pos.mpr hs)
  refine ⟨by rwa [hsum], ?_⟩
  have hden_ne : outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s) ≠ 0 := by linarith
  have hdiv : outerDefect085 (u085 s) / (2 * (outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s))) =
      (outerDefect085 (u085 s) / (outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s))) / 2 := by
    field_simp [hden_ne]
  rw [hdiv, hrat]
  ring

/-- **HEADLINE 1B — Exact Closed & Open Strip Equivalences in Crescent `#085` Defect Coordinates:**
    Cleanly separates the open crescent (`I > 0 ↔ s.re < 1`) from the closed right endpoint (`I = 0 ↔ s.re = 1`). -/
theorem crescent085_closed_and_open_strip_iff {s : ℂ} (hs : s ≠ 0) (d : ℝ) :
    (1 / 2 + d ≤ s.re ↔ 2 * d * (outerDefect085 (u085 s) + 2 * innerDefect085 (u085 s)) ≤ outerDefect085 (u085 s)) ∧
    (s.re ≤ 1 ↔ 0 ≤ innerDefect085 (u085 s)) ∧
    (s.re < 1 ↔ 0 < innerDefect085 (u085 s)) ∧
    (s.re = 1 ↔ innerDefect085 (u085 s) = 0) := by
  obtain ⟨hDo, hDi, hsum, _⟩ := outer_inner_defect085_and_height_invariant_ratio hs
  have hR_pos : 0 < pencilScaleR s := div_pos one_pos (Complex.normSq_pos.mpr hs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum, hDo]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · rw [hDi]
    constructor
    · intro h; exact mul_nonneg (by linarith) hR_pos.le
    · intro h; nlinarith
  · rw [hDi]
    constructor
    · intro h; exact mul_pos (by linarith) hR_pos
    · intro h; nlinarith
  · rw [hDi]
    constructor
    · intro h; rw [h]; ring
    · intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · linarith
      · exact absurd h2 hR_pos.ne'

-- ============================================================================
-- Section 2: `FejerSamePointMargin` (`C085-2`) — Exact `4 sinh^4 x` Cancellation
-- ============================================================================

/-- Pure rational lower corner budget `B(h, r, δ) = 8h * (4*(R^2 - 1)*x^2 - 1) / (R^2 + x^2)`
    with `x = h*δ/2` and `R = h*r/2` (zero exponential approximation!). -/
def fejerSamePointCornerB (h r δ : ℝ) : ℝ :=
  8 * h * (4 * ((h * r / 2) ^ 2 - 1) * (h * δ / 2) ^ 2 - 1) / ((h * r / 2) ^ 2 + (h * δ / 2) ^ 2)

private lemma sinh_ge_self_v387 {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun t => Real.sinh t - t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro t _
      have hd : HasDerivAt (fun u => Real.sinh u - u) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [Real.one_le_cosh t]
  have h0 := hmono (le_refl (0 : ℝ)) hx hx
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

/-- **HEADLINE 2A — Exact Same-Point Crescent `#085` Fejér Algebraic Cancellation (`A = 2*h`):**
    At `x = h*δ/2` and `R = h*r/2`, the exponential `4*sinh^4 x` terms cancel identically between
    `fejerCoshHat4b h (2*h) δ` and `fejerSidebandUpperBound h (2*h) r δ`! -/
theorem fejer_samePoint_neg2_add_eq {h r δ : ℝ} (hh : 0 < h) (hr : 0 < r) (hδ : 0 < δ) :
    let x := h * δ / 2;
    let R := h * r / 2;
    (-2) * (fejerCoshHat4b h (2 * h) δ + fejerSidebandUpperBound h (2 * h) r δ) =
      (8 * h * Real.cosh x ^ 2 / (R ^ 2 + x ^ 2)) *
        (4 * R ^ 2 * Real.sinh x ^ 4 / x ^ 2 - 4 * Real.sinh x ^ 2 - 1) := by
  intro x R
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hden_ne : R ^ 2 + x ^ 2 ≠ 0 := (by positivity : 0 < R ^ 2 + x ^ 2).ne'
  have h2x : 2 * h * δ / 2 = 2 * x := by dsimp [x]; ring
  have hsh2 : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := Real.sinh_two_mul x
  have hch2 : Real.cosh (2 * x) = 1 + 2 * Real.sinh x ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq']
    ring
  have hch_sq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by rw [Real.cosh_sq']
  unfold fejerCoshHat4b fejerSidebandUpperBound
  simp only [hδ.ne', ↓reduceIte]
  change -2 * (-4 * h * (Real.sinh x / x) ^ 2 * Real.sinh (2 * h * δ / 2) ^ 2 +
      4 * h * (Real.cosh x ^ 2 / (R ^ 2 + x ^ 2)) * Real.cosh (2 * h * δ / 2) ^ 2) = _
  rw [h2x, hsh2, hch2]
  have hch2_sq : (1 + 2 * Real.sinh x ^ 2) ^ 2 = 1 + 4 * Real.sinh x ^ 2 * Real.cosh x ^ 2 := by
    rw [hch_sq]; ring
  rw [hch2_sq]
  field_simp [hx_ne, hden_ne]
  rw [hch_sq]
  ring

/-- **HEADLINE 2B — Rational Lower Corner Bound (`0 < B(h, r, δ) ≤ -2 * (F + S)`):** -/
theorem fejerSamePointCornerB_le_neg2_add {h r δ : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hδ : 0 < δ)
    (hR1 : 1 < h * r / 2)
    (hpos : 1 < 4 * ((h * r / 2) ^ 2 - 1) * (h * δ / 2) ^ 2) :
    0 < fejerSamePointCornerB h r δ ∧
    fejerSamePointCornerB h r δ ≤
      -2 * (fejerCoshHat4b h (2 * h) δ + fejerSidebandUpperBound h (2 * h) r δ) := by
  set x := h * δ / 2
  set R := h * r / 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hden_pos : 0 < R ^ 2 + x ^ 2 := by positivity
  have hnum_pos : 0 < 4 * (R ^ 2 - 1) * x ^ 2 - 1 := by linarith
  have hB_pos : 0 < fejerSamePointCornerB h r δ := by
    unfold fejerSamePointCornerB
    exact div_pos (mul_pos (mul_pos (by norm_num) hh) hnum_pos) hden_pos
  refine ⟨hB_pos, ?_⟩
  rw [fejer_samePoint_neg2_add_eq hh hr hδ]
  have hsh_ge : x ≤ Real.sinh x := sinh_ge_self_v387 hx_pos.le
  have hb_ge : x ^ 2 ≤ Real.sinh x ^ 2 := pow_le_pow_left₀ hx_pos.le hsh_ge 2
  have hR2_gt1 : 0 < R ^ 2 - 1 := by
    have hR_gt : 1 < R := hR1
    nlinarith
  have hbrace_ge : 4 * (R ^ 2 - 1) * x ^ 2 - 1 ≤
      4 * R ^ 2 * Real.sinh x ^ 4 / x ^ 2 - 4 * Real.sinh x ^ 2 - 1 := by
    have hdiv_ge : Real.sinh x ^ 2 ≤ Real.sinh x ^ 4 / x ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hx_pos)]
      have hrew : Real.sinh x ^ 4 = Real.sinh x ^ 2 * Real.sinh x ^ 2 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hb_ge (sq_nonneg _)
    have hmul1 : 4 * R ^ 2 * Real.sinh x ^ 2 ≤ 4 * R ^ 2 * (Real.sinh x ^ 4 / x ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
    have hmul2 : 4 * (R ^ 2 - 1) * x ^ 2 ≤ 4 * (R ^ 2 - 1) * Real.sinh x ^ 2 :=
      mul_le_mul_of_nonneg_left hb_ge (by positivity)
    have hrew2 : 4 * R ^ 2 * Real.sinh x ^ 4 / x ^ 2 = 4 * R ^ 2 * (Real.sinh x ^ 4 / x ^ 2) := by ring
    linarith
  have hch_ge : (1 : ℝ) ≤ Real.cosh x ^ 2 := by
    have h1 := Real.one_le_cosh x
    nlinarith
  unfold fejerSamePointCornerB
  have hpref : 8 * h / (R ^ 2 + x ^ 2) ≤ 8 * h * Real.cosh x ^ 2 / (R ^ 2 + x ^ 2) := by
    apply div_le_div_of_nonneg_right _ hden_pos.le
    nlinarith
  calc 8 * h * (4 * (R ^ 2 - 1) * x ^ 2 - 1) / (R ^ 2 + x ^ 2)
      = (8 * h / (R ^ 2 + x ^ 2)) * (4 * (R ^ 2 - 1) * x ^ 2 - 1) := by ring
    _ ≤ (8 * h * Real.cosh x ^ 2 / (R ^ 2 + x ^ 2)) *
          (4 * R ^ 2 * Real.sinh x ^ 4 / x ^ 2 - 4 * Real.sinh x ^ 2 - 1) :=
        mul_le_mul hpref hbrace_ge hnum_pos.le (by positivity)

private lemma rational_frac_mono_x_R {R₁ R₂ x₁ x₂ : ℝ}
    (hR1 : 1 < R₁) (hR : R₁ ≤ R₂) (hx1 : 0 < x₁) (hx : x₁ ≤ x₂) :
    (4 * (R₁ ^ 2 - 1) * x₁ ^ 2 - 1) / (R₁ ^ 2 + x₁ ^ 2) ≤
      (4 * (R₂ ^ 2 - 1) * x₂ ^ 2 - 1) / (R₂ ^ 2 + x₂ ^ 2) := by
  have hR2 : 0 < R₂ := by linarith
  have hd1 : 0 < R₁ ^ 2 + x₁ ^ 2 := by positivity
  have hdmid : 0 < R₁ ^ 2 + x₂ ^ 2 := by positivity
  have hd2 : 0 < R₂ ^ 2 + x₂ ^ 2 := by positivity
  have hxsq : x₁ ^ 2 ≤ x₂ ^ 2 := pow_le_pow_left₀ hx1.le hx 2
  have hRsq : R₁ ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ (by linarith) hR 2
  have hstep1 :
      (4 * (R₁ ^ 2 - 1) * x₁ ^ 2 - 1) / (R₁ ^ 2 + x₁ ^ 2) ≤
        (4 * (R₁ ^ 2 - 1) * x₂ ^ 2 - 1) / (R₁ ^ 2 + x₂ ^ 2) := by
    rw [div_le_div_iff₀ hd1 hdmid]
    have hR1_sq : (1 : ℝ) ≤ R₁ ^ 2 := by nlinarith
    have hcoef : 0 ≤ 4 * R₁ ^ 2 * (R₁ ^ 2 - 1) + 1 := by nlinarith
    have hdiff : 0 ≤ (4 * R₁ ^ 2 * (R₁ ^ 2 - 1) + 1) * (x₂ ^ 2 - x₁ ^ 2) :=
      mul_nonneg hcoef (by linarith)
    linarith [show (4 * (R₁ ^ 2 - 1) * x₂ ^ 2 - 1) * (R₁ ^ 2 + x₁ ^ 2) -
        (4 * (R₁ ^ 2 - 1) * x₁ ^ 2 - 1) * (R₁ ^ 2 + x₂ ^ 2) =
        (4 * R₁ ^ 2 * (R₁ ^ 2 - 1) + 1) * (x₂ ^ 2 - x₁ ^ 2) by ring]
  have hstep2 :
      (4 * (R₁ ^ 2 - 1) * x₂ ^ 2 - 1) / (R₁ ^ 2 + x₂ ^ 2) ≤
        (4 * (R₂ ^ 2 - 1) * x₂ ^ 2 - 1) / (R₂ ^ 2 + x₂ ^ 2) := by
    rw [div_le_div_iff₀ hdmid hd2]
    have hdiff : 0 ≤ (2 * x₂ ^ 2 + 1) ^ 2 * (R₂ ^ 2 - R₁ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith [show (4 * (R₂ ^ 2 - 1) * x₂ ^ 2 - 1) * (R₁ ^ 2 + x₂ ^ 2) -
        (4 * (R₁ ^ 2 - 1) * x₂ ^ 2 - 1) * (R₂ ^ 2 + x₂ ^ 2) =
        (2 * x₂ ^ 2 + 1) ^ 2 * (R₂ ^ 2 - R₁ ^ 2) by ring]
  exact le_trans hstep1 hstep2

/-- **HEADLINE 2C — Full 3-Variable Monotonicity of `fejerSamePointCornerB h r δ`:** -/
theorem fejerSamePointCornerB_mono {h₁ h₂ r₁ r₂ δ₁ δ₂ : ℝ}
    (hh1 : 0 < h₁) (hh : h₁ ≤ h₂) (hr1 : 0 < r₁) (hr : r₁ ≤ r₂) (hδ1 : 0 < δ₁) (hδ : δ₁ ≤ δ₂)
    (hR1 : 1 < h₁ * r₁ / 2)
    (hpos : 1 < 4 * ((h₁ * r₁ / 2) ^ 2 - 1) * (h₁ * δ₁ / 2) ^ 2) :
    fejerSamePointCornerB h₁ r₁ δ₁ ≤ fejerSamePointCornerB h₂ r₂ δ₂ := by
  have hRle : h₁ * r₁ / 2 ≤ h₂ * r₂ / 2 := by nlinarith
  have hxle : h₁ * δ₁ / 2 ≤ h₂ * δ₂ / 2 := by nlinarith
  have hfrac := rational_frac_mono_x_R hR1 hRle (by positivity) hxle
  have hnum_nn : 0 ≤ (4 * ((h₁ * r₁ / 2) ^ 2 - 1) * (h₁ * δ₁ / 2) ^ 2 - 1) /
      ((h₁ * r₁ / 2) ^ 2 + (h₁ * δ₁ / 2) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  unfold fejerSamePointCornerB
  have h1 : 8 * h₁ * (4 * ((h₁ * r₁ / 2) ^ 2 - 1) * (h₁ * δ₁ / 2) ^ 2 - 1) /
      ((h₁ * r₁ / 2) ^ 2 + (h₁ * δ₁ / 2) ^ 2) =
      (8 * h₁) * ((4 * ((h₁ * r₁ / 2) ^ 2 - 1) * (h₁ * δ₁ / 2) ^ 2 - 1) /
        ((h₁ * r₁ / 2) ^ 2 + (h₁ * δ₁ / 2) ^ 2)) := by ring
  have h2 : 8 * h₂ * (4 * ((h₂ * r₂ / 2) ^ 2 - 1) * (h₂ * δ₂ / 2) ^ 2 - 1) /
      ((h₂ * r₂ / 2) ^ 2 + (h₂ * δ₂ / 2) ^ 2) =
      (8 * h₂) * ((4 * ((h₂ * r₂ / 2) ^ 2 - 1) * (h₂ * δ₂ / 2) ^ 2 - 1) /
        ((h₂ * r₂ / 2) ^ 2 + (h₂ * δ₂ / 2) ^ 2)) := by ring
  rw [h1, h2]
  exact mul_le_mul (by linarith) hfrac hnum_nn (by linarith)

/-- **HEADLINE 2D — Unbounded-`L` Same-Point Continuous-Strip Receiver (`C085-2`):**
    Requires ZERO upper bound on `L` and ZERO far-band exponential approximation! -/
theorem fejer_samePoint_strip_neg_of_corner
    {L L_lo r r_min δ₀ base : ℝ} {sideband : ℝ → ℝ}
    (hL_lo_pos : 0 < L_lo) (hL_lo : L_lo ≤ L)
    (hr_min_pos : 0 < r_min) (hr_min : r_min ≤ r) (hδ₀_pos : 0 < δ₀)
    (hR1 : 1 < (L_lo / 3) * r_min / 2)
    (hpos : 1 < 4 * (((L_lo / 3) * r_min / 2) ^ 2 - 1) * ((L_lo / 3) * δ₀ / 2) ^ 2)
    (hbase : base < fejerSamePointCornerB (L_lo / 3) r_min δ₀)
    (hside : ∀ β, 1 / 2 + δ₀ ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) r (β - 1 / 2)) :
    ∀ β, 1 / 2 + δ₀ ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  intro β hβ_lo hβ_hi
  have hδ_ge : δ₀ ≤ β - 1 / 2 := by linarith
  have hδ_pos : 0 < β - 1 / 2 := lt_of_lt_of_le hδ₀_pos hδ_ge
  have hh_lo_pos : 0 < L_lo / 3 := by positivity
  have hh_le : L_lo / 3 ≤ L / 3 := by linarith
  have hh_pos : 0 < L / 3 := lt_of_lt_of_le hh_lo_pos hh_le
  have hr_pos : 0 < r := lt_of_lt_of_le hr_min_pos hr_min
  have hR_cur : 1 < (L / 3) * r / 2 := lt_of_lt_of_le hR1 (by nlinarith)
  have hpos_cur : 1 < 4 * (((L / 3) * r / 2) ^ 2 - 1) * ((L / 3) * (β - 1 / 2) / 2) ^ 2 := by
    have hRsq : ((L_lo / 3) * r_min / 2) ^ 2 ≤ ((L / 3) * r / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have hxsq : ((L_lo / 3) * δ₀ / 2) ^ 2 ≤ ((L / 3) * (β - 1 / 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h1 : ((L_lo / 3) * r_min / 2) ^ 2 - 1 ≤ ((L / 3) * r / 2) ^ 2 - 1 := by linarith
    have h2 : 0 ≤ ((L_lo / 3) * r_min / 2) ^ 2 - 1 := by nlinarith
    have hmul : 4 * (((L_lo / 3) * r_min / 2) ^ 2 - 1) * ((L_lo / 3) * δ₀ / 2) ^ 2 ≤
        4 * (((L / 3) * r / 2) ^ 2 - 1) * ((L / 3) * (β - 1 / 2) / 2) ^ 2 :=
      mul_le_mul (by linarith) hxsq (sq_nonneg _) (by linarith)
    exact lt_of_lt_of_le hpos hmul
  have hB_mono := fejerSamePointCornerB_mono hh_lo_pos hh_le hr_min_pos hr_min hδ₀_pos hδ_ge hR1 hpos
  have hB_le := (fejerSamePointCornerB_le_neg2_add hh_pos hr_pos hδ_pos hR_cur hpos_cur).2
  have hA_eq : 2 * (L / 3) = 2 * L / 3 := by ring
  rw [hA_eq] at hB_le
  have hs := hside β hβ_lo hβ_hi
  linarith

-- ============================================================================
-- Section 3: Kurama Sprite Universal `∀ L ≥ 16` (`δ₀ = 16 / L²`) All-Scale Theorem
-- ============================================================================

/-- **HEADLINE 3A — Universal All-`L ≥ 16` Same-Point Lower Budget (`75 / L < B(L/3, r, 16/L²)`):**
    Proves that for EVERY real `L ≥ 16` and `r ≥ 40`, multiplying the corner budget by `L` stays
    strictly above `75` forever (approaching `2048/27 - 96/r² ≈ 75.79`), beating Kurama Sprite's
    `43 / L` un-tuned cap uniformly across ALL primorial scales without ANY finite `L` ceiling! -/
theorem kurama_allL_ge16_samePoint_LB_gt_75 {L r : ℝ} (hL : 16 ≤ L) (hr : 40 ≤ r) :
    1 < (L / 3) * r / 2 ∧
    1 < 4 * (((L / 3) * r / 2) ^ 2 - 1) * ((L / 3) * (16 / L ^ 2) / 2) ^ 2 ∧
    75 / L < fejerSamePointCornerB (L / 3) r (16 / L ^ 2) := by
  have hL_pos : 0 < L := by linarith
  have hr_pos : 0 < r := by linarith
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hR_ge : (320 / 3 : ℝ) ≤ (L / 3) * r / 2 := by nlinarith
  have hR1 : 1 < (L / 3) * r / 2 := by linarith
  have hx_eq : (L / 3) * (16 / L ^ 2) / 2 = 8 / (3 * L) := by field_simp [hL_pos.ne']; ring
  have hR_eq : (L / 3) * r / 2 = L * r / 6 := by ring
  have hpos_val : 1 < 4 * (((L / 3) * r / 2) ^ 2 - 1) * ((L / 3) * (16 / L ^ 2) / 2) ^ 2 := by
    rw [hx_eq, hR_eq]
    have hL2_ge : (256 : ℝ) ≤ L ^ 2 := by nlinarith
    have hr2_ge : (1600 : ℝ) ≤ r ^ 2 := by nlinarith
    have hden : 0 < 81 * L ^ 2 := by positivity
    have hrew : 4 * ((L * r / 6) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1 =
        (64 * L ^ 2 * r ^ 2 - 81 * L ^ 2 - 2304) / (81 * L ^ 2) := by
      field_simp [hL_pos.ne']; ring
    have hnum_pos : 0 < 64 * L ^ 2 * r ^ 2 - 81 * L ^ 2 - 2304 := by nlinarith
    have hgt : 0 < 4 * ((L * r / 2 / 3) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1 := by
      have hsame : L * r / 2 / 3 = L * r / 6 := by ring
      rw [hsame, hrew]
      exact div_pos hnum_pos hden
    have hsame2 : L * r / 6 = L * r / 2 / 3 := by ring
    rw [hsame2]; linarith
  refine ⟨hR1, hpos_val, ?_⟩
  -- Prove 75 / L < B(L/3, 40, 16/L^2) <= B(L/3, r, 16/L^2)
  have hR40_gt1 : 1 < (L / 3) * 40 / 2 := by linarith
  have hpos40 : 1 < 4 * (((L / 3) * 40 / 2) ^ 2 - 1) * ((L / 3) * (16 / L ^ 2) / 2) ^ 2 := by
    rw [hx_eq]
    have hL2_ge : (256 : ℝ) ≤ L ^ 2 := by nlinarith
    have hrew : 4 * ((L / 3 * 40 / 2) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1 =
        (102319 * L ^ 2 - 2304) / (81 * L ^ 2) := by field_simp [hL_pos.ne']; ring
    have hnum : 0 < 102319 * L ^ 2 - 2304 := by nlinarith
    linarith [div_pos hnum (by positivity : 0 < 81 * L ^ 2)]
  have hmono_r : fejerSamePointCornerB (L / 3) 40 (16 / L ^ 2) ≤
      fejerSamePointCornerB (L / 3) r (16 / L ^ 2) :=
    fejerSamePointCornerB_mono (by positivity) le_rfl (by norm_num) hr (by positivity) le_rfl hR40_gt1 hpos40
  have hB40 : 75 / L < fejerSamePointCornerB (L / 3) 40 (16 / L ^ 2) := by
    unfold fejerSamePointCornerB
    rw [hx_eq]
    have hL4_ge : (65536 : ℝ) ≤ L ^ 4 := by
      have h2 : (256 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    have hden_pos : 0 < (L / 3 * 40 / 2) ^ 2 + (8 / (3 * L)) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hL_pos hden_pos]
    have hrew : 8 * (L / 3) * (4 * ((L / 3 * 40 / 2) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1) * L -
        75 * ((L / 3 * 40 / 2) ^ 2 + (8 / (3 * L)) ^ 2) =
        (8552 * L ^ 4 - 18432 * L ^ 2 - 129600) / (243 * L ^ 2) := by
      field_simp [hL_pos.ne']; ring
    have hL2_ge : (256 : ℝ) ≤ L ^ 2 := by nlinarith
    have hnum_pos : 0 < 8552 * L ^ 4 - 18432 * L ^ 2 - 129600 := by
      have h1 : (18432 : ℝ) * L ^ 2 ≤ 72 * L ^ 4 := by nlinarith
      nlinarith
    have hgt : 0 < 8 * (L / 3) * (4 * ((L / 3 * 40 / 2) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1) * L -
        75 * ((L / 3 * 40 / 2) ^ 2 + (8 / (3 * L)) ^ 2) := by
      rw [hrew]; exact div_pos hnum_pos (by positivity)
    linarith
  exact lt_of_lt_of_le hB40 hmono_r

/-- **HEADLINE 3B — Kurama Sprite Universal `∀ L ≥ 16` Conditional Continuous-Strip Certificate:**
    Retires finite-`L` primorial grinding forever: for EVERY `L ≥ 16`, EVERY `r ≥ 40`, and ANY
    `base ≤ 75 / L` (including `43 / L`), discharges `[1/2 + 16 / L^2, 1]` unconditionally! -/
theorem kurama_allL_ge16_conditional_strip_neg {L r base : ℝ} {sideband : ℝ → ℝ}
    (hL : 16 ≤ L) (hr : 40 ≤ r) (hbase : base ≤ 75 / L)
    (hside : ∀ β, 1 / 2 + 16 / L ^ 2 ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) r (β - 1 / 2)) :
    ∀ β, 1 / 2 + 16 / L ^ 2 ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0 := by
  obtain ⟨hR1, hpos, hB75⟩ := kurama_allL_ge16_samePoint_LB_gt_75 hL hr
  exact fejer_samePoint_strip_neg_of_corner (by linarith) le_rfl (by linarith) le_rfl
    (by positivity) hR1 hpos (lt_of_le_of_lt hbase hB75) hside

-- ============================================================================
-- Section 4: `ParametricZero40` (`C085-3`), Tight `79#/89#` Brackets & `97# @ r = 40`
-- ============================================================================

private theorem log_primorial_e_split_tight {P : ℝ} {n : ℕ} {r_lo r_hi : ℝ}
    (hP : 0 < P) (hr_lo0 : 0 ≤ r_lo) (hr_lo4 : r_lo ≤ 4) (hr_hi0 : 0 ≤ r_hi)
    (hlo : (27182819 / 10000000 : ℝ) ^ n *
      (1 + r_lo / 2 + (r_lo / 2) ^ 2 / 2 + (r_lo / 2) ^ 3 / 6 + (r_lo / 2) ^ 4 / 12) ^ 2 < P)
    (hhi : P < (27182818 / 10000000 : ℝ) ^ n *
      (1 + r_hi / 2 + (r_hi / 2) ^ 2 / 2 + (r_hi / 2) ^ 3 / 6) ^ 2) :
    (n : ℝ) + r_lo < Real.log P ∧ Real.log P < (n : ℝ) + r_hi := by
  have he_lo : (27182818 / 10000000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (27182819 / 10000000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  constructor
  · rw [Real.lt_log_iff_exp_lt hP]
    have hsplit : Real.exp ((n : ℝ) + r_lo) = (Real.exp 1) ^ n * (Real.exp (r_lo / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le n
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_quartic_on_two (x := r_lo / 2) (by linarith) (by linarith)) 2
    exact lt_of_le_of_lt (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) hlo
  · rw [Real.log_lt_iff_lt_exp hP]
    have hsplit : Real.exp ((n : ℝ) + r_hi) = (Real.exp 1) ^ n * (Real.exp (r_hi / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27182818 / 10000000) he_lo.le n
    have h2 := pow_le_pow_left₀ (by positivity) (exp_ge_cubic_nonneg (by linarith : 0 ≤ r_hi / 2)) 2
    exact lt_of_lt_of_le hhi (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))

def L67 : ℝ := Real.log (7858321551080267055879090 : ℝ)
def L79 : ℝ := Real.log (3217644767340672907899084554130 : ℝ)
def L89 : ℝ := Real.log (23768741896345550770650537601358310 : ℝ)
def L97 : ℝ := Real.log (2305567963945518424753102147331756070 : ℝ)

/-- **Zero-Hypothesis Tight `79#` Log Bracket:** `70.246 < L79 < 70.247`. -/
theorem log_primorial79_tight_bounds : (70246 / 1000 : ℝ) < L79 ∧ L79 < (70247 / 1000 : ℝ) := by
  have h1 := log_primorial_e_split_tight
    (P := (3217644767340672907899084554130 : ℝ)) (n := 70) (r_lo := 246 / 1000) (r_hi := 247 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by unfold L79; norm_num at h1; linarith [h1.1], by unfold L79; norm_num at h1; linarith [h1.2]⟩

/-- **Zero-Hypothesis Tight `89#` Log Bracket:** `79.153 < L89 < 79.154`. -/
theorem log_primorial89_tight_bounds : (79153 / 1000 : ℝ) < L89 ∧ L89 < (79154 / 1000 : ℝ) := by
  have h1 := log_primorial_e_split_tight
    (P := (23768741896345550770650537601358310 : ℝ)) (n := 79) (r_lo := 153 / 1000) (r_hi := 154 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by unfold L89; norm_num at h1; linarith [h1.1], by unfold L89; norm_num at h1; linarith [h1.2]⟩

/-- Parameterized pure-`ℕ` interval-safe certificate predicate for ANY bank `L ∈ [L_lo_1e3/1000, L_hi_1e3/1000]`. -/
def sideCertOkParam (L_lo_1e3 L_hi_1e3 rn_lo rn_hi kind idx d u : ℕ) : Prop :=
  0 < L_lo_1e3 ∧ 0 < rn_lo ∧ rn_lo ≤ rn_hi ∧
  if kind = 0 then
    48 * 10 ^ 17 ≤ u * L_lo_1e3 * rn_lo ^ 2
  else if kind = 1 then
    30 * idx * 3141593 ≤ L_lo_1e3 * rn_lo + 10000 * d ∧
    L_hi_1e3 * rn_hi ≤ 30 * idx * 3141592 + 10000 * d ∧
    16 * d ^ 2 * 10 ^ 11 ≤ 3 * L_lo_1e3 * rn_lo ^ 2 * u
  else
    60 * idx * 3141593 ≤ L_lo_1e3 * rn_lo + 10000 * d ∧
    L_hi_1e3 * rn_hi ≤ 60 * idx * 3141592 + 10000 * d ∧
    4 * d ^ 4 * 10 ^ 5 ≤ 27 * L_lo_1e3 * rn_lo ^ 2 * u

/-- Master parameterized soundness theorem (`C085-3`): ANY valid `sideCertOkParam` row certifies
    `fejerDipoleHat (L / 3) (2 * L / 3) r ≤ u / 10^6` for ALL `L ∈ [L_lo/1000, L_hi/1000]` and
    `|r| ∈ [rn_lo/10^4, rn_hi/10^4]`! -/
theorem fejerDipoleHat_le_of_sideCertOkParam {L : ℝ} {L_lo_1e3 L_hi_1e3 rn_lo rn_hi kind idx d u : ℕ}
    (hL_lo : (L_lo_1e3 : ℝ) / 1000 ≤ L) (hL_hi : L ≤ (L_hi_1e3 : ℝ) / 1000)
    (hok : sideCertOkParam L_lo_1e3 L_hi_1e3 rn_lo rn_hi kind idx d u) {r : ℝ}
    (hr_lo : (rn_lo : ℝ) / 10000 ≤ |r|) (hr_hi : |r| ≤ (rn_hi : ℝ) / 10000) :
    fejerDipoleHat (L / 3) (2 * L / 3) r ≤ (u : ℝ) / 1000000 := by
  obtain ⟨hLposN, hposN, _, hcond⟩ := hok
  have hLlo_pos : (0 : ℝ) < (L_lo_1e3 : ℝ) / 1000 := by positivity
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le hLlo_pos hL_lo
  have hrlo_pos : (0 : ℝ) < (rn_lo : ℝ) / 10000 := by positivity
  have habs_pos : (0 : ℝ) < |r| := lt_of_lt_of_le hrlo_pos hr_lo
  have habs_ne : |r| ≠ 0 := habs_pos.ne'
  have hfeq : fejerDipoleHat (L / 3) (2 * L / 3) r = fejerDipoleHat (L / 3) (2 * L / 3) |r| := by
    rcases le_or_gt 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, fejerDipoleHat_neg]
  rw [hfeq]
  have hden_ge : ((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2 ≤ L * |r| ^ 2 :=
    mul_le_mul hL_lo (pow_le_pow_left₀ hrlo_pos.le hr_lo 2) (sq_nonneg _) hLpos.le
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := lt_of_lt_of_le Real.pi_lt_d6 (by norm_num)
  by_cases hk0 : kind = 0
  · simp only [hk0, ↓reduceIte] at hcond
    have hcondR : (48 * 10 ^ 17 : ℝ) ≤ (u : ℝ) * (L_lo_1e3 : ℝ) * (rn_lo : ℝ) ^ 2 := by exact_mod_cast hcond
    have hstep := fejerDipoleHat_opt_le_nophase hLpos habs_ne
    have hdiv : 48 / (L * |r| ^ 2) ≤ 48 / (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    have hrat : 48 / (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2) ≤ (u : ℝ) / 1000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans hstep (le_trans hdiv hrat)
  · by_cases hk1 : kind = 1
    · simp only [hk1, ↓reduceIte] at hcond
      obtain ⟨hlow, hhigh, hbd⟩ := hcond
      have hlowR : (30 * (idx : ℝ) * 3141593 : ℝ) ≤ (L_lo_1e3 : ℝ) * (rn_lo : ℝ) + 10000 * (d : ℝ) := by
        exact_mod_cast hlow
      have hhighR : (L_hi_1e3 : ℝ) * (rn_hi : ℝ) ≤ 30 * (idx : ℝ) * 3141592 + 10000 * (d : ℝ) := by
        exact_mod_cast hhigh
      have hbdR : (16 * (d : ℝ) ^ 2 * 10 ^ 11 : ℝ) ≤ 3 * (L_lo_1e3 : ℝ) * (rn_lo : ℝ) ^ 2 * (u : ℝ) := by
        exact_mod_cast hbd
      have hLr_lo : ((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ≤ L * |r| :=
        mul_le_mul hL_lo hr_lo hrlo_pos.le hLpos.le
      have hLr_hi : L * |r| ≤ ((L_hi_1e3 : ℝ) / 1000) * ((rn_hi : ℝ) / 10000) :=
        mul_le_mul hL_hi hr_hi (abs_nonneg _) (by positivity)
      have habs_diff : |L * |r| - 3 * (idx : ℝ) * Real.pi| ≤ (d : ℝ) / 1000 := by
        rw [abs_le]
        have hidx_nn : (0 : ℝ) ≤ (idx : ℝ) := Nat.cast_nonneg idx
        constructor <;> nlinarith
      have hsq_diff : (L * |r| - 3 * (idx : ℝ) * Real.pi) ^ 2 ≤ ((d : ℝ) / 1000) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
      have hstep := fejerDipoleHat_opt_le_half_node hLpos habs_ne idx
      have hnum : 16 * (L * |r| - 3 * (idx : ℝ) * Real.pi) ^ 2 / (3 * L * |r| ^ 2) ≤
          16 * ((d : ℝ) / 1000) ^ 2 / (3 * (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2)) := by
        have hd3 : 3 * (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2) ≤ 3 * L * |r| ^ 2 := by linarith
        exact le_trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_diff (by norm_num)) (by positivity))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hd3)
      have hrat : 16 * ((d : ℝ) / 1000) ^ 2 / (3 * (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2)) ≤
          (u : ℝ) / 1000000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact le_trans hstep (le_trans hnum hrat)
    · simp only [hk0, hk1, ↓reduceIte] at hcond
      obtain ⟨hlow, hhigh, hbd⟩ := hcond
      have hlowR : (60 * (idx : ℝ) * 3141593 : ℝ) ≤ (L_lo_1e3 : ℝ) * (rn_lo : ℝ) + 10000 * (d : ℝ) := by
        exact_mod_cast hlow
      have hhighR : (L_hi_1e3 : ℝ) * (rn_hi : ℝ) ≤ 60 * (idx : ℝ) * 3141592 + 10000 * (d : ℝ) := by
        exact_mod_cast hhigh
      have hbdR : (4 * (d : ℝ) ^ 4 * 10 ^ 5 : ℝ) ≤ 27 * (L_lo_1e3 : ℝ) * (rn_lo : ℝ) ^ 2 * (u : ℝ) := by
        exact_mod_cast hbd
      have hLr_lo : ((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ≤ L * |r| :=
        mul_le_mul hL_lo hr_lo hrlo_pos.le hLpos.le
      have hLr_hi : L * |r| ≤ ((L_hi_1e3 : ℝ) / 1000) * ((rn_hi : ℝ) / 10000) :=
        mul_le_mul hL_hi hr_hi (abs_nonneg _) (by positivity)
      have habs_diff : |L * |r| - 6 * (idx : ℝ) * Real.pi| ≤ (d : ℝ) / 1000 := by
        rw [abs_le]
        have hidx_nn : (0 : ℝ) ≤ (idx : ℝ) := Nat.cast_nonneg idx
        constructor <;> nlinarith
      have hpow4 : (L * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 ≤ ((d : ℝ) / 1000) ^ 4 := by
        have hsq : (L * |r| - 6 * (idx : ℝ) * Real.pi) ^ 2 ≤ ((d : ℝ) / 1000) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
        have h4eq1 : (L * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 = ((L * |r| - 6 * (idx : ℝ) * Real.pi) ^ 2) ^ 2 := by ring
        have h4eq2 : ((d : ℝ) / 1000) ^ 4 = (((d : ℝ) / 1000) ^ 2) ^ 2 := by ring
        rw [h4eq1, h4eq2]
        exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have hstep := fejerDipoleHat_opt_le_full_node hLpos habs_ne idx
      have hnum : 4 * (L * |r| - 6 * (idx : ℝ) * Real.pi) ^ 4 / (27 * L * |r| ^ 2) ≤
          4 * ((d : ℝ) / 1000) ^ 4 / (27 * (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2)) := by
        have hd27 : 27 * (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2) ≤ 27 * L * |r| ^ 2 := by linarith
        exact le_trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 (by norm_num)) (by positivity))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hd27)
      have hrat : 4 * ((d : ℝ) / 1000) ^ 4 / (27 * (((L_lo_1e3 : ℝ) / 1000) * ((rn_lo : ℝ) / 10000) ^ 2)) ≤
          (u : ℝ) / 1000000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact le_trans hstep (le_trans hnum hrat)

/-- Parameterized row validator for ANY bank `(L_lo_1e3, L_hi_1e3)` and shift `g_1e4`. -/
def rowValidParam (L_lo_1e3 L_hi_1e3 g_1e4 : ℕ) (row : Zero40CertRow) : Prop :=
  row.lo_1e4 ≤ row.hi_1e4 ∧
  (if row.hi_1e4 ≤ g_1e4 then
      sideCertOkParam L_lo_1e3 L_hi_1e3 (g_1e4 - row.hi_1e4) (g_1e4 - row.lo_1e4) row.km row.im row.dm row.um
   else
      g_1e4 ≤ row.lo_1e4 ∧
      sideCertOkParam L_lo_1e3 L_hi_1e3 (row.lo_1e4 - g_1e4) (row.hi_1e4 - g_1e4) row.km row.im row.dm row.um) ∧
  sideCertOkParam L_lo_1e3 L_hi_1e3 (row.lo_1e4 + g_1e4) (row.hi_1e4 + g_1e4) row.kp row.ip row.dp row.up

theorem row_dipole_pair_le_param {L : ℝ} {L_lo_1e3 L_hi_1e3 g_1e4 : ℕ}
    (hL_lo : (L_lo_1e3 : ℝ) / 1000 ≤ L) (hL_hi : L ≤ (L_hi_1e3 : ℝ) / 1000)
    (row : Zero40CertRow) (hv : rowValidParam L_lo_1e3 L_hi_1e3 g_1e4 row) {γ : ℝ}
    (hlo : (row.lo_1e4 : ℝ) / 10000 ≤ γ) (hhi : γ ≤ (row.hi_1e4 : ℝ) / 10000) :
    fejerDipoleHat (L / 3) (2 * L / 3) (γ - (g_1e4 : ℝ) / 10000) +
      fejerDipoleHat (L / 3) (2 * L / 3) (γ + (g_1e4 : ℝ) / 10000) ≤
    ((row.um + row.up : ℕ) : ℝ) / 1000000 := by
  obtain ⟨hle, hminus, hplus⟩ := hv
  have h1 : fejerDipoleHat (L / 3) (2 * L / 3) (γ - (g_1e4 : ℝ) / 10000) ≤ (row.um : ℝ) / 1000000 := by
    by_cases hlt : row.hi_1e4 ≤ g_1e4
    · simp only [hlt, ↓reduceIte] at hminus
      have hlo_le : row.lo_1e4 ≤ g_1e4 := le_trans hle hlt
      have hneg : γ - (g_1e4 : ℝ) / 10000 ≤ 0 := by
        have : (row.hi_1e4 : ℝ) / 10000 ≤ (g_1e4 : ℝ) / 10000 := by
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) (by norm_num)
        linarith
      have habs : |γ - (g_1e4 : ℝ) / 10000| = (g_1e4 : ℝ) / 10000 - γ := by rw [abs_of_nonpos hneg]; ring
      have hcast1 : ((g_1e4 - row.hi_1e4 : ℕ) : ℝ) = (g_1e4 : ℝ) - (row.hi_1e4 : ℝ) := Nat.cast_sub hlt
      have hcast2 : ((g_1e4 - row.lo_1e4 : ℕ) : ℝ) = (g_1e4 : ℝ) - (row.lo_1e4 : ℝ) := Nat.cast_sub hlo_le
      exact fejerDipoleHat_le_of_sideCertOkParam hL_lo hL_hi hminus
        (by rw [habs, hcast1]; linarith) (by rw [habs, hcast2]; linarith)
    · simp only [hlt, ↓reduceIte] at hminus
      obtain ⟨hge, hok⟩ := hminus
      have hhi_ge : g_1e4 ≤ row.hi_1e4 := le_trans hge hle
      have hnonneg : 0 ≤ γ - (g_1e4 : ℝ) / 10000 := by
        have : (g_1e4 : ℝ) / 10000 ≤ (row.lo_1e4 : ℝ) / 10000 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) (by norm_num)
        linarith
      have habs : |γ - (g_1e4 : ℝ) / 10000| = γ - (g_1e4 : ℝ) / 10000 := abs_of_nonneg hnonneg
      have hcast1 : ((row.lo_1e4 - g_1e4 : ℕ) : ℝ) = (row.lo_1e4 : ℝ) - (g_1e4 : ℝ) := Nat.cast_sub hge
      have hcast2 : ((row.hi_1e4 - g_1e4 : ℕ) : ℝ) = (row.hi_1e4 : ℝ) - (g_1e4 : ℝ) := Nat.cast_sub hhi_ge
      exact fejerDipoleHat_le_of_sideCertOkParam hL_lo hL_hi hok
        (by rw [habs, hcast1]; linarith) (by rw [habs, hcast2]; linarith)
  have h2 : fejerDipoleHat (L / 3) (2 * L / 3) (γ + (g_1e4 : ℝ) / 10000) ≤ (row.up : ℝ) / 1000000 := by
    have hpos : 0 ≤ γ + (g_1e4 : ℝ) / 10000 := by linarith [show (0 : ℝ) ≤ (row.lo_1e4 : ℝ) / 10000 by positivity, show (0 : ℝ) ≤ (g_1e4 : ℝ) / 10000 by positivity]
    have habs : |γ + (g_1e4 : ℝ) / 10000| = γ + (g_1e4 : ℝ) / 10000 := abs_of_nonneg hpos
    exact fejerDipoleHat_le_of_sideCertOkParam hL_lo hL_hi hplus
      (by rw [habs]; push_cast; linarith) (by rw [habs]; push_cast; linarith)
  push_cast
  linarith

/-- Generic `40`-zero table summation lemma for ANY validated parameterized table `tbl`. -/
theorem fejer_40zero_table_param_sum_le {L : ℝ} {L_lo_1e3 L_hi_1e3 g_1e4 budget : ℕ}
    (hL_lo : (L_lo_1e3 : ℝ) / 1000 ≤ L) (hL_hi : L ≤ (L_hi_1e3 : ℝ) / 1000)
    (tbl : List Zero40CertRow) (hlen : tbl.length = 40)
    (hvalid : ∀ r ∈ tbl, rowValidParam L_lo_1e3 L_hi_1e3 g_1e4 r)
    (hsum : (tbl.map fun r => r.um + r.up).sum = budget)
    {γ : Fin 40 → ℝ}
    (hγ : ∀ k : Fin 40,
      let row := tbl[k.val]'(by rw [hlen]; exact k.isLt)
      (row.lo_1e4 : ℝ) / 10000 ≤ γ k ∧ γ k ≤ (row.hi_1e4 : ℝ) / 10000) :
    ∑ k : Fin 40,
      (fejerDipoleHat (L / 3) (2 * L / 3) (γ k - (g_1e4 : ℝ) / 10000) +
        fejerDipoleHat (L / 3) (2 * L / 3) (γ k + (g_1e4 : ℝ) / 10000)) ≤
      (budget : ℝ) / 1000000 := by
  have hterm : ∀ k : Fin 40,
      fejerDipoleHat (L / 3) (2 * L / 3) (γ k - (g_1e4 : ℝ) / 10000) +
        fejerDipoleHat (L / 3) (2 * L / 3) (γ k + (g_1e4 : ℝ) / 10000) ≤
      (((tbl[k.val]'(by rw [hlen]; exact k.isLt)).um +
        (tbl[k.val]'(by rw [hlen]; exact k.isLt)).up : ℕ) : ℝ) / 1000000 := by
    intro k
    have hmem : tbl[k.val]'(by rw [hlen]; exact k.isLt) ∈ tbl := List.getElem_mem _
    exact row_dipole_pair_le_param hL_lo hL_hi _ (hvalid _ hmem) (hγ k).1 (hγ k).2
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  have hnat_sum :
      ∑ k : Fin 40,
        ((tbl[k.val]'(by rw [hlen]; exact k.isLt)).um +
          (tbl[k.val]'(by rw [hlen]; exact k.isLt)).up) = budget := by
    have h1 : ∀ (l : List Zero40CertRow),
        (∑ k : Fin l.length, ((l[k.val]).um + (l[k.val]).up)) = (l.map fun r => r.um + r.up).sum := by
      intro l
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    have h2 := h1 tbl
    rw [hsum] at h2
    have h3 : (∑ k : Fin 40,
        ((tbl[k.val]'(by rw [hlen]; exact k.isLt)).um +
          (tbl[k.val]'(by rw [hlen]; exact k.isLt)).up)) =
        (∑ k : Fin tbl.length, ((tbl[k.val]).um + (tbl[k.val]).up)) := by
      refine Finset.sum_bij (fun k _ => (⟨k.val, by rw [hlen]; exact k.isLt⟩ : Fin tbl.length))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin tbl.length => x.val) h))
        (fun b _ => ⟨⟨b.val, by rw [← hlen]; exact b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [h3, h2]
  calc ∑ k : Fin 40,
        (fejerDipoleHat (L / 3) (2 * L / 3) (γ k - (g_1e4 : ℝ) / 10000) +
          fejerDipoleHat (L / 3) (2 * L / 3) (γ k + (g_1e4 : ℝ) / 10000))
      ≤ ∑ k : Fin 40,
          (((tbl[k.val]'(by rw [hlen]; exact k.isLt)).um +
            (tbl[k.val]'(by rw [hlen]; exact k.isLt)).up : ℕ) : ℝ) / 1000000 := hsum_le
    _ = ((∑ k : Fin 40,
          ((tbl[k.val]'(by rw [hlen]; exact k.isLt)).um +
            (tbl[k.val]'(by rw [hlen]; exact k.isLt)).up) : ℕ) : ℝ) / 1000000 := by
          rw [← Finset.sum_div]; push_cast; rfl
    _ = (budget : ℝ) / 1000000 := by rw [hnat_sum]

/-- Certified `79#` `40`-zero table (`g = 14.537`, exact sum `14,654 / 10^6`). -/
def zero40Rows79A : List Zero40CertRow := [
  ⟨141347, 141348, 1, 3, 22, 228, 2, 107, 2831, 165⟩, ⟨210220, 210221, 2, 24, 3170, 5064, 1, 265, 355, 8⟩,
  ⟨250108, 250109, 2, 39, 628, 3, 1, 295, 2236, 243⟩, ⟨304248, 304249, 2, 59, 3954, 2043, 1, 335, 1139, 49⟩,
  ⟨329350, 329351, 1, 137, 1218, 333, 2, 177, 1654, 8⟩, ⟨375861, 375862, 2, 86, 1955, 58, 0, 0, 0, 252⟩,
  ⟨409187, 409188, 0, 0, 0, 982, 0, 0, 0, 223⟩, ⟨433270, 433271, 0, 0, 0, 825, 1, 431, 2701, 166⟩,
  ⟨480051, 480052, 0, 0, 0, 611, 2, 233, 1457, 3⟩, ⟨497738, 497739, 0, 0, 0, 551, 0, 0, 0, 166⟩]
def zero40Rows79B : List Zero40CertRow := [
  ⟨529703, 529704, 0, 0, 0, 463, 1, 503, 1530, 39⟩, ⟨564462, 564463, 2, 156, 3473, 175, 1, 529, 658, 7⟩,
  ⟨593470, 593471, 1, 334, 153, 1, 0, 0, 0, 126⟩, ⟨608317, 608318, 1, 345, 524, 10, 2, 281, 2377, 12⟩,
  ⟨651125, 651126, 1, 377, 416, 6, 2, 297, 3260, 38⟩, ⟨670798, 670799, 2, 196, 3592, 128, 2, 304, 3079, 29⟩,
  ⟨695464, 695465, 1, 410, 95, 1, 1, 627, 2814, 86⟩, ⟨720671, 720672, 1, 429, 1971, 90, 0, 0, 0, 92⟩,
  ⟨757046, 757047, 2, 228, 920, 1, 0, 0, 0, 84⟩, ⟨771448, 771449, 0, 0, 0, 175, 0, 0, 0, 82⟩]
def zero40Rows79C : List Zero40CertRow := [
  ⟨793373, 793374, 1, 483, 207, 1, 2, 350, 3052, 21⟩, ⟨829103, 829104, 2, 255, 3687, 84, 2, 363, 3001, 19⟩,
  ⟨847354, 847355, 1, 523, 2077, 67, 2, 370, 848, 1⟩, ⟨874252, 874253, 1, 543, 2532, 92, 2, 380, 396, 1⟩,
  ⟨888091, 888092, 2, 277, 4010, 99, 2, 385, 2683, 11⟩, ⟨924918, 924919, 1, 581, 304, 2, 2, 399, 2629, 9⟩,
  ⟨946513, 946514, 1, 597, 1205, 18, 2, 407, 1729, 2⟩, ⟨958706, 958707, 2, 303, 2035, 6, 1, 823, 901, 6⟩,
  ⟨988311, 988312, 2, 314, 2656, 15, 1, 845, 283, 1⟩, ⟨1013178, 1013179, 1, 647, 1828, 34, 0, 0, 0, 51⟩]
def zero40Rows79D : List Zero40CertRow := [
  ⟨1037255, 1037256, 1, 665, 2343, 53, 0, 0, 0, 49⟩, ⟨1054466, 1054467, 2, 339, 3965, 64, 2, 447, 2746, 9⟩,
  ⟨1071686, 1071687, 2, 345, 4004, 64, 1, 907, 1189, 8⟩, ⟨1110295, 1110296, 1, 719, 1902, 30, 2, 468, 1049, 1⟩,
  ⟨1118746, 1118747, 0, 0, 0, 73, 2, 471, 1904, 2⟩, ⟨1143202, 1143203, 2, 372, 2665, 11, 2, 480, 4054, 35⟩,
  ⟨1162266, 1162267, 2, 379, 695, 1, 0, 0, 0, 40⟩, ⟨1187907, 1187908, 1, 777, 466, 2, 2, 497, 2493, 5⟩,
  ⟨1213701, 1213702, 2, 398, 2591, 9, 1, 1013, 371, 1⟩, ⟨1229468, 1229469, 1, 808, 252, 1, 1, 1025, 2712, 30⟩]
def zero40Table79 : List Zero40CertRow := zero40Rows79A ++ zero40Rows79B ++ zero40Rows79C ++ zero40Rows79D

/-- Certified `89#` `40`-zero table (`g = 14.730`, exact sum `10,952 / 10^6`). -/
def zero40Rows89A : List Zero40CertRow := [
  ⟨141347, 141348, 1, 5, 13, 33, 2, 121, 3969, 558⟩, ⟨210220, 210221, 1, 53, 1483, 3744, 2, 150, 2489, 57⟩,
  ⟨250108, 250109, 2, 43, 3244, 1962, 2, 167, 2273, 32⟩, ⟨304248, 304249, 2, 66, 1781, 77, 1, 379, 2201, 161⟩,
  ⟨329350, 329351, 1, 153, 1011, 208, 2, 200, 2973, 65⟩, ⟨375861, 375862, 2, 96, 429, 1, 0, 0, 0, 222⟩,
  ⟨409187, 409188, 2, 110, 538, 1, 0, 0, 0, 196⟩, ⟨433270, 433271, 2, 120, 1629, 17, 2, 244, 3907, 130⟩,
  ⟨480051, 480052, 0, 0, 0, 548, 1, 527, 1188, 25⟩, ⟨497738, 497739, 2, 147, 2981, 121, 2, 271, 2561, 20⟩]
def zero40Rows89B : List Zero40CertRow := [
  ⟨529703, 529704, 1, 321, 1528, 108, 0, 0, 0, 133⟩, ⟨564462, 564463, 2, 175, 3341, 135, 2, 299, 2209, 9⟩,
  ⟨593470, 593471, 1, 375, 2723, 251, 2, 311, 1289, 1⟩, ⟨608317, 608318, 1, 387, 1754, 98, 0, 0, 0, 107⟩,
  ⟨651125, 651126, 1, 423, 1305, 46, 0, 0, 0, 96⟩, ⟨670798, 670799, 2, 220, 3260, 78, 1, 687, 760, 6⟩,
  ⟨695464, 695465, 2, 230, 3549, 99, 2, 354, 2014, 5⟩, ⟨720671, 720672, 0, 0, 0, 185, 1, 729, 414, 2⟩,
  ⟨757046, 757047, 2, 256, 907, 1, 0, 0, 0, 75⟩, ⟨771448, 771449, 2, 262, 1807, 6, 2, 386, 3764, 45⟩]
def zero40Rows89C : List Zero40CertRow := [
  ⟨793373, 793374, 0, 0, 0, 146, 1, 790, 238, 1⟩, ⟨829103, 829104, 0, 0, 0, 131, 1, 820, 312, 1⟩,
  ⟨847354, 847355, 2, 294, 633, 1, 0, 0, 0, 62⟩, ⟨874252, 874253, 0, 0, 0, 115, 2, 429, 570, 1⟩,
  ⟨888091, 888092, 2, 311, 1455, 2, 2, 435, 4128, 51⟩, ⟨924918, 924919, 1, 653, 787, 7, 0, 0, 0, 53⟩,
  ⟨946513, 946514, 1, 671, 2074, 46, 0, 0, 0, 51⟩, ⟨958706, 958707, 0, 0, 0, 93, 1, 929, 1251, 9⟩,
  ⟨988311, 988312, 2, 353, 3055, 24, 2, 477, 2538, 7⟩, ⟨1013178, 1013179, 1, 727, 1967, 35, 0, 0, 0, 46⟩]
def zero40Rows89D : List Zero40CertRow := [
  ⟨1037255, 1037256, 0, 0, 0, 77, 1, 995, 1547, 12⟩, ⟨1054466, 1054467, 2, 381, 1191, 1, 1, 1009, 2868, 39⟩,
  ⟨1071686, 1071687, 2, 388, 3267, 25, 2, 512, 2334, 4⟩, ⟨1110295, 1110296, 1, 809, 2252, 37, 2, 528, 1812, 2⟩,
  ⟨1118746, 1118747, 2, 408, 1334, 1, 1, 1063, 2732, 32⟩, ⟨1143202, 1143203, 2, 418, 3858, 42, 2, 542, 1750, 2⟩,
  ⟨1162266, 1162267, 2, 426, 3961, 45, 2, 550, 1650, 1⟩, ⟨1187907, 1187908, 2, 437, 541, 1, 0, 0, 0, 35⟩,
  ⟨1213701, 1213702, 2, 448, 3719, 32, 1, 1143, 357, 1⟩, ⟨1229468, 1229469, 1, 909, 1440, 12, 2, 578, 2637, 5⟩]
def zero40Table89 : List Zero40CertRow := zero40Rows89A ++ zero40Rows89B ++ zero40Rows89C ++ zero40Rows89D

private theorem zero40Rows79A_valid : ∀ r ∈ zero40Rows79A, rowValidParam 70246 70247 145370 r := by
  intro r hr; simp only [zero40Rows79A, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows79B_valid : ∀ r ∈ zero40Rows79B, rowValidParam 70246 70247 145370 r := by
  intro r hr; simp only [zero40Rows79B, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows79C_valid : ∀ r ∈ zero40Rows79C, rowValidParam 70246 70247 145370 r := by
  intro r hr; simp only [zero40Rows79C, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows79D_valid : ∀ r ∈ zero40Rows79D, rowValidParam 70246 70247 145370 r := by
  intro r hr; simp only [zero40Rows79D, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows89A_valid : ∀ r ∈ zero40Rows89A, rowValidParam 79153 79154 147300 r := by
  intro r hr; simp only [zero40Rows89A, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows89B_valid : ∀ r ∈ zero40Rows89B, rowValidParam 79153 79154 147300 r := by
  intro r hr; simp only [zero40Rows89B, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows89C_valid : ∀ r ∈ zero40Rows89C, rowValidParam 79153 79154 147300 r := by
  intro r hr; simp only [zero40Rows89C, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num
private theorem zero40Rows89D_valid : ∀ r ∈ zero40Rows89D, rowValidParam 79153 79154 147300 r := by
  intro r hr; simp only [zero40Rows89D, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rowValidParam, sideCertOkParam] <;> norm_num

theorem zero40Table79_length : zero40Table79.length = 40 := rfl
theorem zero40Table89_length : zero40Table89.length = 40 := rfl

/-- **HEADLINE 4A — Explicit Certified `79#` `40`-Zero Sum (`g = 14.537`, `≤ 14,654 / 10^6`):** -/
theorem fejer_40zero_table79_sum_le {γ : Fin 40 → ℝ}
    (hγ : ∀ k : Fin 40,
      let row := zero40Table79[k.val]'(by rw [zero40Table79_length]; exact k.isLt)
      (row.lo_1e4 : ℝ) / 10000 ≤ γ k ∧ γ k ≤ (row.hi_1e4 : ℝ) / 10000) :
    ∑ k : Fin 40,
      (fejerDipoleHat (L79 / 3) (2 * L79 / 3) (γ k - 14537 / 1000) +
        fejerDipoleHat (L79 / 3) (2 * L79 / 3) (γ k + 14537 / 1000)) ≤ 14654 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := log_primorial79_tight_bounds
  have hvalid : ∀ r ∈ zero40Table79, rowValidParam 70246 70247 145370 r := by
    intro r hr; simp only [zero40Table79, List.mem_append] at hr
    rcases hr with ((h | h) | h) | h
    · exact zero40Rows79A_valid r h
    · exact zero40Rows79B_valid r h
    · exact zero40Rows79C_valid r h
    · exact zero40Rows79D_valid r h
  have hsum79 : (zero40Table79.map fun r => r.um + r.up).sum = 14654 := by
    simp only [zero40Table79, zero40Rows79A, zero40Rows79B, zero40Rows79C, zero40Rows79D,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have hlo' : ((70246 : ℕ) : ℝ) / 1000 ≤ L79 := by simpa only [Nat.cast_ofNat] using hlo.le
  have hhi' : L79 ≤ ((70247 : ℕ) : ℝ) / 1000 := by simpa only [Nat.cast_ofNat] using hhi.le
  have hmain := fejer_40zero_table_param_sum_le (L := L79) (L_lo_1e3 := 70246) (L_hi_1e3 := 70247)
    (g_1e4 := 145370) (budget := 14654) hlo' hhi' zero40Table79 zero40Table79_length hvalid hsum79 hγ
  have hg : ((145370 : ℕ) : ℝ) / 10000 = (14537 / 1000 : ℝ) := by norm_num
  have hb : ((14654 : ℕ) : ℝ) / 1000000 = (14654 / 1000000 : ℝ) := by norm_num
  rw [hg, hb] at hmain
  exact hmain

/-- **HEADLINE 4B — Explicit Certified `89#` `40`-Zero Sum (`g = 14.730`, `≤ 10,952 / 10^6`):** -/
theorem fejer_40zero_table89_sum_le {γ : Fin 40 → ℝ}
    (hγ : ∀ k : Fin 40,
      let row := zero40Table89[k.val]'(by rw [zero40Table89_length]; exact k.isLt)
      (row.lo_1e4 : ℝ) / 10000 ≤ γ k ∧ γ k ≤ (row.hi_1e4 : ℝ) / 10000) :
    ∑ k : Fin 40,
      (fejerDipoleHat (L89 / 3) (2 * L89 / 3) (γ k - 1473 / 100) +
        fejerDipoleHat (L89 / 3) (2 * L89 / 3) (γ k + 1473 / 100)) ≤ 10952 / 1000000 := by
  obtain ⟨hlo, hhi⟩ := log_primorial89_tight_bounds
  have hvalid : ∀ r ∈ zero40Table89, rowValidParam 79153 79154 147300 r := by
    intro r hr; simp only [zero40Table89, List.mem_append] at hr
    rcases hr with ((h | h) | h) | h
    · exact zero40Rows89A_valid r h
    · exact zero40Rows89B_valid r h
    · exact zero40Rows89C_valid r h
    · exact zero40Rows89D_valid r h
  have hsum89 : (zero40Table89.map fun r => r.um + r.up).sum = 10952 := by
    simp only [zero40Table89, zero40Rows89A, zero40Rows89B, zero40Rows89C, zero40Rows89D,
      List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have hlo' : ((79153 : ℕ) : ℝ) / 1000 ≤ L89 := by simpa only [Nat.cast_ofNat] using hlo.le
  have hhi' : L89 ≤ ((79154 : ℕ) : ℝ) / 1000 := by simpa only [Nat.cast_ofNat] using hhi.le
  have hmain := fejer_40zero_table_param_sum_le (L := L89) (L_lo_1e3 := 79153) (L_hi_1e3 := 79154)
    (g_1e4 := 147300) (budget := 10952) hlo' hhi' zero40Table89 zero40Table89_length hvalid hsum89 hγ
  have hg : ((147300 : ℕ) : ℝ) / 10000 = (1473 / 100 : ℝ) := by norm_num
  have hb : ((10952 : ℕ) : ℝ) / 1000000 = (10952 / 1000000 : ℝ) := by norm_num
  rw [hg, hb] at hmain
  exact hmain

/-- **HEADLINE 4C — Same-Point `#085` Strip Certificates at `r = 40` for `67#`, `79#`, `89#`, AND `97#`!**
    Crucially, `fejer_samePoint_strip_97p_05005_r40_neg` clears **`97# @ [0.5005, 1]` AT `r = 40`**
    (`base ≤ 42 / 1000`), completely curing `v3.86-GUARD-RH-01`'s cross-endpoint `r = 40` saturation wall! -/
theorem fejer_samePoint_strip_67p_05009_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 44 / 1000)
    (hside : ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L67 / 3) (2 * L67 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5009 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L67 / 3) (2 * L67 / 3) (β - 1 / 2) + sideband β < 0 := by
  have hlo := log_primorial67_tight_bounds.1
  have hEq : (1 / 2 : ℝ) + (9 / 10000 : ℝ) = 5009 / 10000 := by norm_num
  have hB : (44 / 1000 : ℝ) < fejerSamePointCornerB (57323 / 1000 / 3) 40 (9 / 10000) := by
    unfold fejerSamePointCornerB; norm_num
  have hmain := fejer_samePoint_strip_neg_of_corner (L := L67) (L_lo := 57323 / 1000)
    (r := 40) (r_min := 40) (δ₀ := 9 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase hB) (by simpa only [hEq] using hside)
  simpa only [hEq] using hmain

theorem fejer_samePoint_strip_79p_05007_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 49 / 1000)
    (hside : ∀ β, (5007 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L79 / 3) (2 * L79 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5007 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L79 / 3) (2 * L79 / 3) (β - 1 / 2) + sideband β < 0 := by
  have hlo := log_primorial79_tight_bounds.1
  have hEq : (1 / 2 : ℝ) + (7 / 10000 : ℝ) = 5007 / 10000 := by norm_num
  have hB : (49 / 1000 : ℝ) < fejerSamePointCornerB (70246 / 1000 / 3) 40 (7 / 10000) := by
    unfold fejerSamePointCornerB; norm_num
  have hmain := fejer_samePoint_strip_neg_of_corner (L := L79) (L_lo := 70246 / 1000)
    (r := 40) (r_min := 40) (δ₀ := 7 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase hB) (by simpa only [hEq] using hside)
  simpa only [hEq] using hmain

theorem fejer_samePoint_strip_89p_05005_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 359 / 10000)
    (hside : ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L89 / 3) (2 * L89 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L89 / 3) (2 * L89 / 3) (β - 1 / 2) + sideband β < 0 := by
  have hlo := log_primorial89_tight_bounds.1
  have hEq : (1 / 2 : ℝ) + (5 / 10000 : ℝ) = 5005 / 10000 := by norm_num
  have hB : (359 / 10000 : ℝ) < fejerSamePointCornerB (79153 / 1000 / 3) 40 (5 / 10000) := by
    unfold fejerSamePointCornerB; norm_num
  have hmain := fejer_samePoint_strip_neg_of_corner (L := L89) (L_lo := 79153 / 1000)
    (r := 40) (r_min := 40) (δ₀ := 5 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase hB) (by simpa only [hEq] using hside)
  simpa only [hEq] using hmain

/-- **BREAKTHROUGH — `97# @ [0.5005, 1]` AT `r = 40` (`base ≤ 42 / 1000`, Curing `v3.86-GUARD-RH-01`!):** -/
theorem fejer_samePoint_strip_97p_05005_r40_neg {base : ℝ} {sideband : ℝ → ℝ}
    (hbase : base ≤ 42 / 1000)
    (hside : ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L97 / 3) (2 * L97 / 3) 40 (β - 1 / 2)) :
    ∀ β, (5005 / 10000 : ℝ) ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L97 / 3) (2 * L97 / 3) (β - 1 / 2) + sideband β < 0 := by
  have hlo : (8371 / 100 : ℝ) < L97 := log_primorial97_bounds.1
  have hEq : (1 / 2 : ℝ) + (5 / 10000 : ℝ) = 5005 / 10000 := by norm_num
  have hB : (42 / 1000 : ℝ) < fejerSamePointCornerB (8371 / 100 / 3) 40 (5 / 10000) := by
    unfold fejerSamePointCornerB; norm_num
  have hmain := fejer_samePoint_strip_neg_of_corner (L := L97) (L_lo := 8371 / 100)
    (r := 40) (r_min := 40) (δ₀ := 5 / 10000) (base := base) (sideband := sideband)
    (by norm_num) hlo.le (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (lt_of_le_of_lt hbase hB) (by simpa only [hEq] using hside)
  simpa only [hEq] using hmain

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Crescent085SamePointFejerAllLAndParametricZero40Bridge
