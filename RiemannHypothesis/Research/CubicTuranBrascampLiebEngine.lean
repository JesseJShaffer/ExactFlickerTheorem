module

public import RiemannHypothesis.Research.CubicJensenHyperbolicityBridge
public import RiemannHypothesis.Research.PolyaChebyshevMomentEngine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.CubicJensenHyperbolicityBridge

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH7d.1`): EXACT TURÁN-DEFICIT CUBIC FACTORIZATION &
--                        DEFICIT-JUMP EQUIVALENCE (`|1/√ε_{n+1} - 1/√ε_n| ≤ 1`)
-- ============================================================================

/-- Turán ratio `r_n(γ) = γ_n * γ_{n+2} / γ_{n+1}^2`. -/
noncomputable def turanRatio (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  γ n * γ (n + 2) / γ (n + 1) ^ 2

/-- Turán deficit `ε_n(γ) = 1 - r_n(γ)` (strictly positive when degree-2 Turán holds strictly). -/
noncomputable def turanDeficit (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - turanRatio γ n

/-- **`GRH7d.1` (Exact Turán-Deficit Factorization & Deficit-Jump Cubic Hyperbolicity Equivalence):**
    For any strictly positive sequence `γ : ℕ → ℝ` with strictly positive Turán deficits
    `ε_n = 1 - γ_n γ_{n+2} / γ_{n+1}^2 ∈ (0, 1)` and `ε_{n+1} ∈ (0, 1)`:
    1. Exact algebraic factorization:
       `jensenCubicDisc γ n = γ (n + 1)^2 * γ (n + 2)^2 * (4 ε_n ε_{n+1} - (ε_n + ε_{n+1} - ε_n ε_{n+1})^2)`;
    2. Exact hyperbolicity equivalence:
       `IsHyperbolicRealPoly (jensenPoly γ 3 n) ↔ |1 / √ε_{n+1} - 1 / √ε_n| ≤ 1`;
    3. Certified two-sided interval corollary: if `0 < L0 ≤ ε_n ≤ U0 < 1` and `0 < L1 ≤ ε_{n+1} ≤ U1 < 1`
       with `1 / √L1 - 1 / √U0 ≤ 1` and `1 / √L0 - 1 / √U1 ≤ 1`, then `jensenPoly γ 3 n` is hyperbolic. -/
theorem jensenPoly_deg3_hyperbolic_iff_turan_deficit_jump
    {γ : ℕ → ℝ} {n : ℕ}
    (hg0 : 0 < γ n) (hg1 : 0 < γ (n + 1)) (hg2 : 0 < γ (n + 2)) (hg3 : 0 < γ (n + 3))
    (hε0 : 0 < turanDeficit γ n) (hε1 : 0 < turanDeficit γ (n + 1)) :
    jensenCubicDisc γ n =
      γ (n + 1) ^ 2 * γ (n + 2) ^ 2 *
        (4 * turanDeficit γ n * turanDeficit γ (n + 1) -
          (turanDeficit γ n + turanDeficit γ (n + 1) - turanDeficit γ n * turanDeficit γ (n + 1)) ^ 2) ∧
    (IsHyperbolicRealPoly (jensenPoly γ 3 n) ↔
      |1 / Real.sqrt (turanDeficit γ (n + 1)) - 1 / Real.sqrt (turanDeficit γ n)| ≤ 1) ∧
    (∀ L0 U0 L1 U1 : ℝ, 0 < L0 → L0 ≤ turanDeficit γ n → turanDeficit γ n ≤ U0 →
      0 < L1 → L1 ≤ turanDeficit γ (n + 1) → turanDeficit γ (n + 1) ≤ U1 →
      1 / Real.sqrt L1 - 1 / Real.sqrt U0 ≤ 1 →
      1 / Real.sqrt L0 - 1 / Real.sqrt U1 ≤ 1 →
      IsHyperbolicRealPoly (jensenPoly γ 3 n)) := by
  set r0 := turanRatio γ n
  set r1 := turanRatio γ (n + 1)
  set e0 := turanDeficit γ n
  set e1 := turanDeficit γ (n + 1)
  have hr0_pos : 0 < r0 := div_pos (mul_pos hg0 hg2) (sq_pos_of_pos hg1)
  have hr1_pos : 0 < r1 := div_pos (mul_pos hg1 hg3) (sq_pos_of_pos hg2)
  have he0_lt1 : e0 < 1 := by dsimp only [e0, turanDeficit]; linarith
  have he1_lt1 : e1 < 1 := by dsimp only [e1, turanDeficit]; linarith
  have hfac : jensenCubicDisc γ n =
      γ (n + 1) ^ 2 * γ (n + 2) ^ 2 * (4 * e0 * e1 - (e0 + e1 - e0 * e1) ^ 2) := by
    unfold jensenCubicDisc
    dsimp only [e0, e1, turanDeficit, r0, r1, turanRatio]
    field_simp [hg1.ne', hg2.ne']
    ring
  have hiff : IsHyperbolicRealPoly (jensenPoly γ 3 n) ↔ |1 / Real.sqrt e1 - 1 / Real.sqrt e0| ≤ 1 := by
    rw [jensenPoly_deg3_hyperbolic_iff_disc_nonneg hg3.ne', hfac]
    have hpos_pref : 0 < γ (n + 1) ^ 2 * γ (n + 2) ^ 2 := mul_pos (sq_pos_of_pos hg1) (sq_pos_of_pos hg2)
    rw [mul_nonneg_iff_of_pos_left hpos_pref]
    have hs0 : 0 < Real.sqrt e0 := Real.sqrt_pos.mpr hε0
    have hs1 : 0 < Real.sqrt e1 := Real.sqrt_pos.mpr hε1
    have hsq0 : Real.sqrt e0 ^ 2 = e0 := Real.sq_sqrt hε0.le
    have hsq1 : Real.sqrt e1 ^ 2 = e1 := Real.sq_sqrt hε1.le
    have hsum_pos : 0 < e0 + e1 - e0 * e1 := by nlinarith
    have htwo_pos : 0 < 2 * Real.sqrt e0 * Real.sqrt e1 := by positivity
    have h_eq1 : 4 * e0 * e1 - (e0 + e1 - e0 * e1) ^ 2 =
        (2 * Real.sqrt e0 * Real.sqrt e1 - (e0 + e1 - e0 * e1)) *
          (2 * Real.sqrt e0 * Real.sqrt e1 + (e0 + e1 - e0 * e1)) := by
      have h4 : (2 * Real.sqrt e0 * Real.sqrt e1) ^ 2 = 4 * e0 * e1 := by
        calc (2 * Real.sqrt e0 * Real.sqrt e1) ^ 2 = 4 * Real.sqrt e0 ^ 2 * Real.sqrt e1 ^ 2 := by ring
          _ = 4 * e0 * e1 := by rw [hsq0, hsq1]
      linarith [h4]
    have h_eq2 : 2 * Real.sqrt e0 * Real.sqrt e1 - (e0 + e1 - e0 * e1) =
        e0 * e1 * (1 - (1 / Real.sqrt e1 - 1 / Real.sqrt e0) ^ 2) := by
      have h1 : e0 * e1 * (1 / Real.sqrt e1 - 1 / Real.sqrt e0) ^ 2 =
          (Real.sqrt e0 - Real.sqrt e1) ^ 2 := by
        have hden : (Real.sqrt e1 * Real.sqrt e0) ^ 2 = e0 * e1 := by
          calc (Real.sqrt e1 * Real.sqrt e0) ^ 2 = Real.sqrt e0 ^ 2 * Real.sqrt e1 ^ 2 := by ring
            _ = e0 * e1 := by rw [hsq0, hsq1]
        have hl : (1 / Real.sqrt e1 - 1 / Real.sqrt e0) ^ 2 =
            (Real.sqrt e0 - Real.sqrt e1) ^ 2 / (Real.sqrt e1 * Real.sqrt e0) ^ 2 := by
          field_simp [hs0.ne', hs1.ne']
        rw [hl, hden, mul_div_cancel₀ _ (mul_pos hε0 hε1).ne']
      have h2 : (Real.sqrt e0 - Real.sqrt e1) ^ 2 = e0 + e1 - 2 * Real.sqrt e0 * Real.sqrt e1 := by
        calc (Real.sqrt e0 - Real.sqrt e1) ^ 2 = Real.sqrt e0 ^ 2 + Real.sqrt e1 ^ 2 - 2 * Real.sqrt e0 * Real.sqrt e1 := by ring
          _ = e0 + e1 - 2 * Real.sqrt e0 * Real.sqrt e1 := by rw [hsq0, hsq1]
      linarith [h1, h2]
    rw [h_eq1, mul_nonneg_iff_of_pos_right (by linarith), h_eq2, mul_nonneg_iff_of_pos_left (mul_pos hε0 hε1)]
    constructor
    · intro h
      have hsq : (1 / Real.sqrt e1 - 1 / Real.sqrt e0) ^ 2 ≤ 1 ^ 2 := by linarith
      exact (sq_le_sq.mp hsq).trans_eq (abs_of_pos zero_lt_one)
    · intro h
      have hsq : (1 / Real.sqrt e1 - 1 / Real.sqrt e0) ^ 2 ≤ 1 ^ 2 := by
        rw [← sq_abs (1 / Real.sqrt e1 - 1 / Real.sqrt e0)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith
  refine ⟨hfac, hiff, fun L0 U0 L1 U1 hL0 hL0e heU0 hL1 hL1e heU1 hb1 hb2 => hiff.mpr ?_⟩
  have hsL0 : Real.sqrt L0 ≤ Real.sqrt e0 := Real.sqrt_le_sqrt hL0e
  have hsU0 : Real.sqrt e0 ≤ Real.sqrt U0 := Real.sqrt_le_sqrt heU0
  have hsL1 : Real.sqrt L1 ≤ Real.sqrt e1 := Real.sqrt_le_sqrt hL1e
  have hsU1 : Real.sqrt e1 ≤ Real.sqrt U1 := Real.sqrt_le_sqrt heU1
  have h1 : 1 / Real.sqrt e1 ≤ 1 / Real.sqrt L1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL1) hsL1
  have h2 : 1 / Real.sqrt U0 ≤ 1 / Real.sqrt e0 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε0) hsU0
  have h3 : 1 / Real.sqrt e0 ≤ 1 / Real.sqrt L0 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL0) hsL0
  have h4 : 1 / Real.sqrt U1 ≤ 1 / Real.sqrt e1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε1) hsU1
  rw [abs_le]; constructor <;> linarith

-- ============================================================================
-- SECTION 2 (`GRH7d.2`): UNCONDITIONAL 1D CRAMÉR–RAO LOWER BOUND,
--                        1D BRASCAMP–LIEB UPPER BOUND & QUADRATIC BOOTSTRAP
-- ============================================================================

/-- Helper: 1D Cauchy–Schwarz on `Ioi 0` for nonneg weight `w`. -/
private theorem integral_mul_sq_le_mul_sq {w f g : ℝ → ℝ}
    (hw : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u)
    (hf2 : IntegrableOn (fun u => f u ^ 2 * w u) (Set.Ioi 0))
    (hfg : IntegrableOn (fun u => f u * g u * w u) (Set.Ioi 0))
    (hg2 : IntegrableOn (fun u => g u ^ 2 * w u) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), f u * g u * w u) ^ 2 ≤
      (∫ u in Set.Ioi (0 : ℝ), f u ^ 2 * w u) * (∫ u in Set.Ioi (0 : ℝ), g u ^ 2 * w u) := by
  let A := ∫ u in Set.Ioi (0 : ℝ), f u ^ 2 * w u
  let B := ∫ u in Set.Ioi (0 : ℝ), f u * g u * w u
  let C := ∫ u in Set.Ioi (0 : ℝ), g u ^ 2 * w u
  change B ^ 2 ≤ A * C
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have h01 : IntegrableOn (fun u => t ^ 2 * (f u ^ 2 * w u) + (2 * t) * (f u * g u * w u)) (Set.Ioi 0) :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    have hcomb : A * t ^ 2 + 2 * B * t + C = ∫ u in Set.Ioi (0 : ℝ), (t * f u + g u) ^ 2 * w u := by
      dsimp only [A, B, C]
      rw [mul_comm _ (t ^ 2), ← integral_const_mul,
        show 2 * (∫ u in Set.Ioi (0 : ℝ), f u * g u * w u) * t =
          (2 * t) * ∫ u in Set.Ioi (0 : ℝ), f u * g u * w u by ring,
        ← integral_const_mul, ← integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        ← integral_add h01 hg2]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [hcomb]; exact setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      have h1 := hlin (-(C + 1) / (2 * B))
      rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hB)] at h1; linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **1D Compact-Interval Brascamp–Lieb Inequality (Pure FTC + IBP + Cauchy–Schwarz):**
    For any strictly positive `C²` log-concave weight `p` on `[a, b]` (`0 < a < b`) with
    `p'(u) = -ψ'(u) * p(u)` and `ψ''(u) > 0`, the variance of `u^2` under `p` on `[a, b]` satisfies
    `∫_a^b (u^2 - y_ab)^2 p(u) du ≤ ∫_a^b (4 u^2 / ψ''(u)) p(u) du`!
    Because `H(u) = ∫_a^u (t^2 - y_ab) p(t) dt` vanishes identically at BOTH `a` and `b`,
    ALL boundary terms vanish identically (`0` asymptotic boundary estimates!). -/
theorem compact_interval_brascampLieb_uSq
    {p p' ψ' ψ'' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp_pos : ∀ u ∈ Set.Icc a b, 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Icc a b, p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt ψ' (ψ'' u) u)
    (hψ''_pos : ∀ u ∈ Set.Icc a b, 0 < ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Icc a b)) :
    let Z := ∫ u in a..b, p u
    let y0 := (∫ u in a..b, u ^ 2 * p u) / Z
    (∫ u in a..b, (u ^ 2 - y0) ^ 2 * p u) ≤ ∫ u in a..b, (4 * u ^ 2 / ψ'' u) * p u := by
  dsimp only
  let Z := ∫ u in a..b, p u
  have hp_cont : ContinuousOn p (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u hu).continuousAt
  have hψ'_cont : ContinuousOn ψ' (Set.Icc a b) :=
    continuousOn_of_forall_continuousAt fun u hu => (hψ'_deriv u hu).continuousAt
  have hZ_pos : 0 < Z := intervalIntegral.integral_pos hab hp_cont (fun u hu => (hp_pos u ⟨hu.1.le, hu.2⟩).le)
    ⟨a, Set.left_mem_Icc.mpr hab.le, hp_pos a (Set.left_mem_Icc.mpr hab.le)⟩
  let y0 := (∫ u in a..b, u ^ 2 * p u) / Z
  let H : ℝ → ℝ := fun u => ∫ t in a..u, (t ^ 2 - y0) * p t
  let h : ℝ → ℝ := fun u => H u / p u
  have hH_a : H a = 0 := by dsimp only [H]; simp
  have hH_b : H b = 0 := by
    dsimp only [H]
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ 2 * p t) volume a b :=
      ((continuous_pow 2).continuousOn.mul hp_cont).intervalIntegrable_of_Icc hab.le
    have h2 : IntervalIntegrable (fun t : ℝ => y0 * p t) volume a b :=
      (continuousOn_const.mul hp_cont).intervalIntegrable_of_Icc hab.le
    have hcongr : (∫ t in a..b, (t ^ 2 - y0) * p t) = ∫ t in a..b, (t ^ 2 * p t - y0 * p t) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    change (∫ t in a..b, t ^ 2 * p t) - ((∫ u in a..b, u ^ 2 * p u) / Z) * Z = 0
    rw [div_mul_cancel₀ _ hZ_pos.ne', sub_self]
  have hcont_f : ContinuousOn (fun t : ℝ => (t ^ 2 - y0) * p t) (Set.Icc a b) :=
    ((continuous_pow 2).sub continuous_const).continuousOn.mul hp_cont
  have hint_f : IntervalIntegrable (fun t : ℝ => (t ^ 2 - y0) * p t) volume a b :=
    hcont_f.intervalIntegrable_of_Icc hab.le
  have hH_cont : ContinuousOn H (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := a) (b₁ := a) (b₂ := b)
      hint_f Set.left_mem_uIcc
    simpa [H, Set.uIcc_of_le hab.le] using h1
  have hH_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt H ((u ^ 2 - y0) * p u) u := fun u hu => by
    have hsub : Set.uIcc a u ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hu.1.le, Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hu.2.le
    have hca : ContinuousAt (fun t : ℝ => (t ^ 2 - y0) * p t) u :=
      (((continuous_pow 2).sub continuous_const).continuousAt).mul (hp_deriv u (Set.Ioo_subset_Icc_self hu)).continuousAt
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => (t ^ 2 - y0) * p t) (𝓝 u) volume :=
      (hcont_f.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    exact intervalIntegral.integral_hasDerivAt_right (hint_f.mono_set hsub) hsm hca
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    hH_cont.div hp_cont fun u hu => (hp_pos u hu).ne'
  have hh_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h ((u ^ 2 - y0) + ψ' u * h u) u := fun u hu => by
    have huIcc := Set.Ioo_subset_Icc_self hu
    have hp0 : p u ≠ 0 := (hp_pos u huIcc).ne'
    refine ((hH_deriv u hu).div (hp_deriv u huIcc) hp0).congr_deriv ?_
    rw [hp'_eq u huIcc]; dsimp only [h]; field_simp [hp0]; ring
  let h' : ℝ → ℝ := fun u => (u ^ 2 - y0) + ψ' u * h u
  have hh'_cont : ContinuousOn h' (Set.Icc a b) :=
    ((continuous_pow 2).sub continuous_const).continuousOn.add (hψ'_cont.mul hh_cont)
  have hh'_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt h' (2 * u + ψ'' u * h u + ψ' u * h' u) u := fun u hu => by
    have huIcc := Set.Ioo_subset_Icc_self hu
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - y0) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).sub_const y0)
    refine (h1.add ((hψ'_deriv u huIcc).mul (hh_deriv u hu))).congr_deriv ?_
    dsimp only [h']; ring
  -- Identity 1: `Var = ∫ (u^2 - y0)^2 p = ∫ (u^2 - y0) H' = - ∫ 2 u H = ∫ (-2 u h) p`
  have hvar_eq : (∫ u in a..b, (u ^ 2 - y0) ^ 2 * p u) = ∫ u in a..b, (-2 * u * h u) * p u := by
    have hd : ∀ u ∈ Set.Ioo a b,
        HasDerivAt (fun t => (t ^ 2 - y0) * H t) (2 * u * H u + (u ^ 2 - y0) ^ 2 * p u) u := fun u hu => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 - y0) (2 * u) u := by simpa using (hasDerivAt_pow 2 u).sub_const y0
      refine (h1.mul (hH_deriv u hu)).congr_deriv ?_; ring
    have hcont_F : ContinuousOn (fun t => (t ^ 2 - y0) * H t) (Set.Icc a b) :=
      ((continuous_pow 2).sub continuous_const).continuousOn.mul hH_cont
    have hcont1 : ContinuousOn (fun t => 2 * t * H t) (Set.Icc a b) :=
      (continuous_const.mul continuous_id).continuousOn.mul hH_cont
    have hcont2 : ContinuousOn (fun t => (t ^ 2 - y0) ^ 2 * p t) (Set.Icc a b) :=
      (((continuous_pow 2).sub continuous_const).pow 2).continuousOn.mul hp_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hd
      ((hcont1.add hcont2).intervalIntegrable_of_Icc hab.le)
    rw [hH_a, hH_b, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hab.le) (hcont2.intervalIntegrable_of_Icc hab.le)] at hftc
    have hneg : (∫ u in a..b, (u ^ 2 - y0) ^ 2 * p u) = ∫ u in a..b, -(2 * u * H u) := by
      rw [intervalIntegral.integral_neg]; linarith
    rw [hneg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab.le] at hu
    dsimp only [h]; field_simp [(hp_pos u hu).ne']
  -- Identity 2: `∫ ((h')^2 + ψ'' h^2) p = ∫ (-2 u h) p`, hence `∫ ψ'' h^2 p ≤ Var`
  have hpos_int : (∫ u in a..b, ψ'' u * h u ^ 2 * p u) ≤ ∫ u in a..b, (-2 * u * h u) * p u := by
    have hd : ∀ u ∈ Set.Ioo a b,
        HasDerivAt (fun t => h' t * h t * p t)
          ((2 * u * h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) u := fun u hu => by
      have huIcc := Set.Ioo_subset_Icc_self hu
      have hhd : HasDerivAt h (h' u) u := hh_deriv u hu
      refine (((hh'_deriv u hu).mul hhd).mul (hp_deriv u huIcc)).congr_deriv ?_
      simp only [Pi.mul_apply]; rw [hp'_eq u huIcc]; ring
    have hcont_F : ContinuousOn (fun t => h' t * h t * p t) (Set.Icc a b) :=
      (hh'_cont.mul hh_cont).mul hp_cont
    have hc1 : ContinuousOn (fun u => 2 * u * h u * p u) (Set.Icc a b) :=
      (((continuous_const.mul continuous_id).continuousOn.mul hh_cont).mul hp_cont)
    have hc2 : ContinuousOn (fun u => ψ'' u * h u ^ 2 * p u) (Set.Icc a b) :=
      ((hψ''_cont.mul (hh_cont.pow 2)).mul hp_cont)
    have hc3 : ContinuousOn (fun u => h' u ^ 2 * p u) (Set.Icc a b) := (hh'_cont.pow 2).mul hp_cont
    have hc12 : ContinuousOn (fun u => 2 * u * h u * p u + ψ'' u * h u ^ 2 * p u) (Set.Icc a b) :=
      hc1.add hc2
    have hc_tot : ContinuousOn (fun u => (2 * u * h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) (Set.Icc a b) :=
      (hc12.add hc3).congr fun u _ => by simp only [Pi.add_apply]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont_F hd
      (hc_tot.intervalIntegrable_of_Icc hab.le)
    have hha : h a = 0 := by dsimp only [h]; rw [hH_a, zero_div]
    have hhb : h b = 0 := by dsimp only [h]; rw [hH_b, zero_div]
    rw [hha, hhb, mul_zero, zero_mul, mul_zero, zero_mul, sub_self] at hftc
    have hsplit : (∫ u in a..b, (2 * u * h u + ψ'' u * h u ^ 2 + h' u ^ 2) * p u) =
        (∫ u in a..b, 2 * u * h u * p u) + (∫ u in a..b, ψ'' u * h u ^ 2 * p u) +
        (∫ u in a..b, h' u ^ 2 * p u) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hab.le) (hc2.intervalIntegrable_of_Icc hab.le),
        ← intervalIntegral.integral_add (hc12.intervalIntegrable_of_Icc hab.le) (hc3.intervalIntegrable_of_Icc hab.le)]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [hsplit] at hftc
    have h3_nn : 0 ≤ ∫ u in a..b, h' u ^ 2 * p u :=
      intervalIntegral.integral_nonneg hab.le fun u hu => mul_nonneg (sq_nonneg _) (hp_pos u hu).le
    have hneg_eq : (∫ u in a..b, (-2 * u * h u) * p u) = -(∫ u in a..b, 2 * u * h u * p u) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun u _ => by ring
    linarith
  -- Step 3: AM–GM / Cauchy–Schwarz: `(-2 u h) * p ≤ (4 u^2 / ψ'') * p / (2 t) + (t / 2) * ψ'' h^2 * p`
  have hpoint : ∀ t : ℝ, 0 < t →
      (∫ u in a..b, (-2 * u * h u) * p u) ≤
        (1 / (2 * t)) * (∫ u in a..b, (4 * u ^ 2 / ψ'' u) * p u) +
        (t / 2) * (∫ u in a..b, ψ'' u * h u ^ 2 * p u) := fun t ht => by
    have hcL : ContinuousOn (fun u => (-2 * u * h u) * p u) (Set.Icc a b) :=
      (((continuous_const.mul continuous_id).continuousOn.mul hh_cont).mul hp_cont)
    have hcA : ContinuousOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Icc a b) :=
      (((continuous_const.mul (continuous_pow 2)).continuousOn.div hψ''_cont
        (fun u hu => (hψ''_pos u hu).ne')).mul hp_cont)
    have hcB : ContinuousOn (fun u => ψ'' u * h u ^ 2 * p u) (Set.Icc a b) :=
      (hψ''_cont.mul (hh_cont.pow 2)).mul hp_cont
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hcA.intervalIntegrable_of_Icc hab.le).const_mul _)
        ((hcB.intervalIntegrable_of_Icc hab.le).const_mul _)]
    refine intervalIntegral.integral_mono_on hab.le (hcL.intervalIntegrable_of_Icc hab.le)
      (((hcA.intervalIntegrable_of_Icc hab.le).const_mul _).add ((hcB.intervalIntegrable_of_Icc hab.le).const_mul _))
      fun u hu => ?_
    have hψp := hψ''_pos u hu
    have hsq : 0 ≤ (2 * u / Real.sqrt (ψ'' u) + t * Real.sqrt (ψ'' u) * h u) ^ 2 / (2 * t) * p u := by
      exact mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (hp_pos u hu).le
    have hexp : (2 * u / Real.sqrt (ψ'' u) + t * Real.sqrt (ψ'' u) * h u) ^ 2 / (2 * t) * p u =
        (1 / (2 * t)) * ((4 * u ^ 2 / ψ'' u) * p u) + (t / 2) * (ψ'' u * h u ^ 2 * p u) -
          (-2 * u * h u) * p u := by
      have hsr : Real.sqrt (ψ'' u) ^ 2 = ψ'' u := Real.sq_sqrt hψp.le
      have hsr_ne : Real.sqrt (ψ'' u) ≠ 0 := (Real.sqrt_pos.mpr hψp).ne'
      field_simp [ht.ne', hψp.ne', hsr_ne]
      rw [show Real.sqrt (ψ'' u) ^ 2 = ψ'' u from hsr]; ring
    linarith
  have h1 := hpoint 1 zero_lt_one
  rw [hvar_eq]; linarith

/-- **Unconditional 1D Cramér–Rao Lower Bound on Moment Variance `M_n M_{n+2} / M_{n+1}^2 - 1`:**
    For any positive smooth kernel `Φ` on `(0, ∞)` with `L = log ∘ Φ`, exact score `T(u) = (2n+1) + u L'(u)`
    satisfies `∫ T^2 u^{2n} Φ = (2n+1) M_n + ∫ (-u^2 L''(u)) u^{2n} Φ` and `∫ u^2 T u^{2n} Φ = -2 M_{n+1}`,
    yielding `4 / (2n + 1 + E_n[-u^2 L'']) ≤ M_n M_{n+2} / M_{n+1}^2 - 1`! -/
theorem moment_cramerRao_lower_bound
    {Φ L1 L2 : ℝ → ℝ} {n : ℕ}
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hM0 : IntegrableOn (fun u => u ^ (2 * n) * Φ u) (Set.Ioi 0))
    (hM1 : IntegrableOn (fun u => u ^ (2 * (n + 1)) * Φ u) (Set.Ioi 0))
    (hM2 : IntegrableOn (fun u => u ^ (2 * (n + 2)) * Φ u) (Set.Ioi 0))
    (hT_int : IntegrableOn (fun u => (((2 * n + 1 : ℕ) : ℝ) + u * L1 u) * (u ^ (2 * n) * Φ u)) (Set.Ioi 0))
    (hT2_int : IntegrableOn (fun u => (((2 * n + 1 : ℕ) : ℝ) + u * L1 u) ^ 2 * (u ^ (2 * n) * Φ u)) (Set.Ioi 0))
    (hu2T_int : IntegrableOn (fun u => u ^ 2 * (((2 * n + 1 : ℕ) : ℝ) + u * L1 u) * (u ^ (2 * n) * Φ u)) (Set.Ioi 0))
    (h_ibp0 : (∫ u in Set.Ioi (0 : ℝ), (((2 * n + 1 : ℕ) : ℝ) + u * L1 u) * (u ^ (2 * n) * Φ u)) = 0)
    (h_ibp2 : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * (((2 * n + 1 : ℕ) : ℝ) + u * L1 u) * (u ^ (2 * n) * Φ u)) =
      -2 * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * Φ u)
    (h_ibpT : (∫ u in Set.Ioi (0 : ℝ), (((2 * n + 1 : ℕ) : ℝ) + u * L1 u) ^ 2 * (u ^ (2 * n) * Φ u)) =
      ((2 * n + 1 : ℕ) : ℝ) * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u) +
      ∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u))
    (hM0_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u)
    (hM1_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * Φ u)
    (hDen_pos : 0 < ((2 * n + 1 : ℕ) : ℝ) +
      (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u)) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u)) :
    let M0 := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
    let M1 := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * Φ u
    let M2 := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 2)) * Φ u
    4 / (((2 * n + 1 : ℕ) : ℝ) + (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u)) / M0) ≤
      M0 * M2 / M1 ^ 2 - 1 := by
  dsimp only
  set M0 := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u
  set M1 := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * Φ u
  set M2 := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 2)) * Φ u
  let y0 : ℝ := M1 / M0
  let w : ℝ → ℝ := fun u => u ^ (2 * n) * Φ u
  let f : ℝ → ℝ := fun u => u ^ 2 - y0
  let T : ℝ → ℝ := fun u => ((2 * n + 1 : ℕ) : ℝ) + u * L1 u
  have hw_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u := fun u hu =>
    mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hpos u hu).le
  have hf2_int : IntegrableOn (fun u => f u ^ 2 * w u) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u => (u ^ (2 * (n + 2)) * Φ u - (2 * y0) * (u ^ (2 * (n + 1)) * Φ u)) +
        (y0 ^ 2) * (u ^ (2 * n) * Φ u)) (Set.Ioi 0) :=
      (hM2.sub (hM1.const_mul (2 * y0))).add (hM0.const_mul (y0 ^ 2))
    refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only [f, w]
    have hp4 : u ^ (2 * (n + 2)) = u ^ 4 * u ^ (2 * n) := by rw [← pow_add]; congr 1; ring
    have hp2 : u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) := by rw [← pow_add]; congr 1; ring
    rw [hp4, hp2]; ring
  have hfg_int : IntegrableOn (fun u => f u * T u * w u) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u => u ^ 2 * T u * w u - y0 * (T u * w u)) (Set.Ioi 0) :=
      hu2T_int.sub (hT_int.const_mul y0)
    refine h1.congr_fun (fun u _ => by dsimp only [f, T, w]; ring) measurableSet_Ioi
  have hcs := integral_mul_sq_le_mul_sq hw_nn hf2_int hfg_int hT2_int
  have hcov : (∫ u in Set.Ioi (0 : ℝ), f u * T u * w u) = -2 * M1 := by
    have hcongr : Set.EqOn (fun u => f u * T u * w u)
        (fun u => u ^ 2 * T u * w u - y0 * (T u * w u)) (Set.Ioi 0) := fun u _ => by dsimp only [f]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hu2T_int (hT_int.const_mul y0),
      integral_const_mul, h_ibp2, h_ibp0, mul_zero, sub_zero]
  have hvar : (∫ u in Set.Ioi (0 : ℝ), f u ^ 2 * w u) = M2 - M1 ^ 2 / M0 := by
    have hsub_int : IntegrableOn (fun u => u ^ (2 * (n + 2)) * Φ u - (2 * y0) * (u ^ (2 * (n + 1)) * Φ u)) (Set.Ioi 0) :=
      hM2.sub (hM1.const_mul (2 * y0))
    have hcongr : Set.EqOn (fun u => f u ^ 2 * w u)
        (fun u => (u ^ (2 * (n + 2)) * Φ u - (2 * y0) * (u ^ (2 * (n + 1)) * Φ u)) +
          (y0 ^ 2) * (u ^ (2 * n) * Φ u)) (Set.Ioi 0) := fun u _ => by
      dsimp only [f, w]
      have hp4 : u ^ (2 * (n + 2)) = u ^ 4 * u ^ (2 * n) := by rw [← pow_add]; congr 1; ring
      have hp2 : u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) := by rw [← pow_add]; congr 1; ring
      rw [hp4, hp2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hsub_int (hM0.const_mul (y0 ^ 2)),
      integral_sub hM2 (hM1.const_mul (2 * y0)), integral_const_mul, integral_const_mul]
    change M2 - 2 * y0 * M1 + y0 ^ 2 * M0 = M2 - M1 ^ 2 / M0
    dsimp only [y0]; field_simp [hM0_pos.ne']; ring
  rw [hcov, hvar, h_ibpT] at hcs
  have hI_eq : ((2 * n + 1 : ℕ) : ℝ) * M0 + ∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u) =
      M0 * (((2 * n + 1 : ℕ) : ℝ) + (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u)) / M0) := by
    field_simp [hM0_pos.ne']
  rw [hI_eq] at hcs
  rw [div_le_iff₀ hDen_pos]
  have hmul_eq : (M0 * M2 / M1 ^ 2 - 1) *
      (((2 * n + 1 : ℕ) : ℝ) + (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u)) / M0) =
      ((M2 - M1 ^ 2 / M0) *
        (M0 * (((2 * n + 1 : ℕ) : ℝ) + (∫ u in Set.Ioi (0 : ℝ), (-u ^ 2 * L2 u) * (u ^ (2 * n) * Φ u)) / M0))) /
        M1 ^ 2 := by
    field_simp [hM0_pos.ne', hM1_pos.ne']
  rw [hmul_eq, le_div_iff₀ (sq_pos_of_pos hM1_pos)]
  nlinarith

/-- **Quadratic-Corrected Brascamp–Lieb Bootstrap Lemma:**
    If `Var ≤ 4 * E[g(u^2)]` and `g(y) ≤ g(y_0) + s * (y - y_0) + λ * (y - y_0)^2` for all `y > 0`
    with `4 λ < 1`, then `(1 - 4 λ) * Var ≤ 4 * g(y_0)`! -/
theorem brascampLieb_quadratic_bootstrap
    {w g : ℝ → ℝ} {y0 s lam : ℝ}
    (hw : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u)
    (hy0_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * w u) = y0 * ∫ u in Set.Ioi (0 : ℝ), w u)
    (hw_int : IntegrableOn w (Set.Ioi 0))
    (hu2_int : IntegrableOn (fun u => u ^ 2 * w u) (Set.Ioi 0))
    (hu4_int : IntegrableOn (fun u => (u ^ 2 - y0) ^ 2 * w u) (Set.Ioi 0))
    (hg_int : IntegrableOn (fun u => g (u ^ 2) * w u) (Set.Ioi 0))
    (hBL : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y0) ^ 2 * w u) ≤ 4 * ∫ u in Set.Ioi (0 : ℝ), g (u ^ 2) * w u)
    (hquad : ∀ y : ℝ, 0 < y → g y ≤ g y0 + s * (y - y0) + lam * (y - y0) ^ 2) :
    (1 - 4 * lam) * (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y0) ^ 2 * w u) ≤
      4 * g y0 * ∫ u in Set.Ioi (0 : ℝ), w u := by
  have hlin_int : IntegrableOn (fun u => (u ^ 2 - y0) * w u) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u => u ^ 2 * w u - y0 * w u) (Set.Ioi 0) := hu2_int.sub (hw_int.const_mul y0)
    exact h1.congr_fun (fun u _ => by ring) measurableSet_Ioi
  have hlin_zero : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y0) * w u) = 0 := by
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y0) * w u) (fun u => u ^ 2 * w u - y0 * w u) (Set.Ioi 0) :=
      fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hu2_int (hw_int.const_mul y0),
      integral_const_mul, hy0_eq, sub_self]
  have hdom : (∫ u in Set.Ioi (0 : ℝ), g (u ^ 2) * w u) ≤
      g y0 * (∫ u in Set.Ioi (0 : ℝ), w u) + lam * (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y0) ^ 2 * w u) := by
    have h12_int : IntegrableOn (fun u => g y0 * w u + s * ((u ^ 2 - y0) * w u)) (Set.Ioi 0) :=
      (hw_int.const_mul (g y0)).add (hlin_int.const_mul s)
    have hrhs_int : IntegrableOn (fun u => (g y0 * w u + s * ((u ^ 2 - y0) * w u)) +
        lam * ((u ^ 2 - y0) ^ 2 * w u)) (Set.Ioi 0) :=
      h12_int.add (hu4_int.const_mul lam)
    have hle : (∫ u in Set.Ioi (0 : ℝ), g (u ^ 2) * w u) ≤
        ∫ u in Set.Ioi (0 : ℝ), ((g y0 * w u + s * ((u ^ 2 - y0) * w u)) +
          lam * ((u ^ 2 - y0) ^ 2 * w u)) := by
      refine setIntegral_mono_on hg_int hrhs_int measurableSet_Ioi fun u hu => ?_
      have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos (Set.mem_Ioi.mp hu)
      have hq := mul_le_mul_of_nonneg_right (hquad (u ^ 2) hu2_pos) (hw u hu)
      linarith
    rw [integral_add h12_int (hu4_int.const_mul lam),
      integral_add (hw_int.const_mul (g y0)) (hlin_int.const_mul s),
      integral_const_mul, integral_const_mul, integral_const_mul, hlin_zero, mul_zero, add_zero] at hle
    exact hle
  linarith

/-- Helper: interval integrals over `[1/(k+2), k+2]` converge to the `Ioi 0` set integral. -/
private theorem tendsto_intervalIntegral_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun k : ℕ => ∫ u in (1 / ((k + 2 : ℕ) : ℝ))..((k + 2 : ℕ) : ℝ), f u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), f u)) := by
  have hrew : ∀ k : ℕ, (∫ u in (1 / ((k + 2 : ℕ) : ℝ))..((k + 2 : ℕ) : ℝ), f u) =
      ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ)).indicator f u := fun k => by
    have hk_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hle : 1 / ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hk_pos]; nlinarith [show (2 : ℝ) ≤ (k + 2 : ℕ) by exact_mod_cast Nat.le_add_left 2 k]
    have hsub : Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun x hx =>
      lt_trans (by positivity) hx.1
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.mpr hsub]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun u => ‖f u‖)
    (fun k => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
    (fun k => ae_of_all _ fun u => ?_) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  · by_cases h : u ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ)
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / u)
    obtain ⟨N2, hN2⟩ := exists_nat_gt u
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (max N1 N2)).mono fun k hk => ?_)
    have hk1 : (N1 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (le_max_left N1 N2).trans (hk.trans (Nat.le_add_right k 2))
    have hk2 : (N2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (le_max_right N1 N2).trans (hk.trans (Nat.le_add_right k 2))
    have hmem : u ∈ Set.Ioc (1 / ((k + 2 : ℕ) : ℝ)) ((k + 2 : ℕ) : ℝ) := by
      refine ⟨?_, by linarith⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1u : 1 / u < ((k + 2 : ℕ) : ℝ) := lt_of_lt_of_le hN1 hk1
      rw [div_lt_iff₀ hu_pos] at h1u; linarith
    exact (Set.indicator_of_mem hmem f).symm

/-- **Unconditional 1D Brascamp–Lieb Inequality on `(0, ∞)` (via compact exhaustion `[1/(k+2), k+2]`):**
    Passes `compact_interval_brascampLieb_uSq` to `(0, ∞)` via Dominated Convergence with ZERO boundary terms. -/
theorem Ioi_brascampLieb_uSq
    {p p' ψ' ψ'' : ℝ → ℝ}
    (hp_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < p u)
    (hp_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt p (p' u) u)
    (hp'_eq : ∀ u ∈ Set.Ioi (0 : ℝ), p' u = -ψ' u * p u)
    (hψ'_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ' (ψ'' u) u)
    (hψ''_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < ψ'' u)
    (hψ''_cont : ContinuousOn ψ'' (Set.Ioi 0))
    (hp_int : IntegrableOn p (Set.Ioi 0))
    (hu2_int : IntegrableOn (fun u => u ^ 2 * p u) (Set.Ioi 0))
    (hu4_int : IntegrableOn (fun u => u ^ 4 * p u) (Set.Ioi 0))
    (hbl_int : IntegrableOn (fun u => (4 * u ^ 2 / ψ'' u) * p u) (Set.Ioi 0))
    (hZ_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), p u) :
    let Z := ∫ u in Set.Ioi (0 : ℝ), p u
    let y0 := (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u) / Z
    (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y0) ^ 2 * p u) ≤
      ∫ u in Set.Ioi (0 : ℝ), (4 * u ^ 2 / ψ'' u) * p u := by
  dsimp only
  set Z := ∫ u in Set.Ioi (0 : ℝ), p u
  set M1 := ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * p u
  set M2 := ∫ u in Set.Ioi (0 : ℝ), u ^ 4 * p u
  set y0 := M1 / Z
  have hvar_eq : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - y0) ^ 2 * p u) = M2 - M1 ^ 2 / Z := by
    have hsub_int : IntegrableOn (fun u => u ^ 4 * p u - (2 * y0) * (u ^ 2 * p u)) (Set.Ioi 0) :=
      hu4_int.sub (hu2_int.const_mul (2 * y0))
    have hcongr : Set.EqOn (fun u => (u ^ 2 - y0) ^ 2 * p u)
        (fun u => (u ^ 4 * p u - (2 * y0) * (u ^ 2 * p u)) + y0 ^ 2 * p u) (Set.Ioi 0) := fun u _ => by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_add hsub_int (hp_int.const_mul (y0 ^ 2)),
      integral_sub hu4_int (hu2_int.const_mul (2 * y0)),
      integral_const_mul, integral_const_mul]
    change M2 - 2 * y0 * M1 + y0 ^ 2 * Z = M2 - M1 ^ 2 / Z
    dsimp only [y0]; field_simp [hZ_pos.ne']; ring
  rw [hvar_eq]
  let a : ℕ → ℝ := fun k => 1 / ((k + 2 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)
  let Zk : ℕ → ℝ := fun k => ∫ u in a k..b k, p u
  let M1k : ℕ → ℝ := fun k => ∫ u in a k..b k, u ^ 2 * p u
  let M2k : ℕ → ℝ := fun k => ∫ u in a k..b k, u ^ 4 * p u
  let Rk : ℕ → ℝ := fun k => ∫ u in a k..b k, (4 * u ^ 2 / ψ'' u) * p u
  have hZk_lim : Tendsto Zk atTop (𝓝 Z) := tendsto_intervalIntegral_Ioi hp_int
  have hM1k_lim : Tendsto M1k atTop (𝓝 M1) := tendsto_intervalIntegral_Ioi hu2_int
  have hM2k_lim : Tendsto M2k atTop (𝓝 M2) := tendsto_intervalIntegral_Ioi hu4_int
  have hRk_lim : Tendsto Rk atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), (4 * u ^ 2 / ψ'' u) * p u)) :=
    tendsto_intervalIntegral_Ioi hbl_int
  have hLHS_lim : Tendsto (fun k => M2k k - M1k k ^ 2 / Zk k) atTop (𝓝 (M2 - M1 ^ 2 / Z)) :=
    hM2k_lim.sub ((hM1k_lim.pow 2).div hZk_lim hZ_pos.ne')
  refine le_of_tendsto_of_tendsto hLHS_lim hRk_lim (Eventually.of_forall fun k => ?_)
  have hk_ge2 : (2 : ℝ) ≤ b k := by dsimp only [b]; exact_mod_cast Nat.le_add_left 2 k
  have hab : a k < b k := by
    dsimp only [a, b]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hsub : Set.Icc (a k) (b k) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le (by dsimp only [a]; positivity) hu.1
  have hbl_k := compact_interval_brascampLieb_uSq hab
    (fun u hu => hp_pos u (hsub hu)) (fun u hu => hp_deriv u (hsub hu))
    (fun u hu => hp'_eq u (hsub hu)) (fun u hu => hψ'_deriv u (hsub hu))
    (fun u hu => hψ''_pos u (hsub hu)) (hψ''_cont.mono hsub)
  dsimp only at hbl_k
  have hp_cont_k : ContinuousOn p (Set.Icc (a k) (b k)) :=
    continuousOn_of_forall_continuousAt fun u hu => (hp_deriv u (hsub hu)).continuousAt
  have hZk_pos : 0 < Zk k := intervalIntegral.integral_pos hab hp_cont_k
    (fun u hu => (hp_pos u (hsub ⟨hu.1.le, hu.2⟩)).le)
    ⟨a k, Set.left_mem_Icc.mpr hab.le, hp_pos (a k) (hsub (Set.left_mem_Icc.mpr hab.le))⟩
  have hvar_k : (∫ u in a k..b k, (u ^ 2 - M1k k / Zk k) ^ 2 * p u) = M2k k - M1k k ^ 2 / Zk k := by
    have h4 : IntervalIntegrable (fun u => u ^ 4 * p u) volume (a k) (b k) :=
      ((continuous_pow 4).continuousOn.mul hp_cont_k).intervalIntegrable_of_Icc hab.le
    have h2 : IntervalIntegrable (fun u => u ^ 2 * p u) volume (a k) (b k) :=
      ((continuous_pow 2).continuousOn.mul hp_cont_k).intervalIntegrable_of_Icc hab.le
    have h0 : IntervalIntegrable p volume (a k) (b k) := hp_cont_k.intervalIntegrable_of_Icc hab.le
    set yk := M1k k / Zk k
    have hcongr : ∀ u : ℝ, (u ^ 2 - yk) ^ 2 * p u = (u ^ 4 * p u - (2 * yk) * (u ^ 2 * p u)) + yk ^ 2 * p u :=
      fun u => by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (h4.sub (h2.const_mul (2 * yk))) (h0.const_mul (yk ^ 2)),
      intervalIntegral.integral_sub h4 (h2.const_mul (2 * yk)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change M2k k - 2 * yk * M1k k + yk ^ 2 * Zk k = M2k k - M1k k ^ 2 / Zk k
    dsimp only [yk]; field_simp [hZk_pos.ne']; ring
  linarith [hbl_k, hvar_k]

-- ============================================================================
-- SECTION 3 (`GRH7d.3`): EXACT COMPOSITE SIMPSON'S RULE ERROR BOUND (`O(h^5)`)
-- ============================================================================

/-- Composite Simpson's rule over `N` panels on `[0, B]` (`2N` half-steps of size `h = B / (2N)`). -/
noncomputable def compositeSimpson (f : ℝ → ℝ) (B : ℝ) (N : ℕ) : ℝ :=
  let h := B / (2 * (N : ℝ))
  ∑ j ∈ Finset.range N,
    (h / 3) * (f (2 * (j : ℝ) * h) + 4 * f ((2 * (j : ℝ) + 1) * h) + f ((2 * (j : ℝ) + 2) * h))

/-- Helper: integrating `|φ'(t)| ≤ C * t^k` from `0` gives `|φ(t)| ≤ C / (k + 1) * t^(k + 1)`. -/
private theorem abs_le_of_deriv_pow_bound {φ φ' : ℝ → ℝ} {h C : ℝ} {k : ℕ}
    (hh : 0 ≤ h) (hφ0 : φ 0 = 0)
    (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) h))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) h, HasDerivAt φ (φ' t) t)
    (hbd : ∀ t ∈ Set.Ioo (0 : ℝ) h, |φ' t| ≤ C * t ^ k) :
    ∀ t ∈ Set.Icc (0 : ℝ) h, |φ t| ≤ C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmono_sub : MonotoneOn (fun t : ℝ => C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) - φ t) (Set.Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h) ?_ ?_ ?_
    · exact ((continuous_const.mul (continuous_pow (k + 1))).continuousOn).sub hcont
    · intro t ht
      have hsub : t ∈ Set.Ioo (0 : ℝ) h := by simpa [interior_Icc] using ht
      have hd_p : HasDerivAt (fun s : ℝ => C / ((k + 1 : ℕ) : ℝ) * s ^ (k + 1)) (C * t ^ k) t := by
        refine ((hasDerivAt_pow (k + 1) t).const_mul (C / ((k + 1 : ℕ) : ℝ))).congr_deriv ?_
        push_cast; field_simp [hk1]
      exact (hd_p.sub (hd t hsub)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hsub : t ∈ Set.Ioo (0 : ℝ) h := by simpa [interior_Icc] using ht
      have hd_p : HasDerivAt (fun s : ℝ => C / ((k + 1 : ℕ) : ℝ) * s ^ (k + 1)) (C * t ^ k) t := by
        refine ((hasDerivAt_pow (k + 1) t).const_mul (C / ((k + 1 : ℕ) : ℝ))).congr_deriv ?_
        push_cast; field_simp [hk1]
      have htot : HasDerivAt (fun s : ℝ => C / ((k + 1 : ℕ) : ℝ) * s ^ (k + 1) - φ s) (C * t ^ k - φ' t) t :=
        hd_p.sub (hd t hsub)
      rw [htot.deriv]
      linarith [(abs_le.mp (hbd t hsub)).2]
  have hmono_add : MonotoneOn (fun t : ℝ => C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) + φ t) (Set.Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h) ?_ ?_ ?_
    · exact ((continuous_const.mul (continuous_pow (k + 1))).continuousOn).add hcont
    · intro t ht
      have hsub : t ∈ Set.Ioo (0 : ℝ) h := by simpa [interior_Icc] using ht
      have hd_p : HasDerivAt (fun s : ℝ => C / ((k + 1 : ℕ) : ℝ) * s ^ (k + 1)) (C * t ^ k) t := by
        refine ((hasDerivAt_pow (k + 1) t).const_mul (C / ((k + 1 : ℕ) : ℝ))).congr_deriv ?_
        push_cast; field_simp [hk1]
      exact (hd_p.add (hd t hsub)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hsub : t ∈ Set.Ioo (0 : ℝ) h := by simpa [interior_Icc] using ht
      have hd_p : HasDerivAt (fun s : ℝ => C / ((k + 1 : ℕ) : ℝ) * s ^ (k + 1)) (C * t ^ k) t := by
        refine ((hasDerivAt_pow (k + 1) t).const_mul (C / ((k + 1 : ℕ) : ℝ))).congr_deriv ?_
        push_cast; field_simp [hk1]
      have htot : HasDerivAt (fun s : ℝ => C / ((k + 1 : ℕ) : ℝ) * s ^ (k + 1) + φ s) (C * t ^ k + φ' t) t :=
        hd_p.add (hd t hsub)
      rw [htot.deriv]
      linarith [(abs_le.mp (hbd t hsub)).1]
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) h := ⟨le_rfl, hh⟩
  have h1 := hmono_sub h0_mem ht ht.1
  have h2 := hmono_add h0_mem ht ht.1
  simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, hφ0, sub_zero, add_zero] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- **Exact Single-Panel Simpson Error Bound (`|∫_{m-h}^{m+h} f - (h/3)(f(m-h)+4f(m)+f(m+h))| ≤ (h^5/90) M_4`):**
    Pure 3-derivative + monotonicity proof on `G(t) = (∫_m^{m+t} f) - (∫_m^{m-t} f) - (t/3)(f(m-t)+4f(m)+f(m+t))`. -/
theorem simpson_panel_error_bound
    {f f1 f2 f3 f4 : ℝ → ℝ} {m h M4 : ℝ} (hh : 0 ≤ h)
    (hd1 : ∀ u ∈ Set.Icc (m - h) (m + h), HasDerivAt f (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc (m - h) (m + h), HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc (m - h) (m + h), HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc (m - h) (m + h), HasDerivAt f3 (f4 u) u)
    (hbd4 : ∀ u ∈ Set.Icc (m - h) (m + h), |f4 u| ≤ M4) :
    |(∫ u in (m - h)..(m + h), f u) - (h / 3) * (f (m - h) + 4 * f m + f (m + h))| ≤
      M4 * h ^ 5 / 90 := by
  let G : ℝ → ℝ := fun t => (∫ u in m..(m + t), f u) - (∫ u in m..(m - t), f u) -
    (t / 3) * (f (m - t) + 4 * f m + f (m + t))
  let F1 : ℝ → ℝ := fun t => (2 / 3 : ℝ) * (f (m + t) + f (m - t)) - (4 / 3 : ℝ) * f m -
    (t / 3) * (f1 (m + t) - f1 (m - t))
  let F2 : ℝ → ℝ := fun t => (1 / 3 : ℝ) * (f1 (m + t) - f1 (m - t)) -
    (t / 3) * (f2 (m + t) + f2 (m - t))
  let F3 : ℝ → ℝ := fun t => -(t / 3) * (f3 (m + t) - f3 (m - t))
  have hf_cont : ContinuousOn f (Set.Icc (m - h) (m + h)) :=
    continuousOn_of_forall_continuousAt fun u hu => (hd1 u hu).continuousAt
  have hf1_cont : ContinuousOn f1 (Set.Icc (m - h) (m + h)) :=
    continuousOn_of_forall_continuousAt fun u hu => (hd2 u hu).continuousAt
  have hf2_cont : ContinuousOn f2 (Set.Icc (m - h) (m + h)) :=
    continuousOn_of_forall_continuousAt fun u hu => (hd3 u hu).continuousAt
  have hint_f : IntervalIntegrable f volume (m - h) (m + h) := hf_cont.intervalIntegrable_of_Icc (by linarith)
  have hmem_plus : ∀ t ∈ Set.Icc (0 : ℝ) h, m + t ∈ Set.Icc (m - h) (m + h) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem_minus : ∀ t ∈ Set.Icc (0 : ℝ) h, m - t ∈ Set.Icc (m - h) (m + h) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hGh : G h = (∫ u in (m - h)..(m + h), f u) - (h / 3) * (f (m - h) + 4 * f m + f (m + h)) := by
    dsimp only [G]
    have hsubL : Set.uIcc (m - h) m ⊆ Set.uIcc (m - h) (m + h) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hsubR : Set.uIcc m (m + h) ⊆ Set.uIcc (m - h) (m + h) := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_f.mono_set hsubL) (hint_f.mono_set hsubR)
    have hsymm : (∫ u in m..(m - h), f u) = -(∫ u in (m - h)..m, f u) := intervalIntegral.integral_symm (m - h) m
    linarith
  have hG_cont : ContinuousOn G (Set.Icc 0 h) := by
    have hprim : ContinuousOn (fun x => ∫ u in m..x, f u) (Set.Icc (m - h) (m + h)) := by
      have hm_mem : m ∈ Set.uIcc (m - h) (m + h) := by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
      simpa [Set.uIcc_of_le (by linarith : m - h ≤ m + h)] using
        intervalIntegral.continuousOn_primitive_interval' (μ := volume) hint_f hm_mem
    have hcp : ContinuousOn (fun t : ℝ => m + t) (Set.Icc 0 h) := continuousOn_const.add continuousOn_id
    have hcm : ContinuousOn (fun t : ℝ => m - t) (Set.Icc 0 h) := continuousOn_const.sub continuousOn_id
    have hI1c : ContinuousOn (fun t => ∫ u in m..(m + t), f u) (Set.Icc 0 h) := hprim.comp hcp hmem_plus
    have hI2c : ContinuousOn (fun t => ∫ u in m..(m - t), f u) (Set.Icc 0 h) := hprim.comp hcm hmem_minus
    have hfp : ContinuousOn (fun t => f (m + t)) (Set.Icc 0 h) := hf_cont.comp hcp hmem_plus
    have hfm : ContinuousOn (fun t => f (m - t)) (Set.Icc 0 h) := hf_cont.comp hcm hmem_minus
    exact (hI1c.sub hI2c).sub ((continuousOn_id.div_const 3).mul ((hfm.add continuousOn_const).add hfp))
  have hF1_cont : ContinuousOn F1 (Set.Icc 0 h) := by
    have hcp : ContinuousOn (fun t : ℝ => m + t) (Set.Icc 0 h) := continuousOn_const.add continuousOn_id
    have hcm : ContinuousOn (fun t : ℝ => m - t) (Set.Icc 0 h) := continuousOn_const.sub continuousOn_id
    exact ((continuousOn_const.mul ((hf_cont.comp hcp hmem_plus).add (hf_cont.comp hcm hmem_minus))).sub continuousOn_const).sub
      ((continuousOn_id.div_const 3).mul ((hf1_cont.comp hcp hmem_plus).sub (hf1_cont.comp hcm hmem_minus)))
  have hF2_cont : ContinuousOn F2 (Set.Icc 0 h) := by
    have hcp : ContinuousOn (fun t : ℝ => m + t) (Set.Icc 0 h) := continuousOn_const.add continuousOn_id
    have hcm : ContinuousOn (fun t : ℝ => m - t) (Set.Icc 0 h) := continuousOn_const.sub continuousOn_id
    exact (continuousOn_const.mul ((hf1_cont.comp hcp hmem_plus).sub (hf1_cont.comp hcm hmem_minus))).sub
      ((continuousOn_id.div_const 3).mul ((hf2_cont.comp hcp hmem_plus).add (hf2_cont.comp hcm hmem_minus)))
  have hG_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) h, HasDerivAt G (F1 t) t := fun t ht => by
    have htIcc := Set.Ioo_subset_Icc_self ht
    have hmp := hmem_plus t htIcc; have hmm := hmem_minus t htIcc
    have hmp_oo : m + t ∈ Set.Ioo (m - h) (m + h) := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have hmm_oo : m - t ∈ Set.Ioo (m - h) (m + h) := ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩
    have hca_p : ContinuousAt f (m + t) := (hd1 (m + t) hmp).continuousAt
    have hca_m : ContinuousAt f (m - t) := (hd1 (m - t) hmm).continuousAt
    have hsm_p : StronglyMeasurableAtFilter f (𝓝 (m + t)) volume :=
      (hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (m + t) hmp_oo
    have hsm_m : StronglyMeasurableAtFilter f (𝓝 (m - t)) volume :=
      (hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (m - t) hmm_oo
    have hsub1 : Set.uIcc m (m + t) ⊆ Set.uIcc (m - h) (m + h) := by
      rw [Set.uIcc_of_le (by linarith [ht.1]), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) (by linarith [ht.2])
    have hsub2 : Set.uIcc m (m - t) ⊆ Set.uIcc (m - h) (m + h) := by
      rw [Set.uIcc_of_ge (by linarith [ht.1]), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith [ht.2]) (by linarith)
    have hI1 : HasDerivAt (fun s => ∫ u in m..(m + s), f u) (f (m + t)) t := by
      have h := (intervalIntegral.integral_hasDerivAt_right (hint_f.mono_set hsub1) hsm_p hca_p).comp t ((hasDerivAt_id t).const_add m)
      simpa [Function.comp_def] using h
    have hI2 : HasDerivAt (fun s => ∫ u in m..(m - s), f u) (-f (m - t)) t := by
      have h := (intervalIntegral.integral_hasDerivAt_right (hint_f.mono_set hsub2) hsm_m hca_m).comp t ((hasDerivAt_const t m).sub (hasDerivAt_id t))
      simpa [Function.comp_def] using h
    have hf_p : HasDerivAt (fun s => f (m + s)) (f1 (m + t)) t := by
      simpa [Function.comp_def] using (hd1 (m + t) hmp).comp t ((hasDerivAt_id t).const_add m)
    have hf_m : HasDerivAt (fun s => f (m - s)) (-f1 (m - t)) t := by
      simpa [Function.comp_def] using (hd1 (m - t) hmm).comp t ((hasDerivAt_const t m).sub (hasDerivAt_id t))
    have hterm : HasDerivAt (fun s => (s / 3) * (f (m - s) + 4 * f m + f (m + s)))
        ((1 / 3) * (f (m - t) + 4 * f m + f (m + t)) + (t / 3) * (-f1 (m - t) + f1 (m + t))) t := by
      have ht3 : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) t := by simpa using (hasDerivAt_id t).div_const 3
      have hsum : HasDerivAt (fun s => f (m - s) + 4 * f m + f (m + s)) (-f1 (m - t) + 0 + f1 (m + t)) t :=
        (hf_m.add (hasDerivAt_const t (4 * f m))).add hf_p
      refine (ht3.mul hsum).congr_deriv ?_; ring
    refine ((hI1.sub hI2).sub hterm).congr_deriv ?_
    dsimp only [F1]; ring
  have hF1_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) h, HasDerivAt F1 (F2 t) t := fun t ht => by
    have htIcc := Set.Ioo_subset_Icc_self ht
    have hmp := hmem_plus t htIcc; have hmm := hmem_minus t htIcc
    have hf_p : HasDerivAt (fun s => f (m + s)) (f1 (m + t)) t := by
      simpa [Function.comp_def] using (hd1 (m + t) hmp).comp t ((hasDerivAt_id t).const_add m)
    have hf_m : HasDerivAt (fun s => f (m - s)) (-f1 (m - t)) t := by
      simpa [Function.comp_def] using (hd1 (m - t) hmm).comp t ((hasDerivAt_const t m).sub (hasDerivAt_id t))
    have hf1_p : HasDerivAt (fun s => f1 (m + s)) (f2 (m + t)) t := by
      simpa [Function.comp_def] using (hd2 (m + t) hmp).comp t ((hasDerivAt_id t).const_add m)
    have hf1_m : HasDerivAt (fun s => f1 (m - s)) (-f2 (m - t)) t := by
      simpa [Function.comp_def] using (hd2 (m - t) hmm).comp t ((hasDerivAt_const t m).sub (hasDerivAt_id t))
    have ht3 : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) t := by simpa using (hasDerivAt_id t).div_const 3
    have hA : HasDerivAt (fun s => (2 / 3 : ℝ) * (f (m + s) + f (m - s)) - (4 / 3 : ℝ) * f m)
        ((2 / 3 : ℝ) * (f1 (m + t) + -f1 (m - t))) t :=
      ((hf_p.add hf_m).const_mul (2 / 3 : ℝ)).sub_const ((4 / 3 : ℝ) * f m)
    have hB : HasDerivAt (fun s => (s / 3) * (f1 (m + s) - f1 (m - s)))
        ((1 / 3 : ℝ) * (f1 (m + t) - f1 (m - t)) + (t / 3) * (f2 (m + t) - -f2 (m - t))) t :=
      ht3.mul (hf1_p.sub hf1_m)
    refine (hA.sub hB).congr_deriv ?_
    dsimp only [F2]; ring
  have hF2_d3 : ∀ t ∈ Set.Ioo (0 : ℝ) h, HasDerivAt F2 (F3 t) t := fun t ht => by
    have htIcc := Set.Ioo_subset_Icc_self ht
    have hmp := hmem_plus t htIcc; have hmm := hmem_minus t htIcc
    have hf1_p : HasDerivAt (fun s => f1 (m + s)) (f2 (m + t)) t := by
      simpa [Function.comp_def] using (hd2 (m + t) hmp).comp t ((hasDerivAt_id t).const_add m)
    have hf1_m : HasDerivAt (fun s => f1 (m - s)) (-f2 (m - t)) t := by
      simpa [Function.comp_def] using (hd2 (m - t) hmm).comp t ((hasDerivAt_const t m).sub (hasDerivAt_id t))
    have hf2_p : HasDerivAt (fun s => f2 (m + s)) (f3 (m + t)) t := by
      simpa [Function.comp_def] using (hd3 (m + t) hmp).comp t ((hasDerivAt_id t).const_add m)
    have hf2_m : HasDerivAt (fun s => f2 (m - s)) (-f3 (m - t)) t := by
      simpa [Function.comp_def] using (hd3 (m - t) hmm).comp t ((hasDerivAt_const t m).sub (hasDerivAt_id t))
    have ht3 : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) t := by simpa using (hasDerivAt_id t).div_const 3
    have hA : HasDerivAt (fun s => (1 / 3 : ℝ) * (f1 (m + s) - f1 (m - s)))
        ((1 / 3 : ℝ) * (f2 (m + t) - -f2 (m - t))) t :=
      (hf1_p.sub hf1_m).const_mul (1 / 3 : ℝ)
    have hB : HasDerivAt (fun s => (s / 3) * (f2 (m + s) + f2 (m - s)))
        ((1 / 3 : ℝ) * (f2 (m + t) + f2 (m - t)) + (t / 3) * (f3 (m + t) + -f3 (m - t))) t :=
      ht3.mul (hf2_p.add hf2_m)
    refine (hA.sub hB).congr_deriv ?_
    dsimp only [F3]; ring
  have hF3_bd : ∀ t ∈ Set.Ioo (0 : ℝ) h, |F3 t| ≤ (2 / 3 * M4) * t ^ 2 := fun t ht => by
    have hsub : Set.Icc (m - t) (m + t) ⊆ Set.Icc (m - h) (m + h) :=
      Set.Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2])
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f3) (f' := f4) (s := Set.Icc (m - t) (m + t)) (C := M4)
      (fun u hu => (hd4 u (hsub hu)).hasDerivWithinAt)
      (fun u hu => by simpa [Real.norm_eq_abs] using hbd4 u (hsub hu))
      (convex_Icc (m - t) (m + t))
      (Set.left_mem_Icc.mpr (by linarith [ht.1]))
      (Set.right_mem_Icc.mpr (by linarith [ht.1]))
    simp only [Real.norm_eq_abs] at hmvt
    have hdiff : |(m + t) - (m - t)| = 2 * t := by rw [show (m + t) - (m - t) = 2 * t by ring, abs_of_nonneg (by linarith [ht.1])]
    rw [hdiff] at hmvt
    dsimp only [F3]
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith [ht.1])]
    nlinarith [ht.1]
  have hF2_0 : F2 0 = 0 := by dsimp only [F2]; simp
  have hF1_0 : F1 0 = 0 := by dsimp only [F1]; ring
  have hG_0 : G 0 = 0 := by dsimp only [G]; simp
  have hF2_bd := abs_le_of_deriv_pow_bound hh hF2_0 hF2_cont hF2_d3 hF3_bd
  have hF1_bd := abs_le_of_deriv_pow_bound hh hF1_0 hF1_cont hF1_d2 (fun t ht => hF2_bd t (Set.Ioo_subset_Icc_self ht))
  have hG_bd := abs_le_of_deriv_pow_bound hh hG_0 hG_cont hG_d1 (fun t ht => hF1_bd t (Set.Ioo_subset_Icc_self ht))
  have hfinal := hG_bd h ⟨hh, le_rfl⟩
  rw [hGh] at hfinal
  convert hfinal using 1
  push_cast; ring

/-- **Composite Simpson's Rule `O(h^4)` Error Bound over `N` Panels on `[0, B]`:**
    `|(∫_0^B f) - compositeSimpson f B N| ≤ M4 * B * h^4 / 180`, where `h = B / (2N)`. -/
theorem composite_simpson_error_bound
    {f f1 f2 f3 f4 : ℝ → ℝ} {B M4 : ℝ} {N : ℕ}
    (hB : 0 ≤ B) (hN : 1 ≤ N)
    (hd1 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f (f1 u) u)
    (hd2 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f1 (f2 u) u)
    (hd3 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f2 (f3 u) u)
    (hd4 : ∀ u ∈ Set.Icc (0 : ℝ) B, HasDerivAt f3 (f4 u) u)
    (hbd4 : ∀ u ∈ Set.Icc (0 : ℝ) B, |f4 u| ≤ M4) :
    let h := B / (2 * (N : ℝ))
    |(∫ u in (0 : ℝ)..B, f u) - compositeSimpson f B N| ≤ M4 * B * h ^ 4 / 180 := by
  dsimp only
  set h := B / (2 * (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  have hh_nn : 0 ≤ h := div_nonneg hB (by positivity)
  have h2Nh : 2 * (N : ℝ) * h = B := by dsimp only [h]; field_simp [hN_pos.ne']
  have hf_cont : ContinuousOn f (Set.Icc 0 B) :=
    continuousOn_of_forall_continuousAt fun u hu => (hd1 u hu).continuousAt
  have hint_f : IntervalIntegrable f volume 0 B := hf_cont.intervalIntegrable_of_Icc hB
  let a : ℕ → ℝ := fun j => 2 * (j : ℝ) * h
  have ha_sub : ∀ j ≤ N, a j ∈ Set.Icc (0 : ℝ) B := fun j hj => by
    dsimp only [a]
    refine ⟨by positivity, ?_⟩
    have hjR : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    nlinarith [h2Nh]
  have hsplit : (∫ u in (0 : ℝ)..B, f u) = ∑ j ∈ Finset.range N, ∫ u in a j..a (j + 1), f u := by
    have h0 : a 0 = 0 := by dsimp only [a]; simp
    have hN_eq : a N = B := by dsimp only [a]; exact h2Nh
    rw [← h0, ← hN_eq]
    symm
    refine intervalIntegral.sum_integral_adjacent_intervals fun j hj => ?_
    have hjN : j + 1 ≤ N := hj
    have hsub : Set.uIcc (a j) (a (j + 1)) ⊆ Set.uIcc 0 B := by
      rw [Set.uIcc_of_le (by dsimp only [a]; push_cast; nlinarith), Set.uIcc_of_le hB]
      exact Set.Icc_subset_Icc (ha_sub j (Nat.le_of_succ_le hjN)).1 (ha_sub (j + 1) hjN).2
    exact hint_f.mono_set hsub
  rw [hsplit]
  unfold compositeSimpson
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpanel : ∀ j ∈ Finset.range N,
      |(∫ u in a j..a (j + 1), f u) -
        (h / 3) * (f (2 * (j : ℝ) * h) + 4 * f ((2 * (j : ℝ) + 1) * h) + f ((2 * (j : ℝ) + 2) * h))| ≤
      M4 * h ^ 5 / 90 := fun j hj => by
    have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
    set m := (2 * (j : ℝ) + 1) * h
    have hlo : m - h = 2 * (j : ℝ) * h := by dsimp only [m]; ring
    have hhi : m + h = (2 * (j : ℝ) + 2) * h := by dsimp only [m]; ring
    have ha_j : a j = m - h := by dsimp only [a]; linarith
    have ha_j1 : a (j + 1) = m + h := by dsimp only [a]; push_cast; linarith
    have hsub : Set.Icc (m - h) (m + h) ⊆ Set.Icc 0 B := by
      rw [← ha_j, ← ha_j1]
      exact Set.Icc_subset_Icc (ha_sub j (Nat.le_of_succ_le hjN)).1 (ha_sub (j + 1) hjN).2
    rw [ha_j, ha_j1, ← hlo, ← hhi]
    exact simpson_panel_error_bound hh_nn (fun u hu => hd1 u (hsub hu)) (fun u hu => hd2 u (hsub hu))
      (fun u hu => hd3 u (hsub hu)) (fun u hu => hd4 u (hsub hu)) (fun u hu => hbd4 u (hsub hu))
  calc ∑ j ∈ Finset.range N, |(∫ u in a j..a (j + 1), f u) -
          (h / 3) * (f (2 * (j : ℝ) * h) + 4 * f ((2 * (j : ℝ) + 1) * h) + f ((2 * (j : ℝ) + 2) * h))|
      ≤ ∑ _j ∈ Finset.range N, (M4 * h ^ 5 / 90) := Finset.sum_le_sum hpanel
    _ = (N : ℝ) * (M4 * h ^ 5 / 90) := by simp
    _ = M4 * (2 * (N : ℝ) * h) * h ^ 4 / 180 := by ring
    _ = M4 * B * h ^ 4 / 180 := by rw [h2Nh]

end

#print axioms jensenPoly_deg3_hyperbolic_iff_turan_deficit_jump
#print axioms compact_interval_brascampLieb_uSq
#print axioms Ioi_brascampLieb_uSq
#print axioms moment_cramerRao_lower_bound
#print axioms brascampLieb_quadratic_bootstrap
#print axioms simpson_panel_error_bound
#print axioms composite_simpson_error_bound

end ExactFlickerTheorem.RiemannHypothesis.Research.CubicTuranBrascampLiebEngine
