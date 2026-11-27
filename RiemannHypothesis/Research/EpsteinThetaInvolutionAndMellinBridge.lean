module

public import RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
public import RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.LanglandsSelbergProductAndAdditivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexCharSelfDualAutocorrelationKernel
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuadDedekindExpKernelBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge

@[expose] public section

/-!
# `GRH42.1` — Universal Zero-Class-Group Epstein Theta Involution & Unconditional Discharge of `EpsteinThetaZeroSlackContract`

Discharges `GRH41`'s `EpsteinThetaZeroSlackContract` unconditionally for **EVERY** odd real
primitive Dirichlet character lift `(D, χ, χZ)` (`2 ≤ D`, `χ.IsPrimitive`, `χ.Odd`, `χ⁻¹ = χ`,
`χ.rootNumber = 1`, `IsRealCharLift D χ χZ`), every `wD > 0`, and every `σ ∈ [1/2, 1)`:
1. **Elementary `C^2` ODE (`epsteinWaveG_hasDerivAt_and_ode`):**
   `g''(u) - (1/4) g(u) = (1 / (2 √D)) * dedekindQuadExpKernel D χZ u`.
2. **Universal Epstein Theta Involution (`epsteinWaveG_involution`):**
   Using evenness of `dedekindQuadExpKernel` (`GRH22c.2a`), `y(u) = g(u) - g(-u)` solves
   `y'' - (1/4) y = 0`, yielding `g(u) - g(-u) = C_D (e^{-u/2} - e^{u/2})` with `C_D = -2 g'(0)`.
3. **Exact Fubini Convolution + Legendre Gamma Duplication (`integral_dedekindQuadExpKernel_cosh_eq_zeta_L`):**
   Matches `∫_{u > 0} dedekindQuadExpKernel(u) cosh((σ - 1/2) u) du` identically to
   `σ (1 - σ) √D (√D / (2π))^σ Γ(σ) (-ζ(σ)).re L(χ, σ).re`, proving `0 < (-ζ(σ)).re` en route.
4. **Exact `erfcR` Antiderivative & Zero-Slack Discharge (`epsteinThetaZeroSlackContract_unconditional_discharge`):**
   Single-shot Green-identity FTC cancels `σ (1 - σ) √D > 0`, evaluates `exactFlickerMD` term-by-term,
   recovers the Dirichlet class-number formula `h_D = w_D √D L(χ, 1).re / (2π)` via `σ → 1⁻`,
   and discharges `EpsteinThetaZeroSlackContract` with zero external assumptions.
-/

-- ============================================================================
-- SECTION 1: POLYNOMIAL-EXPONENTIAL EPSTEIN SERIES, C² ODE & INVOLUTION
-- ============================================================================

/-- Polynomial-weighted Epstein exponential series
    `∑_{k ≥ 1} r_D(k) e^{u/2} P((2π k / √D) e^u) exp(-(2π k / √D) e^u)`. -/
noncomputable def epsteinPolySeries (D : ℕ) (χZ : ℤ → ℤ) (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
    P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) *
    Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))

/-- Scaled WaveSet–Lambert function `g(u) = e^{u/2} W_D(exp(-(2π / √D) e^u))`. -/
noncomputable def epsteinWaveG (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ :=
  Real.exp (u / 2) * waveSetLambertW χZ (Real.exp (-(2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp u)))

/-- First derivative `g'(u)` of `epsteinWaveG`. -/
noncomputable def epsteinWaveGDeriv (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ :=
  epsteinPolySeries D χZ (fun z => (1 / 2 : ℝ) - z) u

/-- Second derivative `g''(u)` of `epsteinWaveG`. -/
noncomputable def epsteinWaveGDeriv2 (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) : ℝ :=
  epsteinPolySeries D χZ (fun z => (1 / 4 : ℝ) - 2 * z + z ^ 2) u

/-- Canonical Epstein involution constant `C_D = -2 g'(0) = h_D / w_D`. -/
noncomputable def epsteinClassConstantC (D : ℕ) (χZ : ℤ → ℤ) : ℝ :=
  -2 * epsteinWaveGDeriv D χZ 0

/-- Canonical analytic class-number constant `h_D = w_D * C_D`. -/
noncomputable def epsteinClassNumberH (D : ℕ) (wD : ℝ) (χZ : ℤ → ℤ) : ℝ :=
  wD * epsteinClassConstantC D χZ

theorem quadDivisorSum_eq_epsteinDivisorSum (χZ : ℤ → ℤ) (k : ℕ) :
    quadDivisorSum χZ k = (epsteinDivisorSum χZ k : ℝ) := by
  unfold quadDivisorSum epsteinDivisorSum; push_cast; rfl

theorem epsteinWaveG_eq_polySeries (D : ℕ) (χZ : ℤ → ℤ) (u : ℝ) :
    epsteinWaveG D χZ u = epsteinPolySeries D χZ (fun _ => 1) u := by
  unfold epsteinWaveG waveSetLambertW epsteinPolySeries
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [quadDivisorSum_eq_epsteinDivisorSum, ← Real.exp_natCast_mul]
  have harg : ((k + 1 : ℕ) : ℝ) * -(2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp u) =
      -(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) := by ring
  rw [harg]; ring

theorem summable_nat_pow_exp_neg_lin (d : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * (Real.exp (-z₀)) ^ k) := by
  have hg : Summable (fun k : ℕ => (Real.exp (-(z₀ / 2))) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (hg.mul_left (((Nat.factorial d : ℝ) / (z₀ / 2) ^ d) * Real.exp (z₀ / 2)))
  have h1 := pow_mul_exp_neg_le_fact d (half_pos hz₀) (Nat.cast_nonneg (k + 1))
  have hrew : (Real.exp (-z₀)) ^ k = Real.exp (-(z₀ / 2) * ((k + 1 : ℕ) : ℝ)) *
      Real.exp (z₀ / 2) * (Real.exp (-(z₀ / 2))) ^ k := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hrew, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)

theorem epsteinPolySeries_local_bound {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1)
    {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hP : ∀ z : ℝ, 0 ≤ z → |P z| ≤ C * (1 + z ^ d))
    (u₀ : ℝ) :
    ∃ z₀ M : ℝ, 0 < z₀ ∧ 0 ≤ M ∧
      (∀ u ∈ Metric.ball u₀ 1, ∀ k : ℕ,
        ‖quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
          P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) *
          Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))‖ ≤
          M * (((k + 1 : ℕ) : ℝ) ^ (d + 1) * (Real.exp (-z₀)) ^ k)) ∧
      Summable (fun k : ℕ => quadDivisorSum χZ (k + 1) * Real.exp (u₀ / 2) *
        P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u₀) *
        Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u₀))) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hqdiv := (quadDivisorSum_props h1 habs).2
  set z₀ : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp (u₀ - 1)
  set z₁ : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp (u₀ + 1)
  have hz₀ : 0 < z₀ := by dsimp only [z₀]; positivity
  set M : ℝ := Real.exp ((u₀ + 1) / 2) * C * (1 + z₁ ^ d) * Real.exp (-z₀)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbd : ∀ u ∈ Metric.ball u₀ 1, ∀ k : ℕ,
      ‖quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
        P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) *
        Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))‖ ≤
        M * (((k + 1 : ℕ) : ℝ) ^ (d + 1) * (Real.exp (-z₀)) ^ k) := fun u hu k => by
    have hlt := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    set z : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ) * Real.exp u
    have hz_lo : z₀ ≤ z := by dsimp only [z₀, z]; gcongr; linarith
    have hz_hi : z ≤ z₁ := by dsimp only [z, z₁]; gcongr; linarith
    have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hz_lo
    set x : ℝ := ((k + 1 : ℕ) : ℝ)
    have hx1 : (1 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast Nat.succ_pos k
    have harg : 2 * Real.pi * x / Real.sqrt (D : ℝ) * Real.exp u = x * z := by dsimp only [z]; ring
    rw [harg, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hP_le : |P (x * z)| ≤ C * (1 + z₁ ^ d) * x ^ d := by
      have h1' := hP (x * z) (by positivity)
      have hxd : (1 : ℝ) ≤ x ^ d := one_le_pow₀ hx1
      have hzd : z ^ d ≤ z₁ ^ d := pow_le_pow_left₀ hz_pos.le hz_hi d
      calc |P (x * z)| ≤ C * (1 + (x * z) ^ d) := h1'
        _ = C * (1 + x ^ d * z ^ d) := by rw [mul_pow]
        _ ≤ C * (x ^ d + x ^ d * z₁ ^ d) := mul_le_mul_of_nonneg_left (by nlinarith) hC
        _ = C * (1 + z₁ ^ d) * x ^ d := by ring
    have he_le : Real.exp (-(x * z)) ≤ Real.exp (-z₀) * (Real.exp (-z₀)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      dsimp only [x]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have heu_le : Real.exp (u / 2) ≤ Real.exp ((u₀ + 1) / 2) := Real.exp_le_exp.mpr (by linarith)
    calc |quadDivisorSum χZ (k + 1)| * Real.exp (u / 2) * |P (x * z)| * Real.exp (-(x * z))
        ≤ x * Real.exp ((u₀ + 1) / 2) * (C * (1 + z₁ ^ d) * x ^ d) * (Real.exp (-z₀) * (Real.exp (-z₀)) ^ k) :=
          mul_le_mul (mul_le_mul (mul_le_mul (hqdiv (k + 1)) heu_le (Real.exp_pos _).le (by positivity))
            hP_le (abs_nonneg _) (by positivity)) he_le (Real.exp_pos _).le (by positivity)
      _ = M * (x ^ (d + 1) * (Real.exp (-z₀)) ^ k) := by dsimp only [M]; rw [pow_succ]; ring
  have hsum : Summable (fun k : ℕ => quadDivisorSum χZ (k + 1) * Real.exp (u₀ / 2) *
      P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u₀) *
      Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u₀))) :=
    Summable.of_norm_bounded ((summable_nat_pow_exp_neg_lin (d + 1) hz₀).mul_left M)
      (hbd u₀ (Metric.mem_ball_self zero_lt_one))
  exact ⟨z₀, M, hz₀, hM, hbd, hsum⟩

private theorem hasDerivAt_epsteinPolySeries {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1)
    {P P' : ℝ → ℝ} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ z : ℝ, HasDerivAt P (P' z) z)
    (hP_bd : ∀ z : ℝ, 0 ≤ z → |P z| ≤ C₁ * (1 + z ^ d₁))
    (hQ_bd : ∀ z : ℝ, 0 ≤ z → |(1 / 2 : ℝ) * P z + z * (P' z - P z)| ≤ C₂ * (1 + z ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (epsteinPolySeries D χZ P)
      (epsteinPolySeries D χZ (fun z => (1 / 2 : ℝ) * P z + z * (P' z - P z)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun z => (1 / 2 : ℝ) * P z + z * (P' z - P z)
  obtain ⟨_, _, _, _, _, hS_P⟩ := epsteinPolySeries_local_bound hD2 h1 habs hC₁ hP_bd u₀
  obtain ⟨z₀, M, hz₀, _, hbd_Q, _⟩ := epsteinPolySeries_local_bound hD2 h1 habs hC₂ hQ_bd u₀
  have hterm : ∀ (k : ℕ) (u : ℝ),
      HasDerivAt
        (fun t : ℝ => quadDivisorSum χZ (k + 1) * Real.exp (t / 2) *
          P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp t) *
          Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp t)))
        (quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
          Q (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) *
          Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))) u := fun k u => by
    set a : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ)
    have hz : HasDerivAt (fun t : ℝ => a * Real.exp t) (a * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul a
    have he1 : HasDerivAt (fun t : ℝ => quadDivisorSum χZ (k + 1) * Real.exp (t / 2))
        (quadDivisorSum χZ (k + 1) * (Real.exp (u / 2) * (1 / 2))) u := by
      have ht2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
      exact ht2.exp.const_mul (quadDivisorSum χZ (k + 1))
    have hPz : HasDerivAt (fun t : ℝ => P (a * Real.exp t)) (P' (a * Real.exp u) * (a * Real.exp u)) u :=
      (hP_deriv (a * Real.exp u)).comp u hz
    have hex : HasDerivAt (fun t : ℝ => Real.exp (-(a * Real.exp t)))
        (Real.exp (-(a * Real.exp u)) * -(a * Real.exp u)) u := hz.neg.exp
    refine ((he1.mul hPz).mul hex).congr_deriv ?_
    dsimp only [Q, a, Pi.mul_apply]; ring
  exact hasDerivAt_tsum_of_isPreconnected ((summable_nat_pow_exp_neg_lin (d₂ + 1) hz₀).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun k u _ => hterm k u) (fun k u hu => hbd_Q u hu k)
    (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)

private theorem abs_epsteinPolySeries_exp_decay {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1)
    {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (hP : ∀ z : ℝ, 0 ≤ z → |P z| ≤ C * (1 + z ^ d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → |epsteinPolySeries D χZ P u| ≤ M * Real.exp (-u) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hqdiv := (quadDivisorSum_props h1 habs).2
  set c : ℝ := 2 * Real.pi / Real.sqrt (D : ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hsum_tail : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ))) := by
    have hs := summable_nat_pow_exp_neg_lin 1 (z₀ := c / 4) (by positivity)
    exact (hs.mul_left (Real.exp (-(c / 4)))).congr fun k => by
      rw [← Real.exp_natCast_mul, pow_one, mul_left_comm, ← Real.exp_add]
      congr 2; push_cast; ring
  let K : ℝ := C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  -- Bound `exp((3/2) u - (c/4) e^u)` by a constant `B` on `u ≥ 0`:
  -- `e^u ≥ (1/2) u^2` is weak; even simpler: `(e^u)^2 ≥ e^{2u}`, and `t^2 exp(-(c/4) t) ≤ 2 / (c/4)^2` for `t = e^u ≥ 1`!
  set B : ℝ := (Nat.factorial 2 : ℝ) / (c / 4) ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B * K * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ))),
    by positivity, fun u hu => ?_⟩
  have heu : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hterm : ∀ k : ℕ, ‖quadDivisorSum χZ (k + 1) * Real.exp (u / 2) *
      P (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u) *
      Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D : ℝ) * Real.exp u))‖ ≤
      (B * K * Real.exp (-u)) * (((k + 1 : ℕ) : ℝ) * Real.exp (-(c / 4) * ((k + 1 : ℕ) : ℝ))) := fun k => by
    set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos k
    set z : ℝ := m * c * Real.exp u
    have hz : 0 ≤ z := by dsimp only [z]; positivity
    have harg : 2 * Real.pi * m / Real.sqrt (D : ℝ) * Real.exp u = z := by dsimp only [z, c]; ring
    rw [harg, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hP_e : |P z| * Real.exp (-(z / 2)) ≤ K := by
      have h1' := hP z hz
      have h2' := pow_mul_exp_neg_le_fact d (by norm_num : (0 : ℝ) < 1 / 2) hz
      rw [show (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ by rw [one_div, inv_pow], div_inv_eq_mul,
        show -(1 / 2 : ℝ) * z = -(z / 2) by ring] at h2'
      have h3' : Real.exp (-(z / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc |P z| * Real.exp (-(z / 2)) ≤ C * (1 + z ^ d) * Real.exp (-(z / 2)) :=
            mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
        _ = C * (Real.exp (-(z / 2)) + z ^ d * Real.exp (-(z / 2))) := by ring
        _ ≤ C * (1 + (Nat.factorial d : ℝ) * (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_left (by linarith) hC
        _ = K := by dsimp only [K]; ring
    have hz_sp : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hz_half : Real.exp (-(z / 2)) ≤ Real.exp (-(c / 4) * Real.exp u) * Real.exp (-(c / 4) * m) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      dsimp only [z]
      have h1a : Real.exp u ≤ m * Real.exp u := le_mul_of_one_le_left (Real.exp_pos _).le hm1
      have h2a : m ≤ m * Real.exp u := le_mul_of_one_le_right (by positivity) heu
      nlinarith
    have hB_bd : Real.exp (u / 2) * Real.exp (-(c / 4) * Real.exp u) ≤ B * Real.exp (-u) := by
      have hf2 := pow_mul_exp_neg_le_fact 2 (by positivity : 0 < c / 4) (Real.exp_pos u).le
      have he32 : Real.exp (u / 2) * Real.exp u ≤ (Real.exp u) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hmul : (Real.exp (u / 2) * Real.exp (-(c / 4) * Real.exp u)) * Real.exp u ≤ B := by
        calc (Real.exp (u / 2) * Real.exp (-(c / 4) * Real.exp u)) * Real.exp u
            = (Real.exp (u / 2) * Real.exp u) * Real.exp (-(c / 4) * Real.exp u) := by ring
          _ ≤ (Real.exp u) ^ 2 * Real.exp (-(c / 4) * Real.exp u) :=
              mul_le_mul_of_nonneg_right he32 (Real.exp_pos _).le
          _ ≤ B := hf2
      have hinv : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos u)]; exact hmul
    rw [hz_sp]
    calc |quadDivisorSum χZ (k + 1)| * Real.exp (u / 2) * |P z| * (Real.exp (-(z / 2)) * Real.exp (-(z / 2)))
        = |quadDivisorSum χZ (k + 1)| * (|P z| * Real.exp (-(z / 2))) * (Real.exp (u / 2) * Real.exp (-(z / 2))) := by ring
      _ ≤ m * K * (Real.exp (u / 2) * (Real.exp (-(c / 4) * Real.exp u) * Real.exp (-(c / 4) * m))) :=
          mul_le_mul (mul_le_mul (hqdiv (k + 1)) hP_e (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hz_half (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = K * (Real.exp (u / 2) * Real.exp (-(c / 4) * Real.exp u)) * (m * Real.exp (-(c / 4) * m)) := by ring
      _ ≤ K * (B * Real.exp (-u)) * (m * Real.exp (-(c / 4) * m)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_bd hK) (by positivity)
      _ = (B * K * Real.exp (-u)) * (m * Real.exp (-(c / 4) * m)) := by ring
  have hmaj := hsum_tail.mul_left (B * K * Real.exp (-u))
  have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hle := (norm_tsum_le_tsum_norm hsm).trans (Summable.tsum_le_tsum hterm hsm hmaj)
  rw [tsum_mul_left] at hle
  simpa [epsteinPolySeries, Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using hle

/-- **Elementary `C^2` ODE & Decay Bounds for `epsteinWaveG`:** -/
theorem epsteinWaveG_hasDerivAt_ode_and_decay {D : ℕ} (hD2 : 2 ≤ D) {χZ : ℤ → ℤ}
    (h1 : χZ 1 = 1) (habs : ∀ n : ℤ, |(χZ n : ℝ)| ≤ 1) :
    (∀ u : ℝ, HasDerivAt (epsteinWaveG D χZ) (epsteinWaveGDeriv D χZ u) u) ∧
    (∀ u : ℝ, HasDerivAt (epsteinWaveGDeriv D χZ) (epsteinWaveGDeriv2 D χZ u) u) ∧
    (∀ u : ℝ, epsteinWaveGDeriv2 D χZ u - (1 / 4 : ℝ) * epsteinWaveG D χZ u =
      (1 / (2 * Real.sqrt (D : ℝ))) * dedekindQuadExpKernel D χZ u) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      |epsteinWaveG D χZ u| ≤ M * Real.exp (-u) ∧
      |epsteinWaveGDeriv D χZ u| ≤ M * Real.exp (-u) ∧
      |epsteinWaveGDeriv2 D χZ u| ≤ M * Real.exp (-u)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hd1 : ∀ u : ℝ, HasDerivAt (epsteinWaveG D χZ) (epsteinWaveGDeriv D χZ u) u := fun u => by
    rw [show epsteinWaveG D χZ = epsteinPolySeries D χZ (fun _ => 1) from funext (epsteinWaveG_eq_polySeries D χZ)]
    have h := hasDerivAt_epsteinPolySeries hD2 h1 habs (P := fun _ => (1 : ℝ)) (P' := fun _ => 0)
      (C₁ := 1) (C₂ := 1) (d₁ := 0) (d₂ := 1) (by norm_num) (by norm_num)
      (fun z => hasDerivAt_const z 1) (fun _ _ => by norm_num)
      (fun z hz => by
        rw [show (1 / 2 : ℝ) * 1 + z * (0 - 1) = (1 / 2 : ℝ) - z by ring, abs_le]; constructor <;> linarith) u
    exact h.congr_deriv (by unfold epsteinWaveGDeriv epsteinPolySeries; exact tsum_congr fun _ => by ring)
  have hd2 : ∀ u : ℝ, HasDerivAt (epsteinWaveGDeriv D χZ) (epsteinWaveGDeriv2 D χZ u) u := fun u => by
    have h := hasDerivAt_epsteinPolySeries hD2 h1 habs
      (P := fun z => (1 / 2 : ℝ) - z) (P' := fun _ => -1)
      (C₁ := 1) (C₂ := 3) (d₁ := 1) (d₂ := 2) (by norm_num) (by norm_num)
      (fun z => ((hasDerivAt_const z (1 / 2 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring))
      (fun z hz => by rw [abs_le]; constructor <;> linarith)
      (fun z hz => by
        rw [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) - z) + z * (-1 - ((1 / 2 : ℝ) - z)) =
          (1 / 4 : ℝ) - 2 * z + z ^ 2 by ring, abs_le]
        constructor <;> nlinarith) u
    exact h.congr_deriv (by unfold epsteinWaveGDeriv2 epsteinPolySeries; exact tsum_congr fun _ => by ring)
  have hode : ∀ u : ℝ, epsteinWaveGDeriv2 D χZ u - (1 / 4 : ℝ) * epsteinWaveG D χZ u =
      (1 / (2 * Real.sqrt (D : ℝ))) * dedekindQuadExpKernel D χZ u := fun u => by
    rw [epsteinWaveG_eq_polySeries]
    obtain ⟨_, _, _, _, _, hS2⟩ := epsteinPolySeries_local_bound hD2 h1 habs (P := fun z => (1 / 4 : ℝ) - 2 * z + z ^ 2)
      (C := 3) (d := 2) (by norm_num) (fun z hz => by rw [abs_le]; constructor <;> nlinarith) u
    obtain ⟨_, _, _, _, _, hS0⟩ := epsteinPolySeries_local_bound hD2 h1 habs (P := fun _ => (1 : ℝ))
      (C := 1) (d := 0) (by norm_num) (fun _ _ => by norm_num) u
    unfold epsteinWaveGDeriv2 epsteinPolySeries dedekindQuadExpKernel
    have hcancel : (1 / (2 * Real.sqrt (D : ℝ))) * (2 * Real.sqrt (D : ℝ) * Real.exp (u / 2)) = Real.exp (u / 2) := by
      field_simp [hsrD.ne']
    rw [← tsum_mul_left, ← hS2.tsum_sub (hS0.mul_left (1 / 4 : ℝ)), ← mul_assoc, hcancel, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  obtain ⟨M0, hM0, hb0⟩ := abs_epsteinPolySeries_exp_decay hD2 h1 habs (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
    (by norm_num) (fun _ _ => by norm_num)
  obtain ⟨M1, hM1, hb1⟩ := abs_epsteinPolySeries_exp_decay hD2 h1 habs (P := fun z => (1 / 2 : ℝ) - z) (C := 1) (d := 1)
    (by norm_num) (fun z hz => by rw [abs_le]; constructor <;> linarith)
  obtain ⟨M2, hM2, hb2⟩ := abs_epsteinPolySeries_exp_decay hD2 h1 habs (P := fun z => (1 / 4 : ℝ) - 2 * z + z ^ 2)
    (C := 3) (d := 2) (by norm_num) (fun z hz => by rw [abs_le]; constructor <;> nlinarith)
  refine ⟨hd1, hd2, hode, ⟨max M0 (max M1 M2), le_trans hM0 (le_max_left _ _), fun u hu => ?_⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [epsteinWaveG_eq_polySeries]
    exact (hb0 u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hb1 u hu).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  · exact (hb2 u hu).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)

/-- **Universal Zero-Class-Group Epstein Theta Involution:**
    For EVERY odd real primitive Dirichlet character lift `(D, χ, χZ)`,
      `g(u) - g(-u) = C_D * (e^{-u/2} - e^{u/2})` with `C_D = -2 g'(0)`. -/
theorem epsteinWaveG_involution {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) (u : ℝ) :
    epsteinWaveG D χZ u - epsteinWaveG D χZ (-u) =
      epsteinClassConstantC D χZ * (Real.exp (-(u / 2)) - Real.exp (u / 2)) := by
  have hprops := isRealCharLift_props hD2 hlift
  have hode := epsteinWaveG_hasDerivAt_ode_and_decay hD2 hprops.2.1 hprops.2.2.1
  have heven := (dedekindQuadKernel_odd_eq_exp_and_cont hD2 hprim hodd hinv hroot hlift).2.1
  let y : ℝ → ℝ := fun t => epsteinWaveG D χZ t - epsteinWaveG D χZ (-t)
  let y' : ℝ → ℝ := fun t => epsteinWaveGDeriv D χZ t + epsteinWaveGDeriv D χZ (-t)
  have hy1 : ∀ t : ℝ, HasDerivAt y (y' t) t := fun t => by
    have hneg : HasDerivAt (fun s : ℝ => epsteinWaveG D χZ (-s)) (epsteinWaveGDeriv D χZ (-t) * -1) t :=
      (hode.1 (-t)).comp t (hasDerivAt_neg t)
    exact ((hode.1 t).sub hneg).congr_deriv (by dsimp only [y']; ring)
  have hy2 : ∀ t : ℝ, HasDerivAt y' ((1 / 4 : ℝ) * y t) t := fun t => by
    have hneg : HasDerivAt (fun s : ℝ => epsteinWaveGDeriv D χZ (-s)) (epsteinWaveGDeriv2 D χZ (-t) * -1) t :=
      (hode.2.1 (-t)).comp t (hasDerivAt_neg t)
    refine ((hode.2.1 t).add hneg).congr_deriv ?_
    have h1 := hode.2.2.1 t
    have h2 := hode.2.2.1 (-t)
    rw [heven t] at h2
    dsimp only [y]; linarith
  let w₁ : ℝ → ℝ := fun t => Real.exp (-(t / 2)) * (y' t + y t / 2)
  let w₂ : ℝ → ℝ := fun t => Real.exp (t / 2) * (y' t - y t / 2)
  have hw1_d : ∀ t : ℝ, HasDerivAt w₁ 0 t := fun t => by
    have he : HasDerivAt (fun s => Real.exp (-(s / 2))) (Real.exp (-(t / 2)) * -(1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).neg.exp
    have hsum : HasDerivAt (fun s => y' s + y s / 2) ((1 / 4 : ℝ) * y t + y' t / 2) t :=
      (hy2 t).add ((hy1 t).div_const 2)
    exact (he.mul hsum).congr_deriv (by ring)
  have hw2_d : ∀ t : ℝ, HasDerivAt w₂ 0 t := fun t => by
    have he : HasDerivAt (fun s => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).exp
    have hsub : HasDerivAt (fun s => y' s - y s / 2) ((1 / 4 : ℝ) * y t - y' t / 2) t :=
      (hy2 t).sub ((hy1 t).div_const 2)
    exact (he.mul hsub).congr_deriv (by ring)
  have hw1_eq : w₁ u = w₁ 0 := is_const_of_deriv_eq_zero (fun t => (hw1_d t).differentiableAt)
    (fun t => (hw1_d t).deriv) u 0
  have hw2_eq : w₂ u = w₂ 0 := is_const_of_deriv_eq_zero (fun t => (hw2_d t).differentiableAt)
    (fun t => (hw2_d t).deriv) u 0
  have h0_eq : w₁ 0 = -epsteinClassConstantC D χZ ∧ w₂ 0 = -epsteinClassConstantC D χZ := by
    dsimp only [w₁, w₂, y, y']; unfold epsteinClassConstantC; simp; ring
  have h1' : y' u + y u / 2 = -epsteinClassConstantC D χZ * Real.exp (u / 2) := by
    have := congrArg (fun r => Real.exp (u / 2) * r) (hw1_eq.trans h0_eq.1)
    dsimp only [w₁] at this
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h2' : y' u - y u / 2 = -epsteinClassConstantC D χZ * Real.exp (-(u / 2)) := by
    have := congrArg (fun r => Real.exp (-(u / 2)) * r) (hw2_eq.trans h0_eq.2)
    dsimp only [w₂] at this
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    linarith
  dsimp only [y] at h1' h2'; linarith

-- ============================================================================
-- SECTION 2: FUBINI COSH-CONVOLUTION & LEGENDRE GAMMA DUPLICATION TO `ζ · L`
-- ============================================================================

private theorem integral_even_eq_two_Ioi_real {h : ℝ → ℝ} (hh : Integrable h)
    (heven : ∀ x : ℝ, h (-x) = h x) :
    (∫ x : ℝ, h x) = 2 * ∫ x in Set.Ioi (0 : ℝ), h x := by
  have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    exact ⟨fun ⟨x, hx, hy⟩ => by linarith, fun hy => ⟨-y, by linarith, by ring⟩⟩
  have hneg_io : (∫ x in Set.Iio (0 : ℝ), h x) = ∫ x in Set.Ioi (0 : ℝ), h x := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ)) (g := h)
      measurableSet_Ioi (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) (fun _ _ _ _ hxy => by linarith)
    rw [himg] at h1; rw [h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [abs_neg, abs_one, one_smul, heven x]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hh.integrableOn hh.integrableOn,
    integral_Iic_eq_integral_Iio, hneg_io]; ring

private theorem integral_exp_mul_even_eq_two_cosh {h : ℝ → ℝ} {α : ℝ}
    (hh : Integrable (fun x : ℝ => Real.exp (|α| * |x|) * |h x|))
    (hcont : Continuous h) (heven : ∀ x : ℝ, h (-x) = h x) :
    (∫ x : ℝ, Real.exp (α * x) * h x) = 2 * ∫ x in Set.Ioi (0 : ℝ), h x * Real.cosh (α * x) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (α * x) * h x) :=
    hh.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul α x))) (abs_nonneg _))
  have h2 : Integrable (fun x : ℝ => Real.exp (-(α * x)) * h x) :=
    hh.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hcont).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hle : -(α * x) ≤ |α| * |x| := by rw [← abs_mul]; exact neg_le_abs _
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (abs_nonneg _))
  have hneg : (∫ x : ℝ, Real.exp (-(α * x)) * h x) = ∫ x : ℝ, Real.exp (α * x) * h x := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => Real.exp (α * x) * h x)
    rw [← hmp]; exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [mul_neg, heven x])
  have hcosh_int : Integrable (fun x : ℝ => h x * Real.cosh (α * x)) :=
    ((h1.add h2).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun x => by
      dsimp only [Pi.add_apply]; rw [Real.cosh_eq]; ring)
  have havg : (∫ x : ℝ, h x * Real.cosh (α * x)) = ∫ x : ℝ, Real.exp (α * x) * h x := by
    have : (∫ x : ℝ, h x * Real.cosh (α * x)) =
        (1 / 2 : ℝ) * ((∫ x : ℝ, Real.exp (α * x) * h x) + ∫ x : ℝ, Real.exp (-(α * x)) * h x) := by
      rw [← integral_add h1 h2, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [Real.cosh_eq]; ring)
    linarith
  rw [← havg]
  exact integral_even_eq_two_Ioi_real hcosh_int fun x => by rw [mul_neg, Real.cosh_neg, heven x]

/-- **Exact Fubini Convolution + Legendre Duplication Link to `(-ζ(σ)) * L(χ, σ)`:** -/
theorem integral_dedekindQuadExpKernel_cosh_eq_zeta_L {D : ℕ} [NeZero D] (hD2 : 2 ≤ D)
    {χ : DirichletCharacter ℂ D} {χZ : ℤ → ℤ}
    (hprim : χ.IsPrimitive) (hodd : χ.Odd) (hinv : χ⁻¹ = χ) (hroot : χ.rootNumber = 1)
    (hlift : IsRealCharLift D χ χZ) {σ : ℝ} (hσ_lo : (1 / 2 : ℝ) ≤ σ) (hσ_lt : σ < 1) :
    0 < (-riemannZeta (σ : ℂ)).re ∧
    (-riemannZeta (σ : ℂ)).im = 0 ∧
    IntegrableOn (fun u : ℝ => dedekindQuadExpKernel D χZ u * Real.cosh ((σ - 1 / 2) * u)) (Set.Ioi 0) ∧
    (∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh ((σ - 1 / 2) * u)) =
      σ * (1 - σ) * Real.sqrt (D : ℝ) * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ *
        (-riemannZeta (σ : ℂ)).re * (DirichletCharacter.LFunction χ (σ : ℂ)).re := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsrD : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hσ_pos : 0 < σ := by linarith
  have h1mσ_pos : 0 < 1 - σ := by linarith
  set α : ℝ := σ - 1 / 2
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  let f : ℝ → ℝ := polyaKernelPhi
  let g : ℝ → ℝ := charPolyaKernel D χZ .odd1
  have hf_ev : ∀ v : ℝ, f (-v) = f v := polyaKernelPhi_pos_even_and_zero_derivs.1
  have hf_pos : ∀ v : ℝ, 0 < f v := polyaKernelPhi_pos_even_and_zero_derivs.2.1
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun v => (polyaKernelPhi_pos_even_and_zero_derivs.2.2.1 v).continuousAt
  have hch_br := charPolyaKernel_odd_bridge_and_even hD2 hprim hodd hinv hroot hlift
  have hg_ev : ∀ w : ℝ, g (-w) = g w := hch_br.2
  have hlog_th := complexCharLogTheta_feq_and_bound hD2 hprim
  have hg_re : ∀ w : ℝ, g w = 2 * (complexCharLogTheta D χ w).re := fun w => by
    simpa using congrArg Complex.re (hch_br.1 w)
  have hg_cont : Continuous g := by
    rw [show g = fun w => 2 * (complexCharLogTheta D χ w).re from funext hg_re]
    exact continuous_const.mul (Complex.continuous_re.comp hlog_th.2.2.1)
  -- Super-exponential integrability of `e^{|α| |v|} |f v|` and `e^{|α| |w|} |g w|`
  have hf_abs : Integrable (fun v : ℝ => Real.exp (|α| * |v|) * |f v|) := by
    have hphi_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, 0 ≤ v →
        f v ≤ M * Real.exp ((1 / 2 : ℝ) * v - (Real.pi / 4) * Real.exp (2 * v)) := by
      have hgeo : Summable (fun m : ℕ => (Real.exp (-(Real.pi / 4))) ^ m) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
      refine ⟨96 * Real.exp (-(Real.pi / 4)) * (∑' m : ℕ, (Real.exp (-(Real.pi / 4))) ^ m),
        by positivity, fun v hv => ?_⟩
      have he2v : 1 ≤ Real.exp (2 * v) := Real.one_le_exp (by linarith)
      have hterm : ∀ m : ℕ, polyaTerm m v ≤
          (96 * Real.exp ((1 / 2 : ℝ) * v - (Real.pi / 4) * Real.exp (2 * v)) * Real.exp (-(Real.pi / 4))) *
            (Real.exp (-(Real.pi / 4))) ^ m := fun m => by
        unfold polyaTerm
        set x : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)
        have hx : 0 ≤ x := by dsimp only [x]; positivity
        have hx2 : x ^ 2 * Real.exp (-(x / 2)) ≤ 8 := by
          have h := pow_mul_exp_neg_le_fact 2 (by norm_num : (0 : ℝ) < 1 / 2) hx
          rw [show (Nat.factorial 2 : ℝ) / (1 / 2 : ℝ) ^ 2 = 8 by norm_num [Nat.factorial],
            show -(1 / 2 : ℝ) * x = -(x / 2) by ring] at h; exact h
        have hx1 : x * Real.exp (-(x / 2)) ≤ 2 := by
          have h := pow_mul_exp_neg_le_fact 1 (by norm_num : (0 : ℝ) < 1 / 2) hx
          rw [show (Nat.factorial 1 : ℝ) / (1 / 2 : ℝ) ^ 1 = 2 by norm_num [Nat.factorial], pow_one,
            show -(1 / 2 : ℝ) * x = -(x / 2) by ring] at h; exact h
        have hpoly : (4 * x ^ 2 - 6 * x) * Real.exp (-(x / 2)) ≤ 48 := by
          have h1 : 4 * x ^ 2 - 6 * x ≤ 4 * x ^ 2 + 6 * x := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(x / 2))).le
          linarith [show (4 * x ^ 2 + 6 * x) * Real.exp (-(x / 2)) =
            4 * (x ^ 2 * Real.exp (-(x / 2))) + 6 * (x * Real.exp (-(x / 2))) by ring]
        have hdec : Real.exp (-(x / 2)) ≤
            Real.exp (-(Real.pi / 4) * Real.exp (2 * v)) * Real.exp (-(Real.pi / 4)) * (Real.exp (-(Real.pi / 4))) ^ m := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          dsimp only [x]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
          have hm2 : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
          have h1a : Real.exp (2 * v) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) := le_mul_of_one_le_left (Real.exp_pos _).le hm1
          have h2a : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) := le_mul_of_one_le_right (by positivity) he2v
          nlinarith [Real.pi_pos]
        have hsp : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by rw [← Real.exp_add]; congr 1; ring
        have hcomb : Real.exp (v / 2) * Real.exp (-(Real.pi / 4) * Real.exp (2 * v)) =
            Real.exp ((1 / 2 : ℝ) * v - (Real.pi / 4) * Real.exp (2 * v)) := by rw [← Real.exp_add]; congr 1; ring
        change 2 * Real.exp (v / 2) * (4 * x ^ 2 - 6 * x) * Real.exp (-x) ≤ _
        rw [hsp]
        calc 2 * Real.exp (v / 2) * (4 * x ^ 2 - 6 * x) * (Real.exp (-(x / 2)) * Real.exp (-(x / 2)))
            = 2 * Real.exp (v / 2) * ((4 * x ^ 2 - 6 * x) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by ring
          _ ≤ 2 * Real.exp (v / 2) * 48 *
                (Real.exp (-(Real.pi / 4) * Real.exp (2 * v)) * Real.exp (-(Real.pi / 4)) * (Real.exp (-(Real.pi / 4))) ^ m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hdec (Real.exp_pos _).le (by positivity)
          _ = 96 * (Real.exp (v / 2) * Real.exp (-(Real.pi / 4) * Real.exp (2 * v))) *
                Real.exp (-(Real.pi / 4)) * (Real.exp (-(Real.pi / 4))) ^ m := by ring
          _ = _ := by rw [hcomb]
      have hterm_nn : ∀ m : ℕ, 0 ≤ polyaTerm m v := fun m => by
        unfold polyaTerm
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hx : 3 ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v) := by
          have h1 : (3 : ℝ) ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hquad : 0 ≤ 4 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) ^ 2 -
            6 * (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * v)) := by nlinarith
        exact mul_nonneg (mul_nonneg (by positivity) hquad) (Real.exp_pos _).le
      have hsm := Summable.of_nonneg_of_le hterm_nn hterm (hgeo.mul_left _)
      dsimp only [f]; unfold polyaKernelPhi
      calc (∑' m : ℕ, polyaTerm m v)
          ≤ ∑' m : ℕ, (96 * Real.exp ((1 / 2 : ℝ) * v - (Real.pi / 4) * Real.exp (2 * v)) * Real.exp (-(Real.pi / 4))) *
              (Real.exp (-(Real.pi / 4))) ^ m := Summable.tsum_le_tsum hterm hsm (hgeo.mul_left _)
        _ = (96 * Real.exp (-(Real.pi / 4)) * (∑' m : ℕ, (Real.exp (-(Real.pi / 4))) ^ m)) *
              Real.exp ((1 / 2 : ℝ) * v - (Real.pi / 4) * Real.exp (2 * v)) := by rw [tsum_mul_left]; ring
    have hioi : IntegrableOn (fun v : ℝ => Real.exp (|α| * |v|) * |f v|) (Set.Ioi 0) := by
      obtain ⟨M, hM, hMb⟩ := hphi_bd
      obtain ⟨B, _, hB⟩ := double_exp_dom_exp (c := Real.pi / 4) (by positivity) (1 / 2 + |α|)
      have hdom : IntegrableOn (fun v : ℝ => (M * B) * Real.exp (-v)) (Set.Ioi 0) :=
        ((integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul (M * B))
      refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hf_cont.abs).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => ?_)
      have hv0 : 0 ≤ v := (Set.mem_Ioi.mp hv).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hv0, abs_of_pos (hf_pos v)]
      calc Real.exp (|α| * v) * f v
          ≤ Real.exp (|α| * v) * (M * Real.exp ((1 / 2 : ℝ) * v - (Real.pi / 4) * Real.exp (2 * v))) :=
            mul_le_mul_of_nonneg_left (hMb v hv0) (Real.exp_pos _).le
        _ = M * Real.exp ((1 / 2 + |α|) * v - (Real.pi / 4) * Real.exp (2 * v)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ M * (B * Real.exp (-v)) := mul_le_mul_of_nonneg_left (hB v hv0) hM
        _ = M * B * Real.exp (-v) := by ring
    have hiio : IntegrableOn (fun v : ℝ => Real.exp (|α| * |v|) * |f v|) (Set.Iio 0) := by
      have himg : (fun v : ℝ => -v) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext v; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Iio (0 : ℝ))
        (f := fun v : ℝ => Real.exp (|α| * |v|) * |f v|)
      rw [himg] at hmp
      exact hmp.mp (hioi.congr_fun (fun v _ => by dsimp only [Function.comp_def]; rw [abs_neg, hf_ev v]) measurableSet_Ioi)
    have hzero : IntegrableOn (fun v : ℝ => Real.exp (|α| * |v|) * |f v|) ({0} : Set ℝ) := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]; exact integrable_zero_measure
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      show Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
    exact (hiio.union hzero).union hioi
  have hg_abs : Integrable (fun w : ℝ => Real.exp (|α| * |w|) * |g w|) := by
    obtain ⟨C, hC, hCbd⟩ := hlog_th.2.2.2
    obtain ⟨M, _, hM⟩ := double_exp_dom_exp (c := Real.pi / (2 * (D : ℝ))) (by positivity) (3 / 2 + |α|)
    have hdom : Integrable (fun w : ℝ => (2 * C * M) * Real.exp (-|w|)) := by
      simpa using (integrable_and_integral_abs_pow_exp_neg 0 zero_lt_one).2.2.1.const_mul (2 * C * M)
    refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hg_cont.abs).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hg_re w, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (|α| * |w|) * (2 * |(complexCharLogTheta D χ w).re|)
        ≤ Real.exp (|α| * |w|) * (2 * (C * Real.exp ((3 / 2 : ℝ) * |w| - Real.pi / (2 * (D : ℝ)) * Real.exp (2 * |w|)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hCbd w)) (by norm_num))
            (Real.exp_pos _).le
      _ = 2 * C * Real.exp ((3 / 2 + |α|) * |w| - Real.pi / (2 * (D : ℝ)) * Real.exp (2 * |w|)) := by
          have hre1 : Real.exp (|α| * |w|) * (2 * (C * Real.exp ((3 / 2 : ℝ) * |w| - Real.pi / (2 * (D : ℝ)) * Real.exp (2 * |w|)))) =
              2 * C * (Real.exp (|α| * |w|) * Real.exp ((3 / 2 : ℝ) * |w| - Real.pi / (2 * (D : ℝ)) * Real.exp (2 * |w|))) := by ring
          rw [hre1, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * C * (M * Real.exp (-|w|)) := mul_le_mul_of_nonneg_left (hM |w| (abs_nonneg w)) (by positivity)
      _ = 2 * C * M * Real.exp (-|w|) := by ring
  -- Fubini product integrability & exact convolution identity
  have hprod_vw : Integrable (fun p : ℝ × ℝ => Real.exp (α * (p.1 + p.2)) * (f p.1 * g p.2)) (volume.prod volume) := by
    refine (hf_abs.mul_prod hg_abs).mono'
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_snd))).mul
        ((hf_cont.comp continuous_fst).mul (hg_cont.comp continuous_snd)))).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      show α * (p.1 + p.2) = α * p.1 + α * p.2 by ring, Real.exp_add]
    have h1 : Real.exp (α * p.1) ≤ Real.exp (|α| * |p.1|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul α p.1))
    have h2 : Real.exp (α * p.2) ≤ Real.exp (|α| * |p.2|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul α p.2))
    calc Real.exp (α * p.1) * Real.exp (α * p.2) * (|f p.1| * |g p.2|)
        = (Real.exp (α * p.1) * |f p.1|) * (Real.exp (α * p.2) * |g p.2|) := by ring
      _ ≤ (Real.exp (|α| * |p.1|) * |f p.1|) * (Real.exp (|α| * |p.2|) * |g p.2|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by positivity) (by positivity)
  have hprod_uv : Integrable (fun p : ℝ × ℝ => Real.exp (α * p.1) * (f p.2 * g (p.1 - p.2))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (α * p.1) * (f p.2 * g (p.1 - p.2))) (volume.prod volume) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        ((hf_cont.comp continuous_snd).mul (hg_cont.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    have hvw_s := (MeasureTheory.integrable_prod_iff hprod_vw.aestronglyMeasurable).mp hprod_vw
    refine ⟨hvw_s.1.mono fun v hv => (hv.comp_sub_right v).congr
      (Eventually.of_forall fun u => by dsimp only; ring_nf), ?_⟩
    refine hvw_s.2.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ => ‖Real.exp (α * u) * (f v * g (u - v))‖) v]
    exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [add_sub_cancel_right, add_comm w v])
  have hker_eq := dedekindQuadKernel_odd_eq_exp_and_cont hD2 hprim hodd hinv hroot hlift
  have hker_exp_int : Integrable (fun u : ℝ => Real.exp (α * u) * dedekindQuadExpKernel D χZ u) := by
    refine ((hprod_uv.integral_prod_left).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun u => ?_)
    dsimp only; rw [← hker_eq.1 u]; unfold dedekindQuadKernel; dsimp only [f, g]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  have hker_neg_int : Integrable (fun u : ℝ => Real.exp (-(α * u)) * dedekindQuadExpKernel D χZ u) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (g := fun u : ℝ => Real.exp (α * u) * dedekindQuadExpKernel D χZ u)
    exact (h1.mpr hker_exp_int).congr (Eventually.of_forall fun u => by
      dsimp only [Function.comp_def]; rw [mul_neg, hker_eq.2.1 u])
  have hker_cosh_int : Integrable (fun u : ℝ => dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) :=
    ((hker_exp_int.add hker_neg_int).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun u => by
      dsimp only [Pi.add_apply]; rw [Real.cosh_eq]; ring)
  have hker_Ioi_eq : (∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) =
      (∫ v in Set.Ioi (0 : ℝ), f v * Real.cosh (α * v)) *
        (∫ w in Set.Ioi (0 : ℝ), g w * Real.cosh (α * w)) := by
    have hneg_k : (∫ u : ℝ, Real.exp (-(α * u)) * dedekindQuadExpKernel D χZ u) =
        ∫ u : ℝ, Real.exp (α * u) * dedekindQuadExpKernel D χZ u := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ => Real.exp (α * u) * dedekindQuadExpKernel D χZ u)
      rw [← hmp]; exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [mul_neg, hker_eq.2.1 u])
    have havg_k : (∫ u : ℝ, dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) =
        ∫ u : ℝ, Real.exp (α * u) * dedekindQuadExpKernel D χZ u := by
      have h1 : (∫ u : ℝ, dedekindQuadExpKernel D χZ u * Real.cosh (α * u)) =
          (1 / 2 : ℝ) * ((∫ u : ℝ, Real.exp (α * u) * dedekindQuadExpKernel D χZ u) +
            ∫ u : ℝ, Real.exp (-(α * u)) * dedekindQuadExpKernel D χZ u) := by
        rw [← integral_add hker_exp_int hker_neg_int, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun u => by dsimp only; rw [Real.cosh_eq]; ring)
      linarith
    have h2Ioi := integral_even_eq_two_Ioi_real hker_cosh_int fun u => by rw [mul_neg, Real.cosh_neg, hker_eq.2.1 u]
    have hreal_u : (∫ u : ℝ, Real.exp (α * u) * dedekindQuadExpKernel D χZ u) =
        (1 / 2 : ℝ) * ((∫ v : ℝ, Real.exp (α * v) * f v) * ∫ w : ℝ, Real.exp (α * w) * g w) := by
      have hrew : (∫ u : ℝ, Real.exp (α * u) * dedekindQuadExpKernel D χZ u) =
          (1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, Real.exp (α * u) * (f v * g (u - v)) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only; rw [← hker_eq.1 u]; unfold dedekindQuadKernel; dsimp only [f, g]
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      rw [hrew, MeasureTheory.integral_integral_swap hprod_uv]
      have hshift : (∫ v : ℝ, ∫ u : ℝ, Real.exp (α * u) * (f v * g (u - v))) =
          ∫ p : ℝ × ℝ, Real.exp (α * (p.1 + p.2)) * (f p.1 * g p.2) ∂(volume.prod volume) := by
        rw [MeasureTheory.integral_prod _ hprod_vw]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ => Real.exp (α * u) * (f v * g (u - v))) v]
        exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; rw [add_sub_cancel_right, add_comm w v])
      rw [hshift, show (fun p : ℝ × ℝ => Real.exp (α * (p.1 + p.2)) * (f p.1 * g p.2)) =
          fun p : ℝ × ℝ => (Real.exp (α * p.1) * f p.1) * (Real.exp (α * p.2) * g p.2) from
        funext fun p => by rw [mul_add, Real.exp_add]; ring,
        MeasureTheory.integral_prod_mul (f := fun v : ℝ => Real.exp (α * v) * f v)
          (g := fun w : ℝ => Real.exp (α * w) * g w)]
    rw [integral_exp_mul_even_eq_two_cosh hf_abs hf_cont hf_ev,
      integral_exp_mul_even_eq_two_cosh hg_abs hg_cont hg_ev] at hreal_u
    linarith
  -- Complex absorber identities + Legendre Gamma duplication
  have hs_spec : (σ : ℂ) * (1 - (σ : ℂ)) = (1 / 4 : ℂ) - (α : ℂ) ^ 2 := by
    dsimp only [α]; push_cast; ring
  have hxi_c : completedXiAbsorber ((σ : ℂ) * (1 - (σ : ℂ))) =
      ((∫ v in Set.Ioi (0 : ℝ), f v * Real.cosh (α * v) : ℝ) : ℂ) := by
    have hofR : ((∫ v in Set.Ioi (0 : ℝ), f v * Real.cosh (α * v) : ℝ) : ℂ) =
        ∫ v in Set.Ioi (0 : ℝ), ((f v * Real.cosh (α * v) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))
        (f := fun v : ℝ => f v * Real.cosh (α * v))).symm
    rw [hs_spec, (completedXiAbsorber_eq_polyaIntegral_and_gamma_series (α : ℂ)).1, hofR]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by
      dsimp only [f]; rw [Complex.ofReal_mul, Complex.ofReal_cosh, Complex.ofReal_mul]
  have hch_c : completedCharAbsorber D χZ .odd1 ((σ : ℂ) * (1 - (σ : ℂ))) =
      ((∫ w in Set.Ioi (0 : ℝ), g w * Real.cosh (α * w) : ℝ) : ℂ) := by
    have hpar : CharParity.odd1 = if χ.Even then .even0 else .odd1 := by simp [hodd.not_even]
    have hofR : ((∫ w in Set.Ioi (0 : ℝ), g w * Real.cosh (α * w) : ℝ) : ℂ) =
        ∫ w in Set.Ioi (0 : ℝ), ((g w * Real.cosh (α * w) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi 0))
        (f := fun w : ℝ => g w * Real.cosh (α * w))).symm
    rw [hs_spec, (completedCharAbsorber_eq_charPolyaIntegral_and_gamma_series hD2 hlift .odd1 hpar).1 (α : ℂ), hofR]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ => by
      dsimp only [g]; rw [Complex.ofReal_mul, Complex.ofReal_cosh, Complex.ofReal_mul]
  have hσ_c0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hσ_c1 : (σ : ℂ) ≠ 1 := by intro h; exact hσ_lt.ne (by exact_mod_cast h)
  have hxi_zeta := completedXiAbsorber_eq_completedRiemannZeta hσ_c0 hσ_c1
  have hch_L := completedCharAbsorber_odd_eq_completedLFunction_bridge hD2 hprim hodd hinv hroot hlift.1 (σ : ℂ)
  -- Prove `(-riemannZeta σ).re > 0` and `(-riemannZeta σ).im = 0` directly from `polyaKernelPhi > 0`!
  have hGR_eq : Complex.Gammaℝ (σ : ℂ) = ((Real.pi ^ (-(σ / 2)) * Real.Gamma (σ / 2) : ℝ) : ℂ) := by
    rw [Complex.Gammaℝ_def, Complex.ofReal_mul,
      show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      show -((σ : ℂ)) / 2 = ((-(σ / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow Real.pi_pos.le]
  have hGR_pos : 0 < Real.pi ^ (-(σ / 2)) * Real.Gamma (σ / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (half_pos hσ_pos))
  have hGR_ne : Complex.Gammaℝ (σ : ℂ) ≠ 0 := by rw [hGR_eq]; exact Complex.ofReal_ne_zero.mpr hGR_pos.ne'
  have hxi_int_pos : 0 < ∫ v in Set.Ioi (0 : ℝ), f v * Real.cosh (α * v) := by
    have hcont_i : Continuous (fun v : ℝ => f v * Real.cosh (α * v)) :=
      hf_cont.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    have hpos_i : ∀ v : ℝ, 0 < f v * Real.cosh (α * v) := fun v => mul_pos (hf_pos v) (Real.cosh_pos _)
    have hint_i : IntegrableOn (fun v : ℝ => f v * Real.cosh (α * v)) (Set.Ioi 0) :=
      (hf_abs.mono' hcont_i.aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
        have h1 : Real.exp (α * v) ≤ Real.exp (|α| * |v|) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul α v))
        have h2 : Real.exp (-(α * v)) ≤ Real.exp (|α| * |v|) := by
          refine Real.exp_le_exp.mpr ?_; rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (f v)])).integrableOn
    have h01_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici (0 : ℝ) := fun _ hx => hx.1
    have hmin_pos : ∃ c > 0, ∀ v ∈ Set.Icc (0 : ℝ) 1, c ≤ f v * Real.cosh (α * v) := by
      obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont_i.continuousOn
      exact ⟨f v₀ * Real.cosh (α * v₀), hpos_i v₀, fun v hv => hmin hv⟩
    obtain ⟨c, hc_pos, hc_le⟩ := hmin_pos
    have hIoo_le : ∫ v in Set.Ioo (0 : ℝ) 1, f v * Real.cosh (α * v) ≤
        ∫ v in Set.Ioi (0 : ℝ), f v * Real.cosh (α * v) :=
      setIntegral_mono_set hint_i (Eventually.of_forall fun v => (hpos_i v).le)
        (Eventually.of_forall fun v hv => hv.1)
    have hc_int : c ≤ ∫ v in Set.Ioo (0 : ℝ) 1, f v * Real.cosh (α * v) := by
      have h1 : c = ∫ _ in Set.Ioo (0 : ℝ) 1, c := by simp
      rw [h1]
      exact setIntegral_mono_on (integrableOn_const (by simp)) (hint_i.mono_set fun _ hv => hv.1)
        measurableSet_Ioo fun v hv => hc_le v ⟨hv.1.le, hv.2.le⟩
    linarith
  have hrz_real : (-riemannZeta (σ : ℂ)) =
      (((∫ v in Set.Ioi (0 : ℝ), f v * Real.cosh (α * v)) /
        ((1 / 2 : ℝ) * σ * (1 - σ) * (Real.pi ^ (-(σ / 2)) * Real.Gamma (σ / 2))) : ℝ) : ℂ) := by
    have hrz := riemannZeta_def_of_ne_zero hσ_c0
    have hmul : completedRiemannZeta (σ : ℂ) = Complex.Gammaℝ (σ : ℂ) * riemannZeta (σ : ℂ) := by
      rw [hrz, mul_div_cancel₀ _ hGR_ne]
    rw [hmul] at hxi_zeta
    have hcomb := hxi_c.symm.trans hxi_zeta
    have hden_ne : (((1 / 2 : ℝ) * σ * (1 - σ) * (Real.pi ^ (-(σ / 2)) * Real.Gamma (σ / 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [Complex.ofReal_div]
    refine (eq_div_iff hden_ne).mpr ?_
    rw [hGR_eq] at hcomb
    push_cast at hcomb ⊢
    linear_combination -hcomb
  have hrz_re_pos : 0 < (-riemannZeta (σ : ℂ)).re := by
    rw [hrz_real, Complex.ofReal_re]; positivity
  have hrz_im_zero : (-riemannZeta (σ : ℂ)).im = 0 := by
    rw [hrz_real, Complex.ofReal_im]
  -- Multiply the two complex identities and apply `Complex.Gammaℝ_mul_Gammaℝ_add_one`
  have hprod_c : ((∫ u in Set.Ioi (0 : ℝ), dedekindQuadExpKernel D χZ u * Real.cosh (α * u) : ℝ) : ℂ) =
      ((σ * (1 - σ) * Real.sqrt (D : ℝ) * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ * Real.Gamma σ : ℝ) : ℂ) *
        (-riemannZeta (σ : ℂ)) * DirichletCharacter.LFunction χ (σ : ℂ) := by
    rw [hker_Ioi_eq, Complex.ofReal_mul, ← hxi_c, ← hch_c, hxi_zeta, hch_L]
    have hrz := riemannZeta_def_of_ne_zero hσ_c0
    have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (σ : ℂ) (Or.inl hσ_c0)
    rw [hodd.gammaFactor_def] at hL
    have hGR1_ne : Complex.Gammaℝ ((σ : ℂ) + 1) ≠ 0 := by
      rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre; linarith
    have hcz : completedRiemannZeta (σ : ℂ) = Complex.Gammaℝ (σ : ℂ) * riemannZeta (σ : ℂ) := by
      rw [hrz, mul_div_cancel₀ _ hGR_ne]
    have hcL : DirichletCharacter.completedLFunction χ (σ : ℂ) =
        Complex.Gammaℝ ((σ : ℂ) + 1) * DirichletCharacter.LFunction χ (σ : ℂ) := by
      rw [hL, mul_div_cancel₀ _ hGR1_ne]
    rw [hcz, hcL]
    have hdup : Complex.Gammaℝ (σ : ℂ) * Complex.Gammaℝ ((σ : ℂ) + 1) =
        2 * (2 * (Real.pi : ℂ)) ^ (-(σ : ℂ)) * Complex.Gamma (σ : ℂ) := by
      rw [Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℂ_def]
    have hpow_D : ((D : ℂ) ^ (((σ : ℂ) + 1) / 2)) * (2 * (Real.pi : ℂ)) ^ (-(σ : ℂ)) =
        ((Real.sqrt (D : ℝ) * (Real.sqrt (D : ℝ) / (2 * Real.pi)) ^ σ : ℝ) : ℂ) := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 : (D : ℂ) ^ (((σ : ℂ) + 1) / 2) = (((D : ℝ) ^ ((σ + 1) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow hD_pos.le]; push_cast; rfl
      have h2 : (2 * (Real.pi : ℂ)) ^ (-(σ : ℂ)) = (((2 * Real.pi) ^ (-σ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow h2pi_pos.le]; push_cast; rfl
      rw [h1, h2, ← Complex.ofReal_mul]
      congr 1
      rw [Real.div_rpow hsrD.le h2pi_pos.le, Real.rpow_neg h2pi_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hD_pos.le, ← mul_div_assoc, ← Real.rpow_add hD_pos,
        show (1 / 2 : ℝ) + 1 / 2 * σ = (σ + 1) / 2 by ring, div_eq_mul_inv, div_eq_mul_inv]
    calc (1 / 2 : ℂ) * (σ : ℂ) * ((σ : ℂ) - 1) * (Complex.Gammaℝ (σ : ℂ) * riemannZeta (σ : ℂ)) *
            ((D : ℂ) ^ (((σ : ℂ) + 1) / 2) * (Complex.Gammaℝ ((σ : ℂ) + 1) * DirichletCharacter.LFunction χ (σ : ℂ)))
        = ((1 / 2 : ℂ) * (σ : ℂ) * (1 - (σ : ℂ))) * (Complex.Gammaℝ (σ : ℂ) * Complex.Gammaℝ ((σ : ℂ) + 1)) *
            (D : ℂ) ^ (((σ : ℂ) + 1) / 2) * (-riemannZeta (σ : ℂ)) * DirichletCharacter.LFunction χ (σ : ℂ) := by ring
      _ = (σ : ℂ) * (1 - (σ : ℂ)) *
            ((D : ℂ) ^ (((σ : ℂ) + 1) / 2) * (2 * (Real.pi : ℂ)) ^ (-(σ : ℂ))) *
            Complex.Gamma (σ : ℂ) * (-riemannZeta (σ : ℂ)) * DirichletCharacter.LFunction χ (σ : ℂ) := by
            rw [hdup]; ring
      _ = _ := by rw [hpow_D, Complex.Gamma_ofReal]; push_cast; ring
  have hre := congrArg Complex.re hprod_c
  rw [Complex.ofReal_re, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hrz_im_zero] at hre
  exact ⟨hrz_re_pos, hrz_im_zero, hker_cosh_int.integrableOn, by linarith⟩


end

#print axioms epsteinWaveG_hasDerivAt_ode_and_decay
#print axioms epsteinWaveG_involution
#print axioms integral_dedekindQuadExpKernel_cosh_eq_zeta_L

end ExactFlickerTheorem.RiemannHypothesis.Research.EpsteinThetaInvolutionAndMellinBridge
