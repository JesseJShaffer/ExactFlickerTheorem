module

public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

@[expose] public section

-- ============================================================================
-- SECTION 1: POLYA KERNEL, XI MOMENTS & JENSEN COEFFICIENTS (LINKED TO #122)
-- ============================================================================

/-- Single `(m + 1)`-th term of Pólya's theta kernel
    `T_{m+1}(u) = 2 e^{u/2} (4 x_m^2 - 6 x_m) e^{-x_m}` where `x_m = π (m + 1)^2 e^{2u}`. -/
noncomputable def polyaTerm (m : ℕ) (u : ℝ) : ℝ :=
  let x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
  2 * Real.exp (u / 2) * (4 * x ^ 2 - 6 * x) * Real.exp (-x)

/-- Pólya's real kernel `Φ_*(u) = ∑_{m=1}^∞ 2 e^{u/2} (4 x_m^2 - 6 x_m) e^{-x_m}`,
    satisfying `completedXiAbsorber (1/4 - z^2) = ∫_0^∞ Φ_*(u) cosh(z u) du`. -/
noncomputable def polyaKernelPhi (u : ℝ) : ℝ :=
  ∑' m : ℕ, polyaTerm m u

/-- Even real moments `b_n = ∫_0^∞ u^{2n} Φ_*(u) du` of Pólya's kernel `Φ_*`. -/
noncomputable def xiPolyaMoments (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * polyaKernelPhi u

/-- Exact Pólya–Jensen coefficient sequence `γ_n(ξ) = (n! / (2n)!) * ∫_0^∞ u^{2n} Φ_*(u) du`
    satisfying `completedXiAbsorber (1/4 - z^2) = ∑_{n=0}^∞ (γ_n / n!) z^{2n}`. -/
noncomputable def xiPolyaJensenGamma (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) * xiPolyaMoments n

/-- Raw `#122` absorber moments `M_n = ∫_1^∞ (Θ(t) - 1) t^{-3/4} ((1/2) log t)^{2n} dt`
    (`RH-GUARD-09`: strictly log-convex via Cauchy–Schwarz, opposite to Turán log-concavity). -/
noncomputable def xiRawAbsorberMoments (n : ℕ) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ),
    (parityThetaKernel 1 (fun _ => 1) .even0 t - 1).re *
      t ^ (-(3 / 4 : ℝ)) * ((1 / 2 : ℝ) * Real.log t) ^ (2 * n)

-- ============================================================================
-- SECTION 2: UNIVERSAL POLYNOMIAL-WEIGHTED THETA-SERIES CALCULUS ENGINE
-- ============================================================================

/-- Helper: elementary exponential-vs-power bound `x^d * exp(-x/2) ≤ 2^d * d!` for `x ≥ 0`. -/
private theorem pow_mul_exp_neg_half_le (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ d * Real.exp (-(x / 2)) ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
  have h1 : (x / 2) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (x / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2)) (d + 1)
    have hmem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    exact (Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg (div_nonneg hx (by norm_num)) j)
      (Nat.cast_nonneg _)) hmem).trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h2 : x ^ d ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by
    have hmul := (div_le_iff₀ hfac_pos).mp h1
    rw [div_pow] at hmul
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
    have h3 := (div_le_iff₀ h2pos).mp hmul
    calc x ^ d ≤ Real.exp (x / 2) * (Nat.factorial d : ℝ) * (2 : ℝ) ^ d := by
          have : x ^ d / (2 : ℝ) ^ d ≤ Real.exp (x / 2) * (Nat.factorial d : ℝ) := hmul
          exact (div_le_iff₀ h2pos).mp this
      _ = (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos (x / 2))).mpr h2

/-- Helper: `∑' m, exp(-c * (m + 1)^2)` is summable for any `c > 0` via geometric comparison. -/
private theorem summable_exp_neg_sq_succ {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hgeo : Summable (fun m : ℕ => (Real.exp (-c)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_) hgeo
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith

/-- Generic theta-weighted series `S_P(u) = ∑_{m=0}^∞ 2 e^{u/2} P(x_m(u)) e^{-x_m(u)}`. -/
private noncomputable def polyaPolySeries (P : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑' m : ℕ,
    2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
      Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

/-- Helper: uniform summability and local bound on `Metric.ball u₀ 1` for `polyaPolySeries P`. -/
private theorem polyaPolySeries_summable_and_bound {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hP : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d)) (u₀ : ℝ) :
    (∀ u : ℝ, Summable (fun m : ℕ =>
      2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))))) ∧
    ∃ (c₀ M : ℝ), 0 < c₀ ∧ 0 ≤ M ∧
      ∀ (m : ℕ) (u : ℝ), u ∈ Metric.ball u₀ 1 →
        ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
            M * Real.exp (-c₀ * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  have hpt : ∀ (m : ℕ) (u : ℝ),
      ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
          Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m u
    set x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (1 + x ^ d) * Real.exp (-(x / 2)) ≤ 1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
      rw [add_mul, one_mul]
      have he1 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith [pow_mul_exp_neg_half_le d hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (u / 2) * |P x| * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (C * (1 + x ^ d)) * Real.exp (-x) := by
          gcongr; exact hP x hx
      _ = 2 * Real.exp (u / 2) * C * ((1 + x ^ d) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hsplit]; ring
      _ ≤ 2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)) * Real.exp (-(x / 2)) := by
          gcongr
      _ = (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
            Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp only [x]; congr 2; ring
  constructor
  · intro u
    refine Summable.of_norm_bounded
      ((summable_exp_neg_sq_succ (c := Real.pi * Real.exp (2 * u) / 2) (by positivity)).mul_left _)
      (fun m => hpt m u)
  · refine ⟨Real.pi * Real.exp (2 * (u₀ - 1)) / 2,
      2 * Real.exp ((u₀ + 1) / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)),
      by positivity, by positivity, fun m u hu => ?_⟩
    have hdist : |u - u₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu_lo : u₀ - 1 ≤ u := by linarith [(abs_lt.mp hdist).1]
    have hu_hi : u ≤ u₀ + 1 := by linarith [(abs_lt.mp hdist).2]
    refine (hpt m u).trans ?_
    have he1 : Real.exp (u / 2) ≤ Real.exp ((u₀ + 1) / 2) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2 * (u₀ - 1)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi * Real.exp (2 * (u₀ - 1)) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      nlinarith [Real.pi_pos]
    gcongr

/-- Universal termwise differentiation engine for `polyaPolySeries P`:
    `d/du [∑ 2 e^{u/2} P(x_m) e^{-x_m}] = ∑ 2 e^{u/2} [(1/2) P(x_m) + 2 x_m (P'(x_m) - P(x_m))] e^{-x_m}`. -/
private theorem hasDerivAt_polyaPolySeries {P P' : ℝ → ℝ}
    {C₁ C₂ : ℝ} {d₁ d₂ : ℕ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂))
    (u₀ : ℝ) :
    HasDerivAt (polyaPolySeries P)
      (polyaPolySeries (fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)) u₀) u₀ := by
  let Q : ℝ → ℝ := fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hS_P := (polyaPolySeries_summable_and_bound hC₁ hP_bd u₀).1 u₀
  obtain ⟨c₀, M, hc₀, hM, hbd⟩ := (polyaPolySeries_summable_and_bound hC₂ hQ_bd u₀).2
  have hterm : ∀ (m : ℕ) (u : ℝ),
      HasDerivAt
        (fun t : ℝ => 2 * Real.exp (t / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))))
        (2 * Real.exp (u / 2) * Q (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) u := by
    intro m u
    set a : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
    have hx : HasDerivAt (fun t : ℝ => a * Real.exp (2 * t)) (2 * (a * Real.exp (2 * u))) u := by
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      convert (h2t.exp.const_mul a) using 1; ring
    have he1 : HasDerivAt (fun t : ℝ => 2 * Real.exp (t / 2)) (Real.exp (u / 2)) u := by
      have ht2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
      convert (ht2.exp.const_mul 2) using 1; ring
    have hPx : HasDerivAt (fun t : ℝ => P (a * Real.exp (2 * t)))
        (P' (a * Real.exp (2 * u)) * (2 * (a * Real.exp (2 * u)))) u :=
      (hP_deriv (a * Real.exp (2 * u))).comp u hx
    have hex : HasDerivAt (fun t : ℝ => Real.exp (-(a * Real.exp (2 * t))))
        (Real.exp (-(a * Real.exp (2 * u))) * -(2 * (a * Real.exp (2 * u)))) u :=
      hx.neg.exp
    convert ((he1.mul hPx).mul hex) using 1
    dsimp only [Q, a]; ring
  exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_sq_succ hc₀).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun m u _ => hterm m u) hbd (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)

/-- Helper: super-exponential decay `|polyaPolySeries P u| ≤ M * exp((1/2) u - (π/2) e^{2u})` for `u ≥ 0`. -/
private theorem abs_polyaPolySeries_le_exp_double {P : ℝ → ℝ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hP : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u →
      |polyaPolySeries P u| ≤ M * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u)) := by
  let K : ℝ := 2 * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))
  have hK : 0 ≤ K := by positivity
  have hsum_tail : Summable (fun m : ℕ => Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_exp_neg_sq_succ (by positivity)
  refine ⟨K * (∑' m : ℕ, Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)),
    mul_nonneg hK (tsum_nonneg fun _ => (Real.exp_pos _).le), fun u hu => ?_⟩
  have hterm_le : ∀ m : ℕ,
      ‖2 * Real.exp (u / 2) * P (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
          Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    set x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have he2u : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hsplit_exp : -(x / 2) ≤ -((Real.pi / 4) * Real.exp (2 * u)) + (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [x]
      have h1 : Real.exp (2 * u) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hm1
      have h2 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) :=
        le_mul_of_one_le_right (by positivity) he2u
      nlinarith [Real.pi_pos]
    have h1 : (1 + x ^ d) * Real.exp (-(x / 2)) ≤ 1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
      rw [add_mul, one_mul]
      linarith [Real.exp_le_one_iff.mpr (show -(x / 2) ≤ 0 by linarith), pow_mul_exp_neg_half_le d hx]
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (u / 2) * |P x| * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (C * (1 + x ^ d)) * Real.exp (-x) := by gcongr; exact hP x hx
      _ = 2 * C * Real.exp (u / 2) * ((1 + x ^ d) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hsplit]; ring
      _ ≤ K * Real.exp (u / 2) * Real.exp (-(x / 2)) := by dsimp only [K]; gcongr; ring_nf; rfl
      _ ≤ K * Real.exp (u / 2) * (Real.exp (-((Real.pi / 4) * Real.exp (2 * u))) *
            Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [← Real.exp_add]; gcongr
      _ = (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
            Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  have hmaj : Summable (fun m : ℕ =>
      (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
        Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)) := hsum_tail.mul_left _
  have hsum := (polyaPolySeries_summable_and_bound hC hP u).1 u
  have hle_norm : |polyaPolySeries P u| ≤ ∑' m : ℕ,
      (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
        Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)).trans ?_
    exact Summable.tsum_le_tsum hterm_le (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hmaj
  rw [tsum_mul_left] at hle_norm
  linarith [hle_norm]

/-- Helper: `polyaPolySeries P` is continuous on `ℝ` (follows immediately from differentiability). -/
private theorem continuous_polyaPolySeries {P P' : ℝ → ℝ}
    {C₁ C₂ : ℝ} {d₁ d₂ : ℕ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP_deriv : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hP_bd : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C₁ * (1 + x ^ d₁))
    (hQ_bd : ∀ x : ℝ, 0 ≤ x → |(1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)| ≤ C₂ * (1 + x ^ d₂)) :
    Continuous (polyaPolySeries P) :=
  continuous_iff_continuousAt.mpr fun u =>
    (hasDerivAt_polyaPolySeries hC₁ hC₂ hP_deriv hP_bd hQ_bd u).continuousAt

-- ============================================================================
-- SECTION 3: EVENNESS FROM JACOBI MODULARITY, POSITIVITY & ZERO-DERIVATIVES
-- ============================================================================

/-- Auxiliary real theta-tail `g(u) = 2 e^{u/2} ∑_{m ≥ 1} e^{-π m^2 e^{2u}} = e^{u/2}(Θ(e^{2u}) - 1)`. -/
private noncomputable def polyaThetaTailG (u : ℝ) : ℝ :=
  polyaPolySeries (fun _ => 1) u

private noncomputable def polyaThetaTailG' (u : ℝ) : ℝ :=
  polyaPolySeries (fun x => (1 / 2 : ℝ) - 2 * x) u

private noncomputable def polyaThetaTailG'' (u : ℝ) : ℝ :=
  polyaPolySeries (fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2) u

/-- Explicit derivative `Φ_*'(u)` of Pólya's kernel `polyaKernelPhi`. -/
noncomputable def polyaKernelPhiDeriv (u : ℝ) : ℝ :=
  polyaPolySeries (fun x => -8 * x ^ 3 + 30 * x ^ 2 - 15 * x) u

private theorem hasDerivAt_polyaThetaTailG (u : ℝ) :
    HasDerivAt polyaThetaTailG (polyaThetaTailG' u) u := by
  have h := hasDerivAt_polyaPolySeries (P := fun _ => (1 : ℝ)) (P' := fun _ => 0)
    (C₁ := 1) (C₂ := 2) (d₁ := 0) (d₂ := 1) (by norm_num) (by norm_num)
    (fun x => hasDerivAt_const x 1)
    (fun x _ => by norm_num)
    (fun x hx => by
      have h1 : (1 / 2 : ℝ) * 1 + 2 * x * (0 - 1) = (1 / 2 : ℝ) - 2 * x := by ring
      rw [h1, abs_le]; constructor <;> linarith) u
  convert h using 1
  unfold polyaThetaTailG' polyaPolySeries; congr 1; ext m; ring

private theorem hasDerivAt_polyaThetaTailG' (u : ℝ) :
    HasDerivAt polyaThetaTailG' (polyaThetaTailG'' u) u := by
  have h := hasDerivAt_polyaPolySeries (P := fun x => (1 / 2 : ℝ) - 2 * x) (P' := fun _ => -2)
    (C₁ := 2) (C₂ := 10) (d₁ := 1) (d₂ := 2) (by norm_num) (by norm_num)
    (fun x => by
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - 2 * t) (0 - 2 * 1) x :=
        (hasDerivAt_const x (1 / 2)).sub ((hasDerivAt_id x).const_mul 2)
      convert h1 using 1; ring)
    (fun x hx => by rw [abs_le]; constructor <;> linarith)
    (fun x hx => by
      have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 2 * x) + 2 * x * (-2 - ((1 / 2 : ℝ) - 2 * x)) =
          (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2 := by ring
      rw [h1, abs_le]; constructor <;> nlinarith) u
  convert h using 1
  unfold polyaThetaTailG'' polyaPolySeries; congr 1; ext m; ring

private theorem polyaKernelPhi_eq_g''_sub_quarter_g (u : ℝ) :
    polyaKernelPhi u = polyaThetaTailG'' u - (1 / 4 : ℝ) * polyaThetaTailG u := by
  have h1 := (polyaPolySeries_summable_and_bound (P := fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)
    (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) u).1 u
  have h2 := ((polyaPolySeries_summable_and_bound (P := fun _ => (1 : ℝ))
    (C := 1) (d := 0) (by norm_num) (fun _ _ => by norm_num) u).1 u).mul_left (1 / 4 : ℝ)
  unfold polyaKernelPhi polyaTerm polyaThetaTailG'' polyaThetaTailG polyaPolySeries
  rw [← tsum_mul_left, ← h1.tsum_sub h2]
  refine tsum_congr fun m => by ring

private theorem hasDerivAt_polyaKernelPhi (u : ℝ) :
    HasDerivAt polyaKernelPhi (polyaKernelPhiDeriv u) u := by
  have h_eq : polyaKernelPhi = polyaPolySeries (fun x => 4 * x ^ 2 - 6 * x) := by
    ext t; unfold polyaKernelPhi polyaTerm polyaPolySeries; rfl
  rw [h_eq]
  have h := hasDerivAt_polyaPolySeries (P := fun x => 4 * x ^ 2 - 6 * x) (P' := fun x => 8 * x - 6)
    (C₁ := 10) (C₂ := 60) (d₁ := 2) (d₂ := 3) (by norm_num) (by norm_num)
    (fun x => by
      have h1 := (((hasDerivAt_pow 2 x).const_mul 4).sub ((hasDerivAt_id x).const_mul 6))
      convert h1 using 1; ring)
    (fun x hx => by rw [abs_le]; constructor <;> nlinarith)
    (fun x hx => by
      have h1 : (1 / 2 : ℝ) * (4 * x ^ 2 - 6 * x) + 2 * x * ((8 * x - 6) - (4 * x ^ 2 - 6 * x)) =
          -8 * x ^ 3 + 30 * x ^ 2 - 15 * x := by ring
      rw [h1, abs_le]
      have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
      have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
      constructor <;> nlinarith) u
  convert h using 1
  unfold polyaKernelPhiDeriv polyaPolySeries; congr 1; ext m; ring

/-- Helper: `e^{u/2} * evenKernel 0 (e^{2u}) = g(u) + e^{u/2}` for all `u : ℝ`. -/
private theorem evenKernel_exp_eq_g_add_exp (u : ℝ) :
    Real.exp (u / 2) * HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) =
      polyaThetaTailG u + Real.exp (u / 2) := by
  have ht : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hhas := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have hsplit := hhas.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hsplit
  simp only [Finset.sum_range_one, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
    neg_zero, Real.exp_zero, add_zero, sub_zero, zero_add] at hsplit
  have hterm : ∀ m : ℕ,
      Real.exp (-Real.pi * ((((m + 1 : ℕ) : ℤ) : ℝ) + 0) ^ 2 * Real.exp (2 * u)) +
        Real.exp (-Real.pi * ((-(((m + 1 : ℕ) : ℤ)) : ℝ) + 0) ^ 2 * Real.exp (2 * u)) =
      2 * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) := by
    intro m
    have h1 : ((((m + 1 : ℕ) : ℤ) : ℝ) + 0) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    have h2 : ((-(((m + 1 : ℕ) : ℤ)) : ℝ) + 0) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    rw [h1, h2]
    have h3 : -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) =
        -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) := by ring
    rw [h3]; ring
  have hsum2 : HasSum (fun m : ℕ => 2 * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))))
      (HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1) :=
    hsplit.congr_fun fun m => (hterm m).symm
  have hmul := hsum2.mul_left (Real.exp (u / 2))
  have hEq : polyaThetaTailG u = Real.exp (u / 2) * (HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1) := by
    rw [← hmul.tsum_eq]
    unfold polyaThetaTailG polyaPolySeries
    refine tsum_congr fun m => by ring
  linarith

/-- Helper: `E(u) = g(u) + e^{u/2}` is strictly EVEN (`E(-u) = E(u)`) by Jacobi modularity. -/
private theorem thetaSymmE_even (u : ℝ) :
    polyaThetaTailG (-u) + Real.exp (-u / 2) = polyaThetaTailG u + Real.exp (u / 2) := by
  rw [← evenKernel_exp_eq_g_add_exp (-u), ← evenKernel_exp_eq_g_add_exp u]
  rw [HurwitzZeta.evenKernel_functional_equation]
  have hcos : HurwitzZeta.cosKernel 0 (1 / Real.exp (2 * -u)) =
      HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) := by
    rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
    congr 1; rw [one_div, ← Real.exp_neg]; congr 1; ring
  have hrpow : (Real.exp (2 * -u)) ^ (1 / 2 : ℝ) = Real.exp (-u) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hcos, hrpow, one_div, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Helper: universal even-function derivative parity (`deriv f (-u) = -deriv f u`, `deriv f 0 = 0`,
    and `iteratedDeriv 3 f 0 = 0`). -/
private theorem even_deriv_neg_and_zero {f : ℝ → ℝ} (heven : ∀ u, f (-u) = f u) :
    (∀ u, deriv f (-u) = -deriv f u) ∧ deriv f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0 := by
  have hd1 : ∀ u, deriv f (-u) = -deriv f u := fun u => by
    have h := deriv_comp_neg f u
    rw [show (fun y => f (-y)) = f from funext heven] at h
    linarith
  have hd10 : deriv f 0 = 0 := by have := hd1 0; rw [neg_zero] at this; linarith
  have hd2 : ∀ u, deriv (deriv f) (-u) = deriv (deriv f) u := fun u => by
    have h := deriv_comp_neg (deriv f) u
    have hneg : (fun y => deriv f (-y)) = (fun y => -deriv f y) := funext hd1
    rw [hneg, deriv.neg] at h
    linarith
  have hd3 : ∀ u, deriv (deriv (deriv f)) (-u) = -deriv (deriv (deriv f)) u := fun u => by
    have h := deriv_comp_neg (deriv (deriv f)) u
    rw [show (fun y => deriv (deriv f) (-y)) = deriv (deriv f) from funext hd2] at h
    linarith
  have hd30 : iteratedDeriv 3 f 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have := hd3 0; rw [neg_zero] at this; linarith
  exact ⟨hd1, hd10, hd30⟩

private theorem polyaThetaTailG'_zero : polyaThetaTailG' 0 = -(1 / 2 : ℝ) := by
  let E : ℝ → ℝ := fun u => polyaThetaTailG u + Real.exp (u / 2)
  have hE_deriv : HasDerivAt E (polyaThetaTailG' 0 + 1 / 2) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) (1 / 2) 0 := by
      have ht : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
      simpa using ht.exp
    exact (hasDerivAt_polyaThetaTailG 0).add h2
  have hE0 : deriv E 0 = 0 := (even_deriv_neg_and_zero thetaSymmE_even).2.1
  rw [hE_deriv.deriv] at hE0
  linarith

/-- **`GRH4a.1`:** Pólya's kernel `polyaKernelPhi` is strictly positive on all `ℝ`,
    strictly even (`Φ_*(-u) = Φ_*(u)`), differentiable everywhere with `HasDerivAt polyaKernelPhi`,
    and satisfies `deriv Φ_* 0 = 0`, `deriv (log ∘ Φ_*) 0 = 0`, and `iteratedDeriv 3 (log ∘ Φ_*) 0 = 0`! -/
theorem polyaKernelPhi_pos_even_and_zero_derivs :
    (∀ u : ℝ, polyaKernelPhi (-u) = polyaKernelPhi u) ∧
    (∀ u : ℝ, 0 < polyaKernelPhi u) ∧
    (∀ u : ℝ, HasDerivAt polyaKernelPhi (polyaKernelPhiDeriv u) u) ∧
    deriv polyaKernelPhi 0 = 0 ∧
    deriv (fun u => Real.log (polyaKernelPhi u)) 0 = 0 ∧
    iteratedDeriv 3 (fun u => Real.log (polyaKernelPhi u)) 0 = 0 := by
  have heven : ∀ u : ℝ, polyaKernelPhi (-u) = polyaKernelPhi u := by
    let E : ℝ → ℝ := fun u => polyaThetaTailG u + Real.exp (u / 2)
    have hE' : ∀ u : ℝ, deriv E u = polyaThetaTailG' u + (1 / 2 : ℝ) * Real.exp (u / 2) := fun u => by
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) ((1 / 2 : ℝ) * Real.exp (u / 2)) u := by
        have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
        simpa [mul_comm] using ht.exp
      exact ((hasDerivAt_polyaThetaTailG u).add h2).deriv
    have hE'' : ∀ u : ℝ, deriv (deriv E) u = polyaThetaTailG'' u + (1 / 4 : ℝ) * Real.exp (u / 2) := fun u => by
      rw [show deriv E = fun t => polyaThetaTailG' t + (1 / 2 : ℝ) * Real.exp (t / 2) from funext hE']
      have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (t / 2)) ((1 / 4 : ℝ) * Real.exp (u / 2)) u := by
        have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
        convert (ht.exp.const_mul (1 / 2 : ℝ)) using 1; ring
      exact ((hasDerivAt_polyaThetaTailG' u).add h2).deriv
    have hphi_E : ∀ u : ℝ, polyaKernelPhi u = deriv (deriv E) u - (1 / 4 : ℝ) * E u := fun u => by
      rw [polyaKernelPhi_eq_g''_sub_quarter_g, hE'' u]; dsimp only [E]; ring
    have hE''_even : ∀ u : ℝ, deriv (deriv E) (-u) = deriv (deriv E) u := fun u => by
      have h1 := (even_deriv_neg_and_zero thetaSymmE_even).1
      have h2 := deriv_comp_neg (deriv E) u
      rw [show (fun y => deriv E (-y)) = (fun y => -deriv E y) from funext h1, deriv.neg] at h2
      linarith
    intro u
    rw [hphi_E (-u), hphi_E u, hE''_even u, thetaSymmE_even u]
  have hpos_nn : ∀ u : ℝ, 0 ≤ u → 0 < polyaKernelPhi u := by
    intro u hu
    have hsum := (polyaPolySeries_summable_and_bound (P := fun x => 4 * x ^ 2 - 6 * x)
      (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) u).1 u
    have hterm_pos : ∀ m : ℕ, 0 < polyaTerm m u := fun m => by
      unfold polyaTerm
      set x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      have hx_ge : Real.pi ≤ x := by
        dsimp only [x]
        calc Real.pi = Real.pi * 1 * 1 := by ring
          _ ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := by
            have := Real.one_le_exp (show 0 ≤ 2 * u by linarith)
            nlinarith [Real.pi_pos]
      have hquad : 0 < 4 * x ^ 2 - 6 * x := by nlinarith [Real.two_le_pi]
      positivity
    unfold polyaKernelPhi
    have hle : polyaTerm 0 u ≤ ∑' m : ℕ, polyaTerm m u :=
      hsum.le_tsum 0 (fun m _ => (hterm_pos m).le)
    exact (hterm_pos 0).trans_le hle
  have hpos : ∀ u : ℝ, 0 < polyaKernelPhi u := fun u => by
    rcases le_total 0 u with hu | hu
    · exact hpos_nn u hu
    · rw [← heven u]; exact hpos_nn (-u) (by linarith)
  have hlog_even : ∀ u : ℝ, Real.log (polyaKernelPhi (-u)) = Real.log (polyaKernelPhi u) :=
    fun u => by rw [heven u]
  exact ⟨heven, hpos, hasDerivAt_polyaKernelPhi,
    (even_deriv_neg_and_zero heven).2.1,
    (even_deriv_neg_and_zero hlog_even).2.1,
    (even_deriv_neg_and_zero hlog_even).2.2⟩

-- ============================================================================
-- SECTION 4: EXACT BRIDGE FROM #122 `completedXiAbsorber` TO POLYA INTEGRAL
--            & TAYLOR / GAMMA POWER SERIES (`GRH4a.2`)
-- ============================================================================

/-- Helper: `exp(c*u - (π/4)*exp(2u))` is integrable on `Ioi 0` and tends to `0` at `∞` for any `c : ℝ`. -/
private theorem integrableOn_and_tendsto_double_exp (c : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (c * u - (Real.pi / 4) * Real.exp (2 * u))) (Set.Ioi (0 : ℝ)) ∧
    Tendsto (fun u : ℝ => Real.exp (c * u - (Real.pi / 4) * Real.exp (2 * u))) atTop (𝓝 0) := by
  have hdom : ∀ u : ℝ, 0 ≤ u →
      Real.exp (c * u - (Real.pi / 4) * Real.exp (2 * u)) ≤
        Real.exp ((|c| + 1) * (|c| + 1)) * Real.exp (-u) := by
    intro u hu
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hquad : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
      norm_num at hs; linarith
    have hcu : c * u ≤ |c| * u := mul_le_mul_of_nonneg_right (le_abs_self c) hu
    have hpi : (1 : ℝ) / 2 ≤ Real.pi / 4 := by linarith [Real.two_le_pi]
    have hsq : u ^ 2 ≤ (Real.pi / 4) * Real.exp (2 * u) := by
      nlinarith [sq_nonneg u]
    have hcomp : (|c| + 1) * u - u ^ 2 ≤ (|c| + 1) * (|c| + 1) := by
      nlinarith [sq_nonneg (u - (|c| + 1))]
    nlinarith
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp ((|c| + 1) * (|c| + 1)) * Real.exp (-u)) (Set.Ioi 0) := by
    have h1 := (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).const_mul
      (Real.exp ((|c| + 1) * (|c| + 1)))
    refine h1.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
  have hcont : Continuous (fun u : ℝ => Real.exp (c * u - (Real.pi / 4) * Real.exp (2 * u))) := by fun_prop
  refine ⟨hint_exp.mono' hcont.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hdom u (Set.mem_Ioi.mp hu).le
  · refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hdom u hu) ?_
    have h1 : Tendsto (fun u : ℝ => -u) atTop atBot := tendsto_neg_atTop_atBot
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp ((|c| + 1) * (|c| + 1)))

/-- Helper: `u^k * exp(a * u) * |polyaPolySeries P u|` is integrable on `Ioi 0` and tends to `0` at `∞`. -/
private theorem integrable_and_tendsto_pow_exp_polyaPolySeries {P : ℝ → ℝ} {C : ℝ} {d : ℕ}
    (hC : 0 ≤ C) (hP : ∀ x : ℝ, 0 ≤ x → |P x| ≤ C * (1 + x ^ d)) (k : ℕ) (a : ℝ) :
    (∀ f : ℝ → ℂ, AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) →
      (∀ u ∈ Set.Ioi (0 : ℝ), ‖f u‖ ≤ u ^ k * Real.exp (a * u) * |polyaPolySeries P u|) →
      IntegrableOn f (Set.Ioi 0)) ∧
    Tendsto (fun u : ℝ => u ^ k * Real.exp (a * u) * |polyaPolySeries P u|) atTop (𝓝 0) := by
  obtain ⟨M, hM, hMbd⟩ := abs_polyaPolySeries_le_exp_double hC hP
  have hdom : ∀ u : ℝ, 0 ≤ u →
      u ^ k * Real.exp (a * u) * |polyaPolySeries P u| ≤
        ((Nat.factorial k : ℝ) * M) *
          Real.exp ((a + 3 / 2) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
    intro u hu
    have huk : u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u := by
      have h1 := Real.sum_le_exp_of_nonneg hu (k + 1)
      have h2 := Finset.single_le_sum (f := fun j => u ^ j / (Nat.factorial j : ℝ))
        (fun j _ => div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h3 := (div_le_iff₀ hfac_pos).mp (h2.trans h1)
      linarith
    calc u ^ k * Real.exp (a * u) * |polyaPolySeries P u|
        ≤ ((Nat.factorial k : ℝ) * Real.exp u) * Real.exp (a * u) *
            (M * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) := by
          gcongr; exact hMbd u hu
      _ = ((Nat.factorial k : ℝ) * M) *
            (Real.exp u * Real.exp (a * u) * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) := by ring
      _ = ((Nat.factorial k : ℝ) * M) *
            Real.exp ((a + 3 / 2) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have ⟨hint, htend⟩ := integrableOn_and_tendsto_double_exp (a + 3 / 2)
  refine ⟨fun f hf hfle => (hint.const_mul ((Nat.factorial k : ℝ) * M)).mono' hf ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hfle u hu).trans (hdom u (Set.mem_Ioi.mp hu).le)
  · refine squeeze_zero' (Eventually.of_forall fun u => by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hdom u hu) ?_
    simpa using htend.const_mul ((Nat.factorial k : ℝ) * M)

/-- Helper: `parityThetaKernel 1 (fun _ => 1) .even0 (e^{2u}) - 1 = e^{-u/2} * g(u)` in `ℂ`. -/
private theorem parityThetaKernel_exp_sub_one_eq_g (u : ℝ) :
    parityThetaKernel 1 (fun _ => 1) .even0 (Real.exp (2 * u)) - 1 =
      (((Real.exp (-(u / 2)) * polyaThetaTailG u) : ℝ) : ℂ) := by
  have ht : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hcos : ((HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) : ℝ) : ℂ) =
      jacobiTheta (Complex.I * (Real.exp (2 * u) : ℂ)) := by
    rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, ← QuotientAddGroup.mk_zero,
      HurwitzZeta.cosKernel_def, jacobiTheta_eq_jacobiTheta₂]; simp
  rw [parityThetaKernel_principal_eq_jacobiTheta ht, ← hcos]
  have hreal : HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1 =
      Real.exp (-(u / 2)) * polyaThetaTailG u := by
    have he := evenKernel_exp_eq_g_add_exp u
    have hmul := congrArg (fun v => Real.exp (-(u / 2)) * v) he
    dsimp only at hmul
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hreal]

/-- **`GRH4a.2` (Exact `#122` ↔ Pólya Integral & Pólya–Jensen Power-Series Bridge):**
    For EVERY `z : ℂ`:
    1. `completedXiAbsorber (1/4 - z^2) = ∫_{u > 0} (polyaKernelPhi u : ℂ) * cosh (z * u) du`;
    2. `HasSum (fun n => (xiPolyaJensenGamma n : ℂ) / (n! : ℂ) * z^(2*n)) (completedXiAbsorber (1/4 - z^2))`! -/
theorem completedXiAbsorber_eq_polyaIntegral_and_gamma_series (z : ℂ) :
    completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ)) ∧
    HasSum (fun n : ℕ => (xiPolyaJensenGamma n : ℂ) / ((Nat.factorial n : ℕ) : ℂ) * z ^ (2 * n))
      (completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2)) := by
  have hnorm_cosh : ∀ (u : ℝ), 0 ≤ u → ‖Complex.cosh (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := fun u hu => by
    rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖Complex.exp (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      calc (z * (u : ℂ)).re ≤ ‖z * (u : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * u := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    have h2 : ‖Complex.exp (-(z * (u : ℂ)))‖ ≤ Real.exp (‖z‖ * u) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      calc (-(z * (u : ℂ))).re ≤ ‖-(z * (u : ℂ))‖ := Complex.re_le_norm _
        _ = ‖z‖ * u := by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    linarith [norm_add_le (Complex.exp (z * (u : ℂ))) (Complex.exp (-(z * (u : ℂ))))]
  have hnorm_sinh : ∀ (u : ℝ), 0 ≤ u → ‖Complex.sinh (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := fun u hu => by
    rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖Complex.exp (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      calc (z * (u : ℂ)).re ≤ ‖z * (u : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * u := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    have h2 : ‖Complex.exp (-(z * (u : ℂ)))‖ ≤ Real.exp (‖z‖ * u) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      calc (-(z * (u : ℂ))).re ≤ ‖-(z * (u : ℂ))‖ := Complex.re_le_norm _
        _ = ‖z‖ * u := by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    linarith [norm_sub_le (Complex.exp (z * (u : ℂ))) (Complex.exp (-(z * (u : ℂ))))]
  -- Step 1: Change of variables `t = exp(2u)` on `#122`'s `completedXiAbsorber (1/4 - z^2)`
  have h_cov :
      (1 / 2 : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
        (parityThetaKernel 1 (fun _ => 1) .even0 t - 1) * ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
          absorberCoshKernel ((1 / 4 : ℂ) - z ^ 2) ((1 / 2 : ℂ) * (Real.log t : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
    have himg : (fun u : ℝ => Real.exp (2 * u)) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩
        exact Set.mem_Ioi.mpr (Real.one_lt_exp_iff.mpr (by linarith [Set.mem_Ioi.mp hu]))
      · intro ht
        have ht1 : 1 < t := Set.mem_Ioi.mp ht
        refine ⟨Real.log t / 2, Set.mem_Ioi.mpr (div_pos (Real.log_pos ht1) two_pos), ?_⟩
        rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
    have hinj : Set.InjOn (fun u : ℝ => Real.exp (2 * u)) (Set.Ioi (0 : ℝ)) := fun u₁ _ u₂ _ h => by
      have := Real.exp_injective h; linarith
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * u)) (Set.Ioi (0 : ℝ)) u := fun u _ => by
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      simpa [mul_comm] using h2.exp.hasDerivWithinAt
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have habs : |2 * Real.exp (2 * u)| = 2 * Real.exp (2 * u) := abs_of_pos (by positivity)
    rw [habs, Complex.real_smul, parityThetaKernel_exp_sub_one_eq_g,
      show ((1 / 4 : ℂ) - z ^ 2) = spectralAbsorberA z from rfl, absorberCoshKernel_eq_cosh,
      Real.log_exp]
    have hpow : ((Real.exp (2 * u) : ℝ) : ℂ) ^ (-(3 / 4 : ℂ)) = ((Real.exp (-(3 * u / 2)) : ℝ) : ℂ) := by
      rw [show (-(3 / 4 : ℂ)) = ((-(3 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    rw [hpow]
    have hexp_comb : ((2 * Real.exp (2 * u) : ℝ) : ℂ) * ((Real.exp (-(u / 2)) * polyaThetaTailG u : ℝ) : ℂ) *
        ((Real.exp (-(3 * u / 2)) : ℝ) : ℂ) = (2 : ℂ) * (polyaThetaTailG u : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (2 * Real.exp (2 * u)) * (Real.exp (-(u / 2)) * polyaThetaTailG u) * Real.exp (-(3 * u / 2))
          = 2 * polyaThetaTailG u * (Real.exp (2 * u) * Real.exp (-(u / 2)) * Real.exp (-(3 * u / 2))) := by ring
        _ = 2 * polyaThetaTailG u * Real.exp (2 * u + -(u / 2) + -(3 * u / 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ = 2 * polyaThetaTailG u := by
            rw [show 2 * u + -(u / 2) + -(3 * u / 2) = 0 by ring, Real.exp_zero, mul_one]
    have harg : z * ((1 / 2 : ℂ) * ((2 * u : ℝ) : ℂ)) = z * (u : ℂ) := by push_cast; ring
    rw [harg]
    calc (1 / 2 : ℂ) * (((2 * Real.exp (2 * u) : ℝ) : ℂ) *
            (((Real.exp (-(u / 2)) * polyaThetaTailG u : ℝ) : ℂ) *
              ((Real.exp (-(3 * u / 2)) : ℝ) : ℂ) * Complex.cosh (z * (u : ℂ))))
        = (1 / 2 : ℂ) * (((2 * Real.exp (2 * u) : ℝ) : ℂ) *
            ((Real.exp (-(u / 2)) * polyaThetaTailG u : ℝ) : ℂ) *
            ((Real.exp (-(3 * u / 2)) : ℝ) : ℂ)) * Complex.cosh (z * (u : ℂ)) := by ring
      _ = (1 / 2 : ℂ) * ((2 : ℂ) * (polyaThetaTailG u : ℂ)) * Complex.cosh (z * (u : ℂ)) := by rw [hexp_comb]
      _ = (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ)) := by ring
  -- Step 2: Single-shot FTC integration by parts on `F(u) = g(u) z sinh(zu) - g'(u) cosh(zu)`
  have hcont_g : Continuous polyaThetaTailG :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaThetaTailG u).continuousAt
  have hcont_g' : Continuous polyaThetaTailG' :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaThetaTailG' u).continuousAt
  have hcont_g'' : Continuous polyaThetaTailG'' := by
    refine continuous_polyaPolySeries (P := fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)
      (P' := fun x => -6 + 8 * x) (C₁ := 10) (C₂ := 60) (d₁ := 2) (d₂ := 3) (by norm_num) (by norm_num)
      (fun x => by
        convert ((hasDerivAt_const x (1 / 4 : ℝ)).sub ((hasDerivAt_id x).const_mul 6)).add
          ((hasDerivAt_pow 2 x).const_mul 4) using 1; ring)
      (fun x hx => by rw [abs_le]; constructor <;> nlinarith)
      (fun x hx => by
        have h1 : (1 / 2 : ℝ) * ((1 / 4 : ℝ) - 6 * x + 4 * x ^ 2) +
            2 * x * ((-6 + 8 * x) - ((1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)) =
            (1 / 8 : ℝ) - (31 / 2 : ℝ) * x + 30 * x ^ 2 - 8 * x ^ 3 := by ring
        rw [h1, abs_le]
        have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
        have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
        constructor <;> nlinarith)
  have hint_g : IntegrableOn (fun u : ℝ => (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))) (Set.Ioi 0) :=
    (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
      (by norm_num) (fun _ _ => by norm_num) 0 ‖z‖).1 _
      ((Complex.continuous_ofReal.comp hcont_g).mul
        (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      (fun u hu => by
        rw [pow_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hnorm_cosh u (Set.mem_Ioi.mp hu).le) (abs_nonneg _))
  have hint_g'' : IntegrableOn (fun u : ℝ => (polyaThetaTailG'' u : ℂ) * Complex.cosh (z * (u : ℂ))) (Set.Ioi 0) :=
    (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)
      (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) 0 ‖z‖).1 _
      ((Complex.continuous_ofReal.comp hcont_g'').mul
        (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      (fun u hu => by
        rw [pow_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hnorm_cosh u (Set.mem_Ioi.mp hu).le) (abs_nonneg _))
  let F : ℝ → ℂ := fun u =>
    (polyaThetaTailG u : ℂ) * (z * Complex.sinh (z * (u : ℂ))) -
      (polyaThetaTailG' u : ℂ) * Complex.cosh (z * (u : ℂ))
  have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (((polyaThetaTailG u : ℂ) * z ^ 2 - (polyaThetaTailG'' u : ℂ)) * Complex.cosh (z * (u : ℂ))) u := by
    intro u _
    have hg1 : HasDerivAt (fun t : ℝ => (polyaThetaTailG t : ℂ)) (polyaThetaTailG' u : ℂ) u :=
      (hasDerivAt_polyaThetaTailG u).ofReal_comp
    have hg2 : HasDerivAt (fun t : ℝ => (polyaThetaTailG' t : ℂ)) (polyaThetaTailG'' u : ℂ) u :=
      (hasDerivAt_polyaThetaTailG' u).ofReal_comp
    have hzu : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul z
    have hsh : HasDerivAt (fun t : ℝ => z * Complex.sinh (z * (t : ℂ))) (z ^ 2 * Complex.cosh (z * (u : ℂ))) u := by
      convert ((Complex.hasDerivAt_sinh (z * (u : ℂ))).comp u hzu).const_mul z using 1; ring
    have hch : HasDerivAt (fun t : ℝ => Complex.cosh (z * (t : ℂ))) (Complex.sinh (z * (u : ℂ)) * z) u :=
      (Complex.hasDerivAt_cosh (z * (u : ℂ))).comp u hzu
    convert (hg1.mul hsh).sub (hg2.mul hch) using 1; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht1 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
      (by norm_num) (fun _ _ => by norm_num) 0 ‖z‖).2.const_mul ‖z‖
    have ht2 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => (1 / 2 : ℝ) - 2 * x)
      (C := 2) (d := 1) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> linarith) 0 ‖z‖).2
    have hsum_t : Tendsto (fun u : ℝ =>
        ‖z‖ * (u ^ 0 * Real.exp (‖z‖ * u) * |polyaThetaTailG u|) +
          u ^ 0 * Real.exp (‖z‖ * u) * |polyaThetaTailG' u|) atTop (𝓝 0) := by
      simpa using ht1.add ht2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => ?_) hsum_t
    dsimp only [F]
    refine (norm_sub_le _ _).trans ?_
    rw [pow_zero, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |polyaThetaTailG u| * (‖z‖ * ‖Complex.sinh (z * (u : ℂ))‖) ≤
        ‖z‖ * (Real.exp (‖z‖ * u) * |polyaThetaTailG u|) := by
      have := hnorm_sinh u hu; nlinarith [abs_nonneg (polyaThetaTailG u), norm_nonneg z]
    have h2 : |polyaThetaTailG' u| * ‖Complex.cosh (z * (u : ℂ))‖ ≤
        Real.exp (‖z‖ * u) * |polyaThetaTailG' u| := by
      have := hnorm_cosh u hu; nlinarith [abs_nonneg (polyaThetaTailG' u)]
    linarith
  have hint_F' : IntegrableOn
      (fun u : ℝ => ((polyaThetaTailG u : ℂ) * z ^ 2 - (polyaThetaTailG'' u : ℂ)) * Complex.cosh (z * (u : ℂ)))
      (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => z ^ 2 * ((polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))))
        (Set.Ioi 0) := hint_g.const_mul (z ^ 2)
    refine (h1.sub hint_g'').congr_fun (fun u _ => by ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_F' hF_tendsto
  have hF0 : F 0 = (1 / 2 : ℂ) := by
    dsimp only [F]
    rw [Complex.ofReal_zero, mul_zero, Complex.sinh_zero, mul_zero, mul_zero, zero_sub,
      Complex.cosh_zero, mul_one, polyaThetaTailG'_zero]
    push_cast; ring
  rw [hF0, zero_sub] at hftc
  have h_polya_eq :
      completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
    have hxi_g : completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) =
        (1 / 2 : ℂ) - ((1 / 4 : ℂ) - z ^ 2) *
          ∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
      unfold completedXiAbsorber
      rw [show (1 / 2 : ℂ) * ((1 / 4 : ℂ) - z ^ 2) * _ =
          ((1 / 4 : ℂ) - z ^ 2) * ((1 / 2 : ℂ) * _) by ring, h_cov]
    have hsplit_int :
        (∫ u in Set.Ioi (0 : ℝ),
          ((polyaThetaTailG u : ℂ) * z ^ 2 - (polyaThetaTailG'' u : ℂ)) * Complex.cosh (z * (u : ℂ))) =
        z ^ 2 * (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))) -
          (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG'' u : ℂ) * Complex.cosh (z * (u : ℂ))) := by
      rw [← integral_const_mul, ← integral_sub (hint_g.const_mul (z ^ 2)) hint_g'']
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [hsplit_int] at hftc
    have hphi_int :
        (∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ))) =
        (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG'' u : ℂ) * Complex.cosh (z * (u : ℂ))) -
          (1 / 4 : ℂ) * (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))) := by
      rw [← integral_const_mul, ← integral_sub hint_g'' (hint_g.const_mul (1 / 4 : ℂ))]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [polyaKernelPhi_eq_g''_sub_quarter_g]; push_cast; ring
    rw [hxi_g, hphi_int]
    linear_combination -hftc
  refine ⟨h_polya_eq, ?_⟩
  -- Step 3: Interchange `∫` and `∑'` via `hasSum_integral_of_dominated_convergence`
  rw [h_polya_eq]
  have hcont_phi : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaKernelPhi u).continuousAt
  have hphi_eq_poly : polyaKernelPhi = polyaPolySeries (fun x => 4 * x ^ 2 - 6 * x) := by
    ext t; unfold polyaKernelPhi polyaTerm polyaPolySeries; rfl
  let term : ℕ → ℝ → ℂ := fun n u =>
    (polyaKernelPhi u : ℂ) * ((z * (u : ℂ)) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ))
  let bound : ℝ → ℝ := fun u => polyaKernelPhi u * Real.cosh (‖z‖ * u)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have h1 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => 4 * x ^ 2 - 6 * x)
      (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) 0 ‖z‖).1
      (fun u => (bound u : ℂ))
      (Complex.continuous_ofReal.comp (hcont_phi.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (fun u hu => by
        have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
        have hcosh_le : Real.cosh (‖z‖ * u) ≤ Real.exp (‖z‖ * u) := by
          rw [Real.cosh_eq]
          have hle : Real.exp (-(‖z‖ * u)) ≤ Real.exp (‖z‖ * u) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z, (Set.mem_Ioi.mp hu).le])
          linarith
        dsimp only [bound]
        rw [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hpos (Real.cosh_pos _)),
          ← hphi_eq_poly, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hcosh_le hpos.le)
    simpa [IntegrableOn] using h1.re
  have hhs_int : HasSum (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), term n u)
      (∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ))) := by
    refine hasSum_integral_of_dominated_convergence (F := term) (bound := bound)
      (fun n => ((Complex.continuous_ofReal.comp hcont_phi).mul
        (((continuous_const.mul Complex.continuous_ofReal).pow (2 * n)).div_const _)).aestronglyMeasurable)
      hbound_int ?_ ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
      have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hterm_norm : ‖term n u‖ = polyaKernelPhi u * ((‖z‖ * u) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ)) := by
        dsimp only [term]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_div, norm_pow,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_nn, Complex.norm_natCast]
      rw [hterm_norm]
      refine mul_le_mul_of_nonneg_left ?_ hpos.le
      exact (Real.hasSum_cosh (‖z‖ * u)).summable.le_tsum n (fun _ _ => by positivity) |>.trans_eq
        (Real.hasSum_cosh (‖z‖ * u)).tsum_eq
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
      have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hsum_le : ∀ s : Finset ℕ, ‖∑ n ∈ s, term n u‖ ≤ bound u := fun s => by
        refine (norm_sum_le _ _).trans ?_
        have hrew : ∑ n ∈ s, ‖term n u‖ =
            polyaKernelPhi u * ∑ n ∈ s, (‖z‖ * u) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only [term]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_div, norm_pow,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_nn, Complex.norm_natCast]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          ((Real.hasSum_cosh (‖z‖ * u)).summable.sum_le_tsum s (fun _ _ => by positivity) |>.trans_eq
            (Real.hasSum_cosh (‖z‖ * u)).tsum_eq) hpos.le
      exact Filter.Eventually.of_forall hsum_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hc := (Complex.hasSum_cosh (z * (u : ℂ))).mul_left (polyaKernelPhi u : ℂ)
      exact hc
  refine hhs_int.congr_fun fun n => ?_
  dsimp only [term]
  have hfac_n : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_2n : ((Nat.factorial (2 * n) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  unfold xiPolyaJensenGamma xiPolyaMoments
  have hint_c : (∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) *
      ((z * (u : ℂ)) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ))) =
      (z ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ)) *
        ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * polyaKernelPhi u : ℝ) : ℂ) := by
    rw [← integral_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow]; push_cast; ring
  rw [hint_c]
  push_cast
  field_simp [hfac_n, hfac_2n]

-- ============================================================================
-- SECTION 5: STRICT POSITIVITY, LOG-CONVEXITY (`RH-GUARD-09`), AND THE
--            1D CHEBYSHEV RADIAL LOG-SLOPE MOMENT ENGINE (`GRH4a.3`–`GRH4a.4`)
-- ============================================================================

/-- Helper: Cauchy–Schwarz `M_{n+1}^2 ≤ M_n * M_{n+2}` for any positive measurable weight `w` on `Ioi 0`. -/
private theorem moment_sq_le_mul_of_nonneg {w : ℝ → ℝ} (hw : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ w u)
    {n : ℕ}
    (h0 : IntegrableOn (fun u : ℝ => u ^ (2 * n) * w u) (Set.Ioi 0))
    (h1 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 1)) * w u) (Set.Ioi 0))
    (h2 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 2)) * w u) (Set.Ioi 0)) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u) ^ 2 ≤
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * w u) *
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 2)) * w u) := by
  let A := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * w u
  let B := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u
  let C := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 2)) * w u
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have hcomb : A * t ^ 2 + 2 * B * t + C =
        ∫ u in Set.Ioi (0 : ℝ), (t * u ^ n + u ^ (n + 2)) ^ 2 * w u := by
      dsimp only [A, B, C]
      rw [mul_comm _ (t ^ 2), ← integral_const_mul, mul_comm (2 * _) t,
        show t * (2 * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u) =
          (2 * t) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * w u by ring,
        ← integral_const_mul, ← integral_add (h0.const_mul (t ^ 2)) (h1.const_mul (2 * t)),
        ← integral_add ((h0.const_mul (t ^ 2)).add (h1.const_mul (2 * t))) h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hp1 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      have hp2 : u ^ (2 * (n + 1)) = u ^ n * u ^ (n + 2) := by rw [← pow_add]; congr 1; ring
      have hp3 : u ^ (2 * (n + 2)) = (u ^ (n + 2)) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp1, hp2, hp3]; ring
    rw [hcomb]
    exact setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun u hu =>
    mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hw u hu)
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hB
      have h1 := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      rw [mul_div_cancel₀ _ h2B] at h1; linarith
    rw [hB0, hA0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Helper: `u^{2n} * polyaKernelPhi u` is integrable on `Ioi 0` for all `n : ℕ`. -/
theorem integrableOn_pow_polyaKernelPhi (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ (2 * n) * polyaKernelPhi u) (Set.Ioi 0) := by
  have hcont_phi : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaKernelPhi u).continuousAt
  have hphi_eq_poly : polyaKernelPhi = polyaPolySeries (fun x => 4 * x ^ 2 - 6 * x) := by
    ext t; unfold polyaKernelPhi polyaTerm polyaPolySeries; rfl
  have h1 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => 4 * x ^ 2 - 6 * x)
    (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) (2 * n) 0).1
    (fun u => ((u ^ (2 * n) * polyaKernelPhi u : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_pow (2 * n)).mul hcont_phi)).aestronglyMeasurable
    (fun u hu => by
      have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
      rw [zero_mul, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) hpos.le),
        ← hphi_eq_poly, abs_of_pos hpos])
  simpa [IntegrableOn] using h1.re

/-- Helper: strict positivity of `∫_{u > 0} u^{2n} Φ(u) du` for continuous positive integrable `Φ`. -/
private theorem setIntegral_Ioi_pow_pos {Φ : ℝ → ℝ} {n : ℕ}
    (hcont : ContinuousOn Φ (Set.Ioi 0)) (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hint : IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0)) :
    0 < ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u := by
  have hcont_f : ContinuousOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0) :=
    (continuous_pow (2 * n)).continuousOn.mul hcont
  have hf_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < u ^ (2 * n) * Φ u := fun u hu =>
    mul_pos (pow_pos (Set.mem_Ioi.mp hu) _) (hpos u hu)
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  have h1 : ∃ c > 0, ∀ u ∈ Set.Icc (1 : ℝ) 2, c ≤ u ^ (2 * n) * Φ u := by
    have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ (hcont_f.mono hsub)
    exact ⟨u₀ ^ (2 * n) * Φ u₀, hf_pos u₀ (hsub hu₀_mem), fun u hu => hu₀_min hu⟩
  obtain ⟨c, hc, hcle⟩ := h1
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => Set.mem_Ioi.mpr (by linarith [hu.1])
  have hmono : (∫ u in Set.Icc (1 : ℝ) 2, u ^ (2 * n) * Φ u) ≤
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * Φ u :=
    setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hf_pos u hu).le)
      (Eventually.of_forall hsub)
  have hlow : c ≤ ∫ u in Set.Icc (1 : ℝ) 2, u ^ (2 * n) * Φ u := by
    have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, c) = c := by
      simp [Real.volume_Icc]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Icc hcle
  linarith

/-- **`GRH4a.3` (Strict Positivity & `RH-GUARD-09` Raw-Moment Log-Convexity Receipt):**
    1. `0 < xiPolyaMoments n` and `0 < xiPolyaJensenGamma n` for all `n : ℕ`;
    2. Raw Pólya moments `xiPolyaMoments` are log-convex (`M_{n+1}^2 ≤ M_n * M_{n+2}`);
    3. Raw `#122` absorber moments `xiRawAbsorberMoments` are log-convex (`M_{n+1}^2 ≤ M_n * M_{n+2}`),
       formally certifying `RH-GUARD-09` (Cauchy–Schwarz yields the opposite direction from Turán!). -/
theorem xiPolyaJensenGamma_pos_and_raw_moments_logConvex (n : ℕ) :
    0 < xiPolyaMoments n ∧
    0 < xiPolyaJensenGamma n ∧
    xiPolyaMoments (n + 1) ^ 2 ≤ xiPolyaMoments n * xiPolyaMoments (n + 2) ∧
    xiRawAbsorberMoments (n + 1) ^ 2 ≤ xiRawAbsorberMoments n * xiRawAbsorberMoments (n + 2) := by
  have hcont_phi : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaKernelPhi u).continuousAt
  have hmom_pos : 0 < xiPolyaMoments n :=
    setIntegral_Ioi_pow_pos hcont_phi.continuousOn
      (fun u _ => polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)
      (integrableOn_pow_polyaKernelPhi n)
  have hgam_pos : 0 < xiPolyaJensenGamma n := by
    unfold xiPolyaJensenGamma
    have h1 : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h2 : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
    positivity
  have hphi_lc : xiPolyaMoments (n + 1) ^ 2 ≤ xiPolyaMoments n * xiPolyaMoments (n + 2) :=
    moment_sq_le_mul_of_nonneg (fun u _ => (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u).le)
      (integrableOn_pow_polyaKernelPhi n) (integrableOn_pow_polyaKernelPhi (n + 1))
      (integrableOn_pow_polyaKernelPhi (n + 2))
  -- Rewrite `xiRawAbsorberMoments k = 2 * ∫_{u > 0} u^{2k} g(u) du` via `t = exp(2u)`!
  have hraw_eq : ∀ k : ℕ, xiRawAbsorberMoments k =
      2 * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * polyaThetaTailG u := by
    intro k
    have himg : (fun u : ℝ => Real.exp (2 * u)) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩
        exact Set.mem_Ioi.mpr (Real.one_lt_exp_iff.mpr (by linarith [Set.mem_Ioi.mp hu]))
      · intro ht
        refine ⟨Real.log t / 2, Set.mem_Ioi.mpr (div_pos (Real.log_pos (Set.mem_Ioi.mp ht)) two_pos), ?_⟩
        rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith [Set.mem_Ioi.mp ht])]
    have hinj : Set.InjOn (fun u : ℝ => Real.exp (2 * u)) (Set.Ioi (0 : ℝ)) := fun u₁ _ u₂ _ h => by
      have := Real.exp_injective h; linarith
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * u)) (Set.Ioi (0 : ℝ)) u := fun u _ => by
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      simpa [mul_comm] using h2.exp.hasDerivWithinAt
    unfold xiRawAbsorberMoments
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * u)), smul_eq_mul,
      parityThetaKernel_exp_sub_one_eq_g, Complex.ofReal_re, Real.log_exp,
      ← Real.exp_mul]
    have hpow : Real.exp (2 * u) * Real.exp (-(u / 2)) * Real.exp (2 * u * -(3 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show 2 * u + -(u / 2) + 2 * u * -(3 / 4 : ℝ) = 0 by ring, Real.exp_zero]
    have harg : (1 / 2 : ℝ) * (2 * u) = u := by ring
    rw [harg]
    calc 2 * Real.exp (2 * u) * (Real.exp (-(u / 2)) * polyaThetaTailG u * Real.exp (2 * u * -(3 / 4 : ℝ)) * u ^ (2 * k))
        = 2 * (u ^ (2 * k) * polyaThetaTailG u) * (Real.exp (2 * u) * Real.exp (-(u / 2)) * Real.exp (2 * u * -(3 / 4 : ℝ))) := by ring
      _ = 2 * (u ^ (2 * k) * polyaThetaTailG u) := by rw [hpow, mul_one]
  have hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ polyaThetaTailG u := fun u _ =>
    tsum_nonneg fun _ => by positivity
  have hg_int : ∀ k : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * k) * polyaThetaTailG u) (Set.Ioi 0) := fun k => by
    have hcont_g : Continuous polyaThetaTailG :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaThetaTailG u).continuousAt
    have h1 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
      (by norm_num) (fun _ _ => by norm_num) (2 * k) 0).1
      (fun u => ((u ^ (2 * k) * polyaThetaTailG u : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((continuous_pow (2 * k)).mul hcont_g)).aestronglyMeasurable
      (fun u hu => by
        rw [zero_mul, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hg_nn u hu)),
          abs_of_nonneg (hg_nn u hu)])
    simpa [IntegrableOn] using h1.re
  have hraw_lc : xiRawAbsorberMoments (n + 1) ^ 2 ≤ xiRawAbsorberMoments n * xiRawAbsorberMoments (n + 2) := by
    rw [hraw_eq n, hraw_eq (n + 1), hraw_eq (n + 2)]
    nlinarith [moment_sq_le_mul_of_nonneg hg_nn (hg_int n) (hg_int (n + 1)) (hg_int (n + 2))]
  exact ⟨hmom_pos, hgam_pos, hphi_lc, hraw_lc⟩

/-- **`GRH4a.4` (1D Chebyshev Radial Log-Slope Moment Engine → All-`n` Degree-2 Turán Hyperbolicity):**
    For ANY positive `C¹` rapidly-decaying kernel `Φ : ℝ → ℝ` on `(0, ∞)` whose radial log-slope
    `F(u) = -Φ'(u) / (u * Φ(u))` is monotone non-decreasing on `(0, ∞)`, its normalized moments
    `γ n = (n! / (2n)!) * ∫_{u > 0} u^{2n} Φ(u) du` satisfy Turán's inequality `γ n * γ (n + 2) ≤ γ (n + 1)^2`
    AND `#123`'s `IsHyperbolicRealPoly (jensenPoly γ 2 n)` for EVERY `n : ℕ`! -/
theorem turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone
    {Φ Φ' : ℝ → ℝ}
    (hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Φ u)
    (hcont0 : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint_mom : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n) * Φ u) (Set.Ioi 0))
    (hint_der : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ (2 * n + 1) * Φ' u) (Set.Ioi 0))
    (htend : ∀ n : ℕ, Tendsto (fun u : ℝ => u ^ (2 * n + 1) * Φ u) atTop (𝓝 0))
    (hmono : MonotoneOn (fun u : ℝ => -Φ' u / (u * Φ u)) (Set.Ioi 0)) (n : ℕ) :
    let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    0 < γ n ∧ γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 ∧ IsHyperbolicRealPoly (jensenPoly γ 2 n) := by
  dsimp only
  let b : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
  let γ : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)) * b k
  let F : ℝ → ℝ := fun u => -Φ' u / (u * Φ u)
  have hcont_Φ : ContinuousOn Φ (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun u hu => (hderiv u hu).continuousAt
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k => setIntegral_Ioi_pow_pos hcont_Φ hpos (hint_mom k)
  have hγ_pos : ∀ k : ℕ, 0 < γ k := fun k => by
    dsimp only [γ]
    have h1 : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * k)
    exact mul_pos (div_pos h1 h2) (hb_pos k)
  -- Step 1: Integration by parts `(2k + 1) * b k = ∫_{u > 0} u^{2k + 2} F(u) Φ(u) du`
  have hibp : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * b k =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 2) * F u * Φ u := by
    intro k
    have hG_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) * Φ t)
          (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u) u := fun u hu => by
      have hp := hasDerivAt_pow (2 * k + 1) u
      simpa [Nat.add_sub_cancel] using hp.mul (hderiv u hu)
    have hG_tend0 : Tendsto (fun t : ℝ => t ^ (2 * k + 1) * Φ t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (2 * k + 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (Nat.succ_ne_zero (2 * k))] using
          ((continuous_pow (2 * k + 1)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) := hcont0.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      simpa using h1.mul h2
    have hG'_int : IntegrableOn
        (fun u : ℝ => ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0) :=
      ((hint_mom k).const_mul ((2 * k + 1 : ℕ) : ℝ) |>.congr_fun (fun u _ => by ring) measurableSet_Ioi).add
        (hint_der k)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG_tend0 hG_deriv hG'_int (htend k)
    rw [sub_self] at hftc
    have hsplit : (∫ u in Set.Ioi (0 : ℝ), ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u) =
        ((2 * k + 1 : ℕ) : ℝ) * b k + ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 1) * Φ' u := by
      rw [integral_add
        ((hint_mom k).const_mul ((2 * k + 1 : ℕ) : ℝ) |>.congr_fun (fun u _ => by ring) measurableSet_Ioi)
        (hint_der k)]
      congr 1; dsimp only [b]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [hsplit] at hftc
    have hneg : ((2 * k + 1 : ℕ) : ℝ) * b k = ∫ u in Set.Ioi (0 : ℝ), -(u ^ (2 * k + 1) * Φ' u) := by
      rw [integral_neg]; linarith
    rw [hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hΦ0 : Φ u ≠ 0 := (hpos u hu).ne'
    dsimp only [F]
    rw [show u ^ (2 * k + 2) = u ^ (2 * k + 1) * u by rw [pow_succ]]
    field_simp [hu0, hΦ0]
  -- Step 2: 1D Chebyshev positivity at `u₀ = sqrt(b_{n+2} / b_{n+1})`
  let c : ℝ := b (n + 2) / b (n + 1)
  have hc_pos : 0 < c := div_pos (hb_pos (n + 2)) (hb_pos (n + 1))
  let u₀ : ℝ := Real.sqrt c
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr hc_pos
  have hu₀_sq : u₀ ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hint_F1 : IntegrableOn (fun u : ℝ => u ^ (2 * n + 2) * F u * Φ u) (Set.Ioi 0) :=
    (hint_der n).neg.congr_fun (fun u hu => by
      have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hΦ0 : Φ u ≠ 0 := (hpos u hu).ne'
      dsimp only [F]; rw [show u ^ (2 * n + 2) = u ^ (2 * n + 1) * u by rw [pow_succ]]
      field_simp [hu0, hΦ0]) measurableSet_Ioi
  have hint_F2 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 1) + 2) * F u * Φ u) (Set.Ioi 0) :=
    (hint_der (n + 1)).neg.congr_fun (fun u hu => by
      have hu0 : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hΦ0 : Φ u ≠ 0 := (hpos u hu).ne'
      dsimp only [F]; rw [show u ^ (2 * (n + 1) + 2) = u ^ (2 * (n + 1) + 1) * u by rw [pow_succ]]
      field_simp [hu0, hΦ0]) measurableSet_Ioi
  have hcheb_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ),
      (u ^ 2 - u₀ ^ 2) * (F u - F u₀) * (u ^ (2 * n + 2) * Φ u) := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hprod : 0 ≤ (u ^ 2 - u₀ ^ 2) * (F u - F u₀) := by
      rcases le_total u₀ u with hle | hle
      · exact mul_nonneg (by nlinarith) (sub_nonneg.mpr (hmono hu₀_pos hu hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr (hmono hu hu₀_pos hle))
    exact mul_nonneg hprod (mul_nonneg (pow_nonneg hu_pos.le _) (hpos u hu).le)
  have hcheb_eval : (∫ u in Set.Ioi (0 : ℝ), (u ^ 2 - u₀ ^ 2) * (F u - F u₀) * (u ^ (2 * n + 2) * Φ u)) =
      ((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) - c * (((2 * n + 1 : ℕ) : ℝ) * b n) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (2 * (n + 1) + 2) * F u * Φ u -
        u₀ ^ 2 * (u ^ (2 * n + 2) * F u * Φ u)) (Set.Ioi 0) :=
      hint_F2.sub (hint_F1.const_mul (u₀ ^ 2))
    have h2 : IntegrableOn (fun u : ℝ => F u₀ * (u ^ (2 * (n + 2)) * Φ u) -
        (u₀ ^ 2 * F u₀) * (u ^ (2 * (n + 1)) * Φ u)) (Set.Ioi 0) :=
      ((hint_mom (n + 2)).const_mul (F u₀)).sub ((hint_mom (n + 1)).const_mul (u₀ ^ 2 * F u₀))
    have hcongr : Set.EqOn
        (fun u : ℝ => (u ^ 2 - u₀ ^ 2) * (F u - F u₀) * (u ^ (2 * n + 2) * Φ u))
        (fun u : ℝ => (u ^ (2 * (n + 1) + 2) * F u * Φ u - u₀ ^ 2 * (u ^ (2 * n + 2) * F u * Φ u)) -
          (F u₀ * (u ^ (2 * (n + 2)) * Φ u) - (u₀ ^ 2 * F u₀) * (u ^ (2 * (n + 1)) * Φ u)))
        (Set.Ioi 0) := fun u _ => by
      have hp1 : u ^ (2 * (n + 1) + 2) = u ^ 2 * u ^ (2 * n + 2) := by rw [← pow_add]; congr 1; ring
      have hp2 : u ^ (2 * (n + 2)) = u ^ 2 * u ^ (2 * n + 2) := by rw [← pow_add]; congr 1; ring
      have hp3 : u ^ (2 * (n + 1)) = u ^ (2 * n + 2) := by congr 1; ring
      rw [hp1, hp2, hp3]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub h1 h2,
      integral_sub hint_F2 (hint_F1.const_mul (u₀ ^ 2)),
      integral_sub ((hint_mom (n + 2)).const_mul (F u₀)) ((hint_mom (n + 1)).const_mul (u₀ ^ 2 * F u₀)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← hibp (n + 1), ← hibp n, hu₀_sq]
    have hzero : F u₀ * b (n + 2) - c * F u₀ * b (n + 1) = 0 := by
      dsimp only [c]; field_simp [(hb_pos (n + 1)).ne']; ring
    change (((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) - c * (((2 * n + 1 : ℕ) : ℝ) * b n)) -
      (F u₀ * b (n + 2) - c * F u₀ * b (n + 1)) = _
    rw [hzero, sub_zero]
  have hb_turan : ((2 * n + 1 : ℕ) : ℝ) * b n * b (n + 2) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) ^ 2 := by
    have hge : c * (((2 * n + 1 : ℕ) : ℝ) * b n) ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) * b (n + 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hge (hb_pos (n + 1)).le
    dsimp only [c] at hmul
    rw [mul_right_comm, div_mul_cancel₀ _ (hb_pos (n + 1)).ne'] at hmul
    linarith
  -- Step 3: Exact factorial cancellation `(2n + 1)/(2n + 3) * (b_n b_{n+2} / b_{n+1}^2) = γ_n γ_{n+2} / γ_{n+1}^2`
  have hγ_turan : γ n * γ (n + 2) ≤ γ (n + 1) ^ 2 := by
    dsimp only [γ]
    have hf1 : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hf2 : (Nat.factorial (n + 2) : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [show n + 2 = (n + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf21 : (Nat.factorial (2 * (n + 1)) : ℝ) =
        ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf22 : (Nat.factorial (2 * (n + 2)) : ℝ) =
        ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) *
          (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 2) = (2 * n + 3) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 3 = (2 * n + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpos_fn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpos_f2n : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
    have hden_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
        ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial (2 * n) : ℝ) ^ 2 := by positivity
    rw [hf1, hf2, hf21, hf22]
    have hcast1 : ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((2 * n + 4 : ℕ) : ℝ) = 2 * ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast3 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast3] at hb_turan
    have hdiff :
        (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) /
          (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ)) * b (n + 1)) ^ 2 -
        ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ) * b n) *
          (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) /
            (((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) *
              (Nat.factorial (2 * n) : ℝ)) * b (n + 2)) =
        ((Nat.factorial n : ℝ) ^ 2 / (4 * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ 2 *
          (Nat.factorial (2 * n) : ℝ) ^ 2)) *
          (((2 * n + 3 : ℕ) : ℝ) * b (n + 1) ^ 2 - ((2 * n + 1 : ℕ) : ℝ) * b n * b (n + 2)) := by
      rw [hcast1, hcast2]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2n3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1, hn2, h2n1, h2n3, hpos_f2n.ne']
      ring
    have hnn : 0 ≤ ((Nat.factorial n : ℝ) ^ 2 / (4 * ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ 2 *
        (Nat.factorial (2 * n) : ℝ) ^ 2)) *
        (((2 * n + 3 : ℕ) : ℝ) * b (n + 1) ^ 2 - ((2 * n + 1 : ℕ) : ℝ) * b n * b (n + 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  exact ⟨hγ_pos n, hγ_turan, (jensenPoly_deg2_hyperbolic_iff_turan (hγ_pos (n + 2)).ne').mpr hγ_turan⟩

end

#print axioms polyaKernelPhi_pos_even_and_zero_derivs
#print axioms completedXiAbsorber_eq_polyaIntegral_and_gamma_series
#print axioms integrableOn_pow_polyaKernelPhi
#print axioms xiPolyaJensenGamma_pos_and_raw_moments_logConvex
#print axioms turan_and_deg2_jensen_hyperbolic_of_radial_logSlope_monotone

end ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
