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

/-- Explicit derivative `Φ_*'(u)` of Pólya's kernel `polyaKernelPhi`. -/
noncomputable def polyaKernelPhiDeriv (u : ℝ) : ℝ :=
  ∑' m : ℕ,
    let x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    2 * Real.exp (u / 2) * (-8 * x ^ 3 + 30 * x ^ 2 - 15 * x) * Real.exp (-x)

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
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hmul : x ^ d / (2 : ℝ) ^ d ≤ Real.exp (x / 2) * (Nat.factorial d : ℝ) := by
    rw [← div_pow]; exact (div_le_iff₀ hfac_pos).mp h1
  have h2 : x ^ d ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by
    calc x ^ d ≤ Real.exp (x / 2) * (Nat.factorial d : ℝ) * (2 : ℝ) ^ d := (div_le_iff₀ h2pos).mp hmul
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
      linarith [Real.exp_le_one_iff.mpr (show -(x / 2) ≤ 0 by linarith), pow_mul_exp_neg_half_le d hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (u / 2) * |P x| * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (C * (1 + x ^ d)) * Real.exp (-x) := by gcongr; exact hP x hx
      _ = 2 * Real.exp (u / 2) * C * ((1 + x ^ d) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hsplit]; ring
      _ ≤ 2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)) * Real.exp (-(x / 2)) := by gcongr
      _ = (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
            Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp only [x]; congr 2; ring
  constructor
  · intro u
    exact Summable.of_norm_bounded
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
    have hc_le : Real.pi * Real.exp (2 * (u₀ - 1)) / 2 ≤ Real.pi * Real.exp (2 * u) / 2 := by
      nlinarith [Real.pi_pos]
    have he3 : Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi * Real.exp (2 * (u₀ - 1)) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    gcongr

/-- Universal termwise differentiation engine for `polyaPolySeries P`. -/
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
      refine (h2t.exp.const_mul a).congr_deriv ?_; ring
    have he1 : HasDerivAt (fun t : ℝ => 2 * Real.exp (t / 2)) (Real.exp (u / 2)) u := by
      have ht2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
      refine (ht2.exp.const_mul 2).congr_deriv ?_; ring
    have hPx : HasDerivAt (fun t : ℝ => P (a * Real.exp (2 * t)))
        (P' (a * Real.exp (2 * u)) * (2 * (a * Real.exp (2 * u)))) u :=
      (hP_deriv (a * Real.exp (2 * u))).comp u hx
    have hex : HasDerivAt (fun t : ℝ => Real.exp (-(a * Real.exp (2 * t))))
        (Real.exp (-(a * Real.exp (2 * u))) * -(2 * (a * Real.exp (2 * u)))) u :=
      hx.neg.exp
    refine ((he1.mul hPx).mul hex).congr_deriv ?_
    dsimp only [Q, a, Pi.mul_apply]; ring
  exact hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_sq_succ hc₀).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun m u _ => hterm m u) hbd (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)

/-- Helper: super-exponential decay `|polyaPolySeries P u| ≤ M * exp((1/2) u - (π/4) e^{2u})` for `u ≥ 0`. -/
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
      _ = (2 * C * ((1 + x ^ d) * Real.exp (-(x / 2)))) * Real.exp (u / 2) * Real.exp (-(x / 2)) := by
          rw [hsplit]; ring
      _ ≤ K * Real.exp (u / 2) * Real.exp (-(x / 2)) := by dsimp only [K]; gcongr
      _ ≤ K * Real.exp (u / 2) * (Real.exp (-((Real.pi / 4) * Real.exp (2 * u))) *
            Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [← Real.exp_add]; gcongr
      _ = (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
            Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  have hmaj : Summable (fun m : ℕ =>
      (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
        Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)) := hsum_tail.mul_left _
  have hle_norm : |polyaPolySeries P u| ≤ ∑' m : ℕ,
      (K * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) *
        Real.exp (-(Real.pi / 4) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le)).trans ?_
    exact Summable.tsum_le_tsum hterm_le (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le) hmaj
  rw [tsum_mul_left] at hle_norm
  linarith [hle_norm]

-- ============================================================================
-- SECTION 3: EVENNESS FROM JACOBI MODULARITY, POSITIVITY & ZERO-DERIVATIVES
-- ============================================================================

/-- Real Jacobi-theta tail `g(u) = 2 e^{u/2} ∑_{m ≥ 1} e^{-π m^2 e^{2u}} = e^{u/2}(Θ(e^{2u}) - 1)`. -/
noncomputable def polyaThetaTailG (u : ℝ) : ℝ :=
  ∑' m : ℕ, 2 * Real.exp (u / 2) * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))

private theorem polyaThetaTailG_eq_polySeries :
    polyaThetaTailG = polyaPolySeries (fun _ => 1) := by
  ext u; unfold polyaThetaTailG polyaPolySeries; exact tsum_congr fun m => by ring

private noncomputable def polyaThetaTailG' (u : ℝ) : ℝ :=
  polyaPolySeries (fun x => (1 / 2 : ℝ) - 2 * x) u

private noncomputable def polyaThetaTailG'' (u : ℝ) : ℝ :=
  polyaPolySeries (fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2) u

private theorem hasDerivAt_polyaThetaTailG (u : ℝ) :
    HasDerivAt polyaThetaTailG (polyaThetaTailG' u) u := by
  rw [polyaThetaTailG_eq_polySeries]
  have h := hasDerivAt_polyaPolySeries (P := fun _ => (1 : ℝ)) (P' := fun _ => 0)
    (C₁ := 1) (C₂ := 2) (d₁ := 0) (d₂ := 1) (by norm_num) (by norm_num)
    (fun x => hasDerivAt_const x 1)
    (fun x _ => by norm_num)
    (fun x hx => by
      have h1 : (1 / 2 : ℝ) * 1 + 2 * x * (0 - 1) = (1 / 2 : ℝ) - 2 * x := by ring
      rw [h1, abs_le]; constructor <;> linarith) u
  refine h.congr_deriv ?_
  unfold polyaThetaTailG' polyaPolySeries
  exact tsum_congr fun m => by ring

private theorem hasDerivAt_polyaThetaTailG' (u : ℝ) :
    HasDerivAt polyaThetaTailG' (polyaThetaTailG'' u) u := by
  have h := hasDerivAt_polyaPolySeries (P := fun x => (1 / 2 : ℝ) - 2 * x) (P' := fun _ => -2)
    (C₁ := 2) (C₂ := 10) (d₁ := 1) (d₂ := 2) (by norm_num) (by norm_num)
    (fun x => by
      refine ((hasDerivAt_const x (1 / 2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv ?_; ring)
    (fun x hx => by rw [abs_le]; constructor <;> linarith)
    (fun x hx => by
      have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 2 * x) + 2 * x * (-2 - ((1 / 2 : ℝ) - 2 * x)) =
          (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2 := by ring
      rw [h1, abs_le]; constructor <;> nlinarith) u
  refine h.congr_deriv ?_
  unfold polyaThetaTailG'' polyaPolySeries
  exact tsum_congr fun m => by ring

private theorem polyaKernelPhi_eq_g''_sub_quarter_g (u : ℝ) :
    polyaKernelPhi u = polyaThetaTailG'' u - (1 / 4 : ℝ) * polyaThetaTailG u := by
  have h1 := (polyaPolySeries_summable_and_bound (P := fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)
    (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) u).1 u
  have h2 := ((polyaPolySeries_summable_and_bound (P := fun _ => (1 : ℝ))
    (C := 1) (d := 0) (by norm_num) (fun _ _ => by norm_num) u).1 u).mul_left (1 / 4 : ℝ)
  rw [polyaThetaTailG_eq_polySeries]
  unfold polyaKernelPhi polyaTerm polyaThetaTailG'' polyaPolySeries
  rw [← tsum_mul_left, ← h1.tsum_sub h2]
  exact tsum_congr fun m => by ring

private theorem hasDerivAt_polyaKernelPhi (u : ℝ) :
    HasDerivAt polyaKernelPhi (polyaKernelPhiDeriv u) u := by
  have h_eq : polyaKernelPhi = polyaPolySeries (fun x => 4 * x ^ 2 - 6 * x) := by
    ext t; unfold polyaKernelPhi polyaTerm polyaPolySeries; rfl
  rw [h_eq]
  have h := hasDerivAt_polyaPolySeries (P := fun x => 4 * x ^ 2 - 6 * x) (P' := fun x => 8 * x - 6)
    (C₁ := 10) (C₂ := 60) (d₁ := 2) (d₂ := 3) (by norm_num) (by norm_num)
    (fun x => by
      refine (((hasDerivAt_pow 2 x).const_mul 4).sub ((hasDerivAt_id x).const_mul 6)).congr_deriv ?_
      simp; ring)
    (fun x hx => by rw [abs_le]; constructor <;> nlinarith)
    (fun x hx => by
      have h1 : (1 / 2 : ℝ) * (4 * x ^ 2 - 6 * x) + 2 * x * ((8 * x - 6) - (4 * x ^ 2 - 6 * x)) =
          -8 * x ^ 3 + 30 * x ^ 2 - 15 * x := by ring
      rw [h1, abs_le]
      have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
      have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
      constructor <;> nlinarith) u
  refine h.congr_deriv ?_
  unfold polyaKernelPhiDeriv polyaPolySeries
  exact tsum_congr fun m => by ring

private theorem evenKernel_exp_eq_g_add_exp (u : ℝ) :
    Real.exp (u / 2) * HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) =
      polyaThetaTailG u + Real.exp (u / 2) := by
  have ht : 0 < Real.exp (2 * u) := Real.exp_pos _
  have hhas := HurwitzZeta.hasSum_int_evenKernel 0 ht
  have hsplit := hhas.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hsplit
  have hval :
      HurwitzZeta.evenKernel (0 : AddCircle (1 : ℝ)) (Real.exp (2 * u)) +
        Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 * Real.exp (2 * u)) -
        ∑ i ∈ Finset.range 1,
          (Real.exp (-Real.pi * (((i : ℤ) : ℝ)) ^ 2 * Real.exp (2 * u)) +
            Real.exp (-Real.pi * ((-(i : ℤ) : ℝ)) ^ 2 * Real.exp (2 * u))) =
      HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1 := by
    simp
  have hsplit' : HasSum (fun m : ℕ =>
      Real.exp (-Real.pi * ((((m + 1 : ℕ) : ℤ) : ℝ)) ^ 2 * Real.exp (2 * u)) +
        Real.exp (-Real.pi * ((-(((m + 1 : ℕ) : ℤ)) : ℝ)) ^ 2 * Real.exp (2 * u)))
      (HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1) := by
    simpa [hval] using hsplit
  have hterm : ∀ m : ℕ,
      Real.exp (-Real.pi * ((((m + 1 : ℕ) : ℤ) : ℝ)) ^ 2 * Real.exp (2 * u)) +
        Real.exp (-Real.pi * ((-(((m + 1 : ℕ) : ℤ)) : ℝ)) ^ 2 * Real.exp (2 * u)) =
      2 * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) := fun m => by
    have h1 : ((((m + 1 : ℕ) : ℤ) : ℝ)) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    have h2 : ((-(((m + 1 : ℕ) : ℤ)) : ℝ)) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    rw [h1, h2, show -Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) =
      -(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) by ring]
    ring
  have hsum2 : HasSum (fun m : ℕ => 2 * Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u))))
      (HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1) :=
    hsplit'.congr_fun fun m => (hterm m).symm
  have hmul := hsum2.mul_left (Real.exp (u / 2))
  have hEq : polyaThetaTailG u = Real.exp (u / 2) * (HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) - 1) := by
    rw [← hmul.tsum_eq]
    unfold polyaThetaTailG
    exact tsum_congr fun m => by ring
  linarith

private theorem thetaSymmE_even (u : ℝ) :
    polyaThetaTailG (-u) + Real.exp (-u / 2) = polyaThetaTailG u + Real.exp (u / 2) := by
  rw [← evenKernel_exp_eq_g_add_exp (-u), ← evenKernel_exp_eq_g_add_exp u,
    HurwitzZeta.evenKernel_functional_equation]
  have hcos : HurwitzZeta.cosKernel 0 (1 / Real.exp (2 * -u)) =
      HurwitzZeta.evenKernel 0 (Real.exp (2 * u)) := by
    rw [← HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
    congr 1; rw [one_div, ← Real.exp_neg]; congr 1; ring
  have hrpow : (Real.exp (2 * -u)) ^ (1 / 2 : ℝ) = Real.exp (-u) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hcos, hrpow, one_div, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

private theorem even_deriv_neg_and_zero {f : ℝ → ℝ} (heven : ∀ u, f (-u) = f u) :
    (∀ u, deriv f (-u) = -deriv f u) ∧ deriv f 0 = 0 ∧ iteratedDeriv 3 f 0 = 0 := by
  have hd1 : ∀ u, deriv f (-u) = -deriv f u := fun u => by
    have h := deriv_comp_neg f u
    rw [show (fun y => f (-y)) = f from funext heven] at h
    linarith
  have hd10 : deriv f 0 = 0 := by have := hd1 0; rw [neg_zero] at this; linarith
  have hd2 : ∀ u, deriv (deriv f) (-u) = deriv (deriv f) u := fun u => by
    have h := deriv_comp_neg (deriv f) u
    have hneg : (fun y => deriv f (-y)) = -(deriv f) := funext hd1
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
  have hE_even : ∀ u, E (-u) = E u := fun u => thetaSymmE_even u
  have hE_deriv : HasDerivAt E (polyaThetaTailG' 0 + 1 / 2) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) (1 / 2) 0 := by
      have ht : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
      simpa using ht.exp
    exact (hasDerivAt_polyaThetaTailG 0).add h2
  have hE0 : deriv E 0 = 0 := (even_deriv_neg_and_zero hE_even).2.1
  rw [hE_deriv.deriv] at hE0
  linarith

/-- **`GRH4a.1`:** Pólya's kernel `polyaKernelPhi` is strictly positive on all `ℝ`,
    strictly even (`Φ_*(-u) = Φ_*(u)`), differentiable everywhere with `polyaKernelPhiDeriv`,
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
    have hE_even : ∀ u, E (-u) = E u := fun u => thetaSymmE_even u
    have hE' : ∀ u : ℝ, deriv E u = polyaThetaTailG' u + (1 / 2 : ℝ) * Real.exp (u / 2) := fun u => by
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) ((1 / 2 : ℝ) * Real.exp (u / 2)) u := by
        have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
        simpa [mul_comm] using ht.exp
      exact ((hasDerivAt_polyaThetaTailG u).add h2).deriv
    have hE'' : ∀ u : ℝ, deriv (deriv E) u = polyaThetaTailG'' u + (1 / 4 : ℝ) * Real.exp (u / 2) := fun u => by
      rw [show deriv E = fun t => polyaThetaTailG' t + (1 / 2 : ℝ) * Real.exp (t / 2) from funext hE']
      have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (t / 2)) ((1 / 4 : ℝ) * Real.exp (u / 2)) u := by
        have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
        refine (ht.exp.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
      exact ((hasDerivAt_polyaThetaTailG' u).add h2).deriv
    have hphi_E : ∀ u : ℝ, polyaKernelPhi u = deriv (deriv E) u - (1 / 4 : ℝ) * E u := fun u => by
      rw [polyaKernelPhi_eq_g''_sub_quarter_g, hE'' u]; dsimp only [E]; ring
    have hE''_even : ∀ u : ℝ, deriv (deriv E) (-u) = deriv (deriv E) u := fun u => by
      have h1 := (even_deriv_neg_and_zero hE_even).1
      have h2 := deriv_comp_neg (deriv E) u
      rw [show (fun y => deriv E (-y)) = -(deriv E) from funext h1, deriv.neg] at h2
      linarith
    intro u
    rw [hphi_E (-u), hphi_E u, hE''_even u, hE_even u]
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
      have hprod1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u) := by
        have := Real.one_le_exp (show 0 ≤ 2 * u by linarith); nlinarith
      have hx_ge : Real.pi ≤ x := by dsimp only [x]; nlinarith [Real.pi_pos]
      have hquad : 0 < 4 * x ^ 2 - 6 * x := by nlinarith [Real.two_le_pi]
      positivity
    unfold polyaKernelPhi
    exact (hterm_pos 0).trans_le (hsum.le_tsum 0 (fun m _ => (hterm_pos m).le))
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
--            & GAMMA POWER SERIES (`GRH4a.2`) + DECAY EXPORTS
-- ============================================================================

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
    have hsq : u ^ 2 ≤ (Real.pi / 4) * Real.exp (2 * u) := by nlinarith [sq_nonneg u]
    have hcomp : (|c| + 1) * u - u ^ 2 ≤ (|c| + 1) * (|c| + 1) := by nlinarith [sq_nonneg (u - (|c| + 1))]
    nlinarith
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp ((|c| + 1) * (|c| + 1)) * Real.exp (-u)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp ((|c| + 1) * (|c| + 1)) * Real.exp (-1 * u)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).const_mul _
    exact IntegrableOn.congr_fun h1 (fun u _ => by ring_nf) measurableSet_Ioi
  have hcont : Continuous (fun u : ℝ => Real.exp (c * u - (Real.pi / 4) * Real.exp (2 * u))) := by fun_prop
  refine ⟨hint_exp.mono' hcont.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hdom u (Set.mem_Ioi.mp hu).le
  · refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hdom u hu) ?_
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Real.exp ((|c| + 1) * (|c| + 1)))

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
      linarith [(div_le_iff₀ hfac_pos).mp (h2.trans h1)]
    calc u ^ k * Real.exp (a * u) * |polyaPolySeries P u|
        ≤ ((Nat.factorial k : ℝ) * Real.exp u) * Real.exp (a * u) *
            (M * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) := by gcongr; exact hMbd u hu
      _ = ((Nat.factorial k : ℝ) * M) *
            (Real.exp u * Real.exp (a * u) * Real.exp (u / 2 - (Real.pi / 4) * Real.exp (2 * u))) := by ring
      _ = ((Nat.factorial k : ℝ) * M) *
            Real.exp ((a + 3 / 2) * u - (Real.pi / 4) * Real.exp (2 * u)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have ⟨hint, htend⟩ := integrableOn_and_tendsto_double_exp (a + 3 / 2)
  refine ⟨fun f hf hfle => (hint.const_mul ((Nat.factorial k : ℝ) * M)).mono' hf ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hfle u hu).trans (hdom u (Set.mem_Ioi.mp hu).le)
  · refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hdom u hu) ?_
    simpa using htend.const_mul ((Nat.factorial k : ℝ) * M)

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
    have hmul := congrArg (fun v => Real.exp (-(u / 2)) * v) (evenKernel_exp_eq_g_add_exp u)
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hreal]

/-- Helper: change of variables `t = exp(2u)` from `Ioi 1` to `Ioi 0` for any Banach-space integrand. -/
private theorem setIntegral_Ioi_one_eq_exp2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ t in Set.Ioi (1 : ℝ), f t) =
      ∫ u in Set.Ioi (0 : ℝ), (2 * Real.exp (2 * u)) • f (Real.exp (2 * u)) := by
  have himg : (fun u : ℝ => Real.exp (2 * u)) '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩
      exact Set.mem_Ioi.mpr (Real.one_lt_exp_iff.mpr (by linarith [Set.mem_Ioi.mp hu]))
    · intro ht
      refine ⟨Real.log t / 2, Set.mem_Ioi.mpr (div_pos (Real.log_pos (Set.mem_Ioi.mp ht)) two_pos), ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.exp_log (by linarith [Set.mem_Ioi.mp ht])]
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (2 * u)) (Set.Ioi (0 : ℝ)) := fun u₁ _ u₂ _ h => by
    have := Real.exp_injective h; linarith
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * u)) (Set.Ioi (0 : ℝ)) u := fun u _ => by
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
    simpa [mul_comm] using h2.exp.hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * u))]

/-- Helper: integrability of `u^k * polyaKernelPhi u`, `u^k * polyaKernelPhiDeriv u`,
    decay `u^k * polyaKernelPhi u → 0`, and `t = e^{2u}` change-of-variables for `xiRawAbsorberMoments`. -/
theorem polyaKernelPhi_integrable_and_tendsto (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * polyaKernelPhi u) (Set.Ioi 0) ∧
    IntegrableOn (fun u : ℝ => u ^ k * polyaKernelPhiDeriv u) (Set.Ioi 0) ∧
    Tendsto (fun u : ℝ => u ^ k * polyaKernelPhi u) atTop (𝓝 0) ∧
    IntegrableOn (fun u : ℝ => u ^ (2 * k) * polyaThetaTailG u) (Set.Ioi 0) ∧
    (∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ polyaThetaTailG u) ∧
    xiRawAbsorberMoments k = 2 * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * polyaThetaTailG u := by
  have hcont_phi : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaKernelPhi u).continuousAt
  have hphi_eq : polyaKernelPhi = polyaPolySeries (fun x => 4 * x ^ 2 - 6 * x) := by
    ext t; unfold polyaKernelPhi polyaTerm polyaPolySeries; rfl
  have hphi'_eq : polyaKernelPhiDeriv = polyaPolySeries (fun x => -8 * x ^ 3 + 30 * x ^ 2 - 15 * x) := by
    ext t; unfold polyaKernelPhiDeriv polyaPolySeries; rfl
  have hcont_phi' : Continuous polyaKernelPhiDeriv := by
    rw [hphi'_eq]
    refine continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_polyaPolySeries (P := fun x => -8 * x ^ 3 + 30 * x ^ 2 - 15 * x)
        (P' := fun x => -24 * x ^ 2 + 60 * x - 15) (C₁ := 60) (C₂ := 500) (d₁ := 3) (d₂ := 4)
        (by norm_num) (by norm_num)
        (fun x => by
          refine ((((hasDerivAt_pow 3 x).const_mul (-8)).add ((hasDerivAt_pow 2 x).const_mul 30)).sub
            ((hasDerivAt_id x).const_mul 15)).congr_deriv ?_; simp; ring)
        (fun x hx => by
          have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
          have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
          rw [abs_le]; constructor <;> nlinarith)
        (fun x hx => by
          have hrew : (1 / 2 : ℝ) * (-8 * x ^ 3 + 30 * x ^ 2 - 15 * x) +
              2 * x * ((-24 * x ^ 2 + 60 * x - 15) - (-8 * x ^ 3 + 30 * x ^ 2 - 15 * x)) =
              16 * x ^ 4 - 112 * x ^ 3 + 165 * x ^ 2 - (75 / 2 : ℝ) * x := by ring
          rw [hrew, abs_le]
          have hx3 : x ^ 3 ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
          have hx2 : x ^ 2 ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
          have hx1 : x ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x - 1), sq_nonneg (x ^ 2 - 1)]
          constructor <;> nlinarith) u).continuousAt
  have h1 := integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => 4 * x ^ 2 - 6 * x)
    (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) k 0
  have hint_phi : IntegrableOn (fun u : ℝ => u ^ k * polyaKernelPhi u) (Set.Ioi 0) := by
    have hc := h1.1 (fun u => ((u ^ k * polyaKernelPhi u : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((continuous_pow k).mul hcont_phi)).aestronglyMeasurable
      (fun u hu => by
        have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
        rw [zero_mul, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) hpos.le),
          ← hphi_eq, abs_of_pos hpos])
    exact hc.re.congr (Eventually.of_forall fun u => Complex.ofReal_re _)
  have hint_phi' : IntegrableOn (fun u : ℝ => u ^ k * polyaKernelPhiDeriv u) (Set.Ioi 0) := by
    have h2 := (integrable_and_tendsto_pow_exp_polyaPolySeries
      (P := fun x => -8 * x ^ 3 + 30 * x ^ 2 - 15 * x) (C := 60) (d := 3) (by norm_num)
      (fun x hx => by
        have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
        have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
        rw [abs_le]; constructor <;> nlinarith) k 0).1
      (fun u => ((u ^ k * polyaKernelPhiDeriv u : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((continuous_pow k).mul hcont_phi')).aestronglyMeasurable
      (fun u hu => by
        rw [zero_mul, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _), ← hphi'_eq])
    exact h2.re.congr (Eventually.of_forall fun u => Complex.ofReal_re _)
  have htend_phi : Tendsto (fun u : ℝ => u ^ k * polyaKernelPhi u) atTop (𝓝 0) := by
    refine h1.2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u _ => ?_)
    rw [zero_mul, Real.exp_zero, mul_one, ← hphi_eq, abs_of_pos (polyaKernelPhi_pos_even_and_zero_derivs.2.1 u)]
  have hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ polyaThetaTailG u := fun u _ => tsum_nonneg fun _ => by positivity
  have hint_g : IntegrableOn (fun u : ℝ => u ^ (2 * k) * polyaThetaTailG u) (Set.Ioi 0) := by
    have hcont_g : Continuous polyaThetaTailG :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaThetaTailG u).continuousAt
    have h3 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
      (by norm_num) (fun _ _ => by norm_num) (2 * k) 0).1
      (fun u => ((u ^ (2 * k) * polyaThetaTailG u : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((continuous_pow (2 * k)).mul hcont_g)).aestronglyMeasurable
      (fun u hu => by
        rw [← congrFun polyaThetaTailG_eq_polySeries u, zero_mul, Real.exp_zero, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hu).le _) (hg_nn u hu)),
          abs_of_nonneg (hg_nn u hu)])
    exact h3.re.congr (Eventually.of_forall fun u => Complex.ofReal_re _)
  have hraw : xiRawAbsorberMoments k = 2 * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * polyaThetaTailG u := by
    unfold xiRawAbsorberMoments
    rw [setIntegral_Ioi_one_eq_exp2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [smul_eq_mul, parityThetaKernel_exp_sub_one_eq_g, Complex.ofReal_re, Real.log_exp, ← Real.exp_mul]
    have hpow : Real.exp (2 * u) * Real.exp (-(u / 2)) * Real.exp (2 * u * -(3 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show 2 * u + -(u / 2) + 2 * u * -(3 / 4 : ℝ) = 0 by ring, Real.exp_zero]
    rw [show (1 / 2 : ℝ) * (2 * u) = u by ring]
    calc 2 * Real.exp (2 * u) * (Real.exp (-(u / 2)) * polyaThetaTailG u * Real.exp (2 * u * -(3 / 4 : ℝ)) * u ^ (2 * k))
        = 2 * (u ^ (2 * k) * polyaThetaTailG u) * (Real.exp (2 * u) * Real.exp (-(u / 2)) * Real.exp (2 * u * -(3 / 4 : ℝ))) := by ring
      _ = 2 * (u ^ (2 * k) * polyaThetaTailG u) := by rw [hpow, mul_one]
  exact ⟨hint_phi, hint_phi', htend_phi, hint_g, hg_nn, hraw⟩

/-- **`GRH4a.2` (Exact `#122` ↔ Pólya Integral & Pólya–Jensen Power-Series Bridge):**
    For EVERY `z : ℂ`:
    1. `completedXiAbsorber (1/4 - z^2) = ∫_{u > 0} (polyaKernelPhi u : ℂ) * cosh (z * u) du`;
    2. `HasSum (fun n => (xiPolyaJensenGamma n : ℂ) / (n! : ℂ) * z^(2*n)) (completedXiAbsorber (1/4 - z^2))`! -/
theorem completedXiAbsorber_eq_polyaIntegral_and_gamma_series (z : ℂ) :
    completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ)) ∧
    HasSum (fun n : ℕ => (xiPolyaJensenGamma n : ℂ) / ((Nat.factorial n : ℕ) : ℂ) * z ^ (2 * n))
      (completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2)) := by
  have hnorm_exp_bd : ∀ (u : ℝ), 0 ≤ u →
      ‖Complex.exp (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) ∧ ‖Complex.exp (-(z * (u : ℂ)))‖ ≤ Real.exp (‖z‖ * u) :=
    fun u hu => ⟨
      by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu])),
      by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]))⟩
  have hnorm_cosh : ∀ (u : ℝ), 0 ≤ u → ‖Complex.cosh (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := fun u hu => by
    rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_add_le (Complex.exp (z * (u : ℂ))) (Complex.exp (-(z * (u : ℂ)))), (hnorm_exp_bd u hu).1, (hnorm_exp_bd u hu).2]
  have hnorm_sinh : ∀ (u : ℝ), 0 ≤ u → ‖Complex.sinh (z * (u : ℂ))‖ ≤ Real.exp (‖z‖ * u) := fun u hu => by
    rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_sub_le (Complex.exp (z * (u : ℂ))) (Complex.exp (-(z * (u : ℂ)))), (hnorm_exp_bd u hu).1, (hnorm_exp_bd u hu).2]
  -- Step 1: Change of variables `t = exp(2u)` on `#122`'s `completedXiAbsorber (1/4 - z^2)`
  set I_raw : ℂ := ∫ t in Set.Ioi (1 : ℝ),
    (parityThetaKernel 1 (fun _ => 1) .even0 t - 1) * ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
      absorberCoshKernel ((1 / 4 : ℂ) - z ^ 2) ((1 / 2 : ℂ) * (Real.log t : ℂ))
  have h_cov : (1 / 2 : ℂ) * I_raw =
      ∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
    dsimp only [I_raw]
    rw [setIntegral_Ioi_one_eq_exp2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Complex.real_smul, parityThetaKernel_exp_sub_one_eq_g,
      show ((1 / 4 : ℂ) - z ^ 2) = spectralAbsorberA z from rfl, absorberCoshKernel_eq_cosh, Real.log_exp]
    have hpow : ((Real.exp (2 * u) : ℝ) : ℂ) ^ (-(3 / 4 : ℂ)) = ((Real.exp (-(3 * u / 2)) : ℝ) : ℂ) := by
      rw [show (-(3 / 4 : ℂ)) = ((-(3 / 4 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    have hexp_real : (2 * Real.exp (2 * u)) * (Real.exp (-(u / 2)) * polyaThetaTailG u) * Real.exp (-(3 * u / 2)) =
        2 * polyaThetaTailG u := by
      have he : Real.exp (2 * u) * Real.exp (-(u / 2)) * Real.exp (-(3 * u / 2)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show 2 * u + -(u / 2) + -(3 * u / 2) = 0 by ring, Real.exp_zero]
      linear_combination (2 * polyaThetaTailG u) * he
    have hexp_comb : ((2 * Real.exp (2 * u) : ℝ) : ℂ) * ((Real.exp (-(u / 2)) * polyaThetaTailG u : ℝ) : ℂ) *
        ((Real.exp (-(3 * u / 2)) : ℝ) : ℂ) = (2 : ℂ) * (polyaThetaTailG u : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hexp_real]; push_cast; rfl
    rw [hpow, show z * ((1 / 2 : ℂ) * ((2 * u : ℝ) : ℂ)) = z * (u : ℂ) by push_cast; ring]
    linear_combination (1 / 2 : ℂ) * Complex.cosh (z * (u : ℂ)) * hexp_comb
  -- Step 2: Single-shot FTC integration by parts on `F(u) = g(u) z sinh(zu) - g'(u) cosh(zu)`
  have hcont_g : Continuous polyaThetaTailG :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaThetaTailG u).continuousAt
  have hcont_g'' : Continuous polyaThetaTailG'' := by
    refine continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_polyaPolySeries (P := fun x => (1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)
        (P' := fun x => -6 + 8 * x) (C₁ := 10) (C₂ := 60) (d₁ := 2) (d₂ := 3) (by norm_num) (by norm_num)
        (fun x => by
          refine (((hasDerivAt_const x (1 / 4 : ℝ)).sub ((hasDerivAt_id x).const_mul 6)).add
            ((hasDerivAt_pow 2 x).const_mul 4)).congr_deriv ?_; simp; ring)
        (fun x hx => by rw [abs_le]; constructor <;> nlinarith)
        (fun x hx => by
          have h1 : (1 / 2 : ℝ) * ((1 / 4 : ℝ) - 6 * x + 4 * x ^ 2) +
              2 * x * ((-6 + 8 * x) - ((1 / 4 : ℝ) - 6 * x + 4 * x ^ 2)) =
              (1 / 8 : ℝ) - (31 / 2 : ℝ) * x + 30 * x ^ 2 - 8 * x ^ 3 := by ring
          rw [h1, abs_le]
          have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
          have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
          constructor <;> nlinarith) u).continuousAt
  have hint_g : IntegrableOn (fun u : ℝ => (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))) (Set.Ioi 0) :=
    (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun _ => (1 : ℝ)) (C := 1) (d := 0)
      (by norm_num) (fun _ _ => by norm_num) 0 ‖z‖).1 _
      ((Complex.continuous_ofReal.comp hcont_g).mul
        (Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      (fun u hu => by
        rw [← congrFun polyaThetaTailG_eq_polySeries u, pow_zero, one_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_comm]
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
    have hsh_raw : HasDerivAt (fun t : ℝ => Complex.sinh (z * (t : ℂ))) (Complex.cosh (z * (u : ℂ)) * z) u := by
      have h_eq : (fun t : ℝ => Complex.sinh (z * (t : ℂ))) = fun t : ℝ => (Complex.exp (z * (t : ℂ)) - Complex.exp (-(z * (t : ℂ)))) / 2 := by ext t; rw [Complex.sinh]
      rw [h_eq]; refine ((hzu.cexp.sub hzu.neg.cexp).div_const 2).congr_deriv ?_; dsimp only [Pi.neg_apply]; rw [Complex.cosh]; ring
    have hch : HasDerivAt (fun t : ℝ => Complex.cosh (z * (t : ℂ))) (Complex.sinh (z * (u : ℂ)) * z) u := by
      have h_eq : (fun t : ℝ => Complex.cosh (z * (t : ℂ))) = fun t : ℝ => (Complex.exp (z * (t : ℂ)) + Complex.exp (-(z * (t : ℂ)))) / 2 := by ext t; rw [Complex.cosh]
      rw [h_eq]; refine ((hzu.cexp.add hzu.neg.cexp).div_const 2).congr_deriv ?_; dsimp only [Pi.neg_apply]; rw [Complex.sinh]; ring
    have hsh : HasDerivAt (fun t : ℝ => z * Complex.sinh (z * (t : ℂ))) (z ^ 2 * Complex.cosh (z * (u : ℂ))) u :=
      (hsh_raw.const_mul z).congr_deriv (by ring)
    refine ((hg1.mul hsh).sub (hg2.mul hch)).congr_deriv ?_; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht1 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun _ => (1 : ℝ)) (C := 1) (d := 0) (by norm_num) (fun _ _ => by norm_num) 0 ‖z‖).2.const_mul ‖z‖
    have ht2 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => (1 / 2 : ℝ) - 2 * x) (C := 2) (d := 1) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> linarith) 0 ‖z‖).2
    have hsum_t : Tendsto (fun u : ℝ => ‖z‖ * (Real.exp (‖z‖ * u) * |polyaThetaTailG u|) + Real.exp (‖z‖ * u) * |polyaThetaTailG' u|) atTop (𝓝 0) := by
      simpa [polyaThetaTailG_eq_polySeries, polyaThetaTailG'] using ht1.add ht2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => ?_) hsum_t
    dsimp only [F]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (hnorm_sinh u hu) (mul_nonneg (abs_nonneg (polyaThetaTailG u)) (norm_nonneg z)),
      mul_le_mul_of_nonneg_left (hnorm_cosh u hu) (abs_nonneg (polyaThetaTailG' u))]
  have hint_F' : IntegrableOn
      (fun u : ℝ => ((polyaThetaTailG u : ℂ) * z ^ 2 - (polyaThetaTailG'' u : ℂ)) * Complex.cosh (z * (u : ℂ)))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint_g.const_mul (z ^ 2)).sub hint_g'')
      (fun u _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_F' hF_tendsto
  have hF0 : F 0 = (1 / 2 : ℂ) := by
    dsimp only [F]
    rw [Complex.ofReal_zero, mul_zero, Complex.sinh_zero, mul_zero, mul_zero, zero_sub,
      Complex.cosh_zero, mul_one, polyaThetaTailG'_zero]
    push_cast; ring
  rw [hF0, zero_sub] at hftc
  have h_polya_eq : completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
    have hxi_g : completedXiAbsorber ((1 / 4 : ℂ) - z ^ 2) =
        (1 / 2 : ℂ) - ((1 / 4 : ℂ) - z ^ 2) * ∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ)) := by
      unfold completedXiAbsorber; change (1 / 2 : ℂ) - (1 / 2 : ℂ) * ((1 / 4 : ℂ) - z ^ 2) * I_raw = _
      rw [show (1 / 2 : ℂ) * ((1 / 4 : ℂ) - z ^ 2) * I_raw = ((1 / 4 : ℂ) - z ^ 2) * ((1 / 2 : ℂ) * I_raw) by ring, h_cov]
    have hsplit_int : (∫ u in Set.Ioi (0 : ℝ), ((polyaThetaTailG u : ℂ) * z ^ 2 - (polyaThetaTailG'' u : ℂ)) * Complex.cosh (z * (u : ℂ))) =
        z ^ 2 * (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))) -
          (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG'' u : ℂ) * Complex.cosh (z * (u : ℂ))) := by
      rw [← integral_const_mul, ← integral_sub (hint_g.const_mul (z ^ 2)) hint_g'']
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    have hphi_int : (∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ))) =
        (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG'' u : ℂ) * Complex.cosh (z * (u : ℂ))) -
          (1 / 4 : ℂ) * (∫ u in Set.Ioi (0 : ℝ), (polyaThetaTailG u : ℂ) * Complex.cosh (z * (u : ℂ))) := by
      rw [← integral_const_mul, ← integral_sub hint_g'' (hint_g.const_mul (1 / 4 : ℂ))]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [polyaKernelPhi_eq_g''_sub_quarter_g]; push_cast; ring
    rw [hsplit_int] at hftc; rw [hxi_g, hphi_int]; linear_combination hftc
  refine ⟨h_polya_eq, ?_⟩
  -- Step 3: Interchange `∫` and `∑'` via `hasSum_integral_of_dominated_convergence`
  rw [h_polya_eq]
  have hcont_phi : Continuous polyaKernelPhi :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_polyaKernelPhi u).continuousAt
  have hphi_eq_poly : polyaKernelPhi = polyaPolySeries (fun x => 4 * x ^ 2 - 6 * x) := by
    ext t; unfold polyaKernelPhi polyaTerm polyaPolySeries; rfl
  let term : ℕ → ℝ → ℂ := fun n u =>
    (polyaKernelPhi u : ℂ) * ((z * (u : ℂ)) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ))
  let bound : ℕ → ℝ → ℝ := fun n u =>
    polyaKernelPhi u * ((‖z‖ * u) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℝ))
  have hbound_sum : ∀ u : ℝ, HasSum (fun n : ℕ => bound n u) (polyaKernelPhi u * Real.cosh (‖z‖ * u)) := fun u =>
    (Real.hasSum_cosh (‖z‖ * u)).mul_left (polyaKernelPhi u)
  have hbound_int : IntegrableOn (fun u : ℝ => ∑' n : ℕ, bound n u) (Set.Ioi 0) := by
    have h1 := (integrable_and_tendsto_pow_exp_polyaPolySeries (P := fun x => 4 * x ^ 2 - 6 * x)
      (C := 10) (d := 2) (by norm_num) (fun x hx => by rw [abs_le]; constructor <;> nlinarith) 0 ‖z‖).1
      (fun u => ((polyaKernelPhi u * Real.cosh (‖z‖ * u) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (hcont_phi.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (fun u hu => by
        have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
        have hcosh_le : Real.cosh (‖z‖ * u) ≤ Real.exp (‖z‖ * u) := by
          rw [Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (show -(‖z‖ * u) ≤ ‖z‖ * u by nlinarith [norm_nonneg z, (Set.mem_Ioi.mp hu).le])]
        rw [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hpos (Real.cosh_pos _)),
          ← hphi_eq_poly, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hcosh_le hpos.le)
    refine (h1.re.congr (Eventually.of_forall fun u => Complex.ofReal_re _)).congr (Eventually.of_forall fun u => ?_)
    exact (hbound_sum u).tsum_eq.symm
  have hhs_int : HasSum (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), term n u)
      (∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) * Complex.cosh (z * (u : ℂ))) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun n => ((Complex.continuous_ofReal.comp hcont_phi).mul
        (((continuous_const.mul Complex.continuous_ofReal).pow (2 * n)).div_const _)).aestronglyMeasurable)
      (fun n => ?_)
      (Eventually.of_forall fun u => (hbound_sum u).summable)
      hbound_int
      (Eventually.of_forall fun u => (Complex.hasSum_cosh (z * (u : ℂ))).mul_left (polyaKernelPhi u : ℂ))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpos := polyaKernelPhi_pos_even_and_zero_derivs.2.1 u
    have hu_nn : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    dsimp only [term, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, norm_div, norm_pow,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_nn, Complex.norm_natCast]
  refine hhs_int.congr_fun fun n => ?_
  dsimp only [term]
  have hfac_n : ((Nat.factorial n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_2n : ((Nat.factorial (2 * n) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  unfold xiPolyaJensenGamma xiPolyaMoments
  have hofR : ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * polyaKernelPhi u : ℝ) : ℂ) =
      ∫ u in Set.Ioi (0 : ℝ), ((u ^ (2 * n) * polyaKernelPhi u : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm (polyaKernelPhi_integrable_and_tendsto (2 * n)).1).symm
  have hint_c : (∫ u in Set.Ioi (0 : ℝ), (polyaKernelPhi u : ℂ) *
      ((z * (u : ℂ)) ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ))) =
      (z ^ (2 * n) / ((Nat.factorial (2 * n) : ℕ) : ℂ)) *
        ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * polyaKernelPhi u : ℝ) : ℂ) := by
    rw [hofR, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [mul_pow]; push_cast; ring
  rw [hint_c]
  push_cast
  field_simp [hfac_n, hfac_2n]

end

#print axioms polyaKernelPhi_pos_even_and_zero_derivs
#print axioms polyaKernelPhi_integrable_and_tendsto
#print axioms completedXiAbsorber_eq_polyaIntegral_and_gamma_series

end ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
