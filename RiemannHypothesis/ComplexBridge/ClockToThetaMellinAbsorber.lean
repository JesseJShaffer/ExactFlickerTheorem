module

public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HardyZ

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

@[expose] public section

open Complex MeasureTheory Filter Set Topology

/-! ## 1. Parity Selector, Spectral Absorber `A = s(1-s)`, `K_cosh`, OFM Wave & Completed Absorbers -/

/-- Character parity selector (`ε = 0` even `χ(-1) = +1`, `ε = 1` odd `χ(-1) = -1`). -/
inductive CharParity where
  | even0
  | odd1
  deriving DecidableEq, Repr

/-- Spectral absorber variable `A(z) = 1/4 - z^2 = s(1 - s)` under `s = 1/2 + z`. -/
noncomputable def spectralAbsorberA (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) - z ^ 2

/-- Branch-cut-free entire `cosh` absorber kernel `K_cosh(A, u) = ∑_{k ≥ 0} (1/4 - A)^k u^{2k} / (2k)!`. -/
noncomputable def absorberCoshKernel (A u : ℂ) : ℂ :=
  ∑' k : ℕ, ((1 / 4 : ℂ) - A) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ)

/-- OFM signed theta wave `W_χ(t, θ) = ∑_{n ∈ ℤ} χ(n) exp(-π n^2 t / q + i n θ)`. -/
noncomputable def ofmSignedThetaWave (q : ℕ) (χ : ℤ → ℤ) (t : ℝ) (θ : ℂ) : ℂ :=
  ∑' n : ℤ, (χ n : ℂ) *
    Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)

/-- Parity-indexed theta kernel `Θ_{χ,ε}(t) = ∑_{n ∈ ℤ} χ(n) n^ε exp(-π n^2 t / q)`. -/
noncomputable def parityThetaKernel (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (t : ℝ) : ℂ :=
  match ε with
  | .even0 => ∑' n : ℤ, (χ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))
  | .odd1  => ∑' n : ℤ, (χ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))

/-- **Pole-Cleared Completed Riemann Xi Absorber (`RH-GUARD-03` Verified Exact Formula):**
    `ξ(1/2 + z) = 1/2 - (1/2) A ∫_{t > 1} (Θ(t) - 1) t^{-3/4} K_cosh(A, (1/2) log t) dt`. -/
noncomputable def completedXiAbsorber (A : ℂ) : ℂ :=
  (1 / 2 : ℂ) -
    (1 / 2 : ℂ) * A *
      ∫ t in Set.Ioi (1 : ℝ),
        (parityThetaKernel 1 (fun _ => 1) .even0 t - 1) *
          ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
          absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))

/-- Pole-free completed character absorber `Λ(1/2 + z, χ)` (`q ≥ 3`, real primitive `χ`, root number `+1`). -/
noncomputable def completedCharAbsorber (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (A : ℂ) : ℂ :=
  let expPow : ℂ := match ε with | .even0 => -(3 / 4 : ℂ) | .odd1 => -(1 / 4 : ℂ)
  ∫ t in Set.Ioi (1 : ℝ),
    parityThetaKernel q χ ε t *
      ((t : ℂ) ^ expPow) *
      absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))

/-! ## 2. Basic Spectral Identities & Private Gaussian / `K_cosh` / Mellin Helpers -/

/-- **Spectral Absorber Geometry (`A = s(1 - s)`):** -/
theorem spectralAbsorberA_critical_line_and_siegel_window (s : ℂ) (t σ : ℝ) :
    spectralAbsorberA (s - (1 / 2 : ℂ)) = s * (1 - s) ∧
    spectralAbsorberA ((t : ℂ) * Complex.I) = (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ) ∧
    ((1 / 2 : ℝ) < σ → σ < 1 →
      spectralAbsorberA ((σ - 1 / 2 : ℝ) : ℂ) = ((σ * (1 - σ) : ℝ) : ℂ) ∧
      0 < σ * (1 - σ) ∧ σ * (1 - σ) < 1 / 4) := by
  unfold spectralAbsorberA
  refine ⟨by ring, ?_, fun hlo hhi => ⟨by push_cast; ring, by nlinarith, by nlinarith⟩⟩
  push_cast; rw [mul_pow, Complex.I_sq]; ring

/-- **Exact `cosh` Kernel Identity (Branch-Cut Elimination):** -/
theorem absorberCoshKernel_eq_cosh (z u : ℂ) :
    absorberCoshKernel (spectralAbsorberA z) u = Complex.cosh (z * u) := by
  rw [Complex.cosh_eq_tsum]
  unfold absorberCoshKernel spectralAbsorberA
  refine tsum_congr fun k => ?_
  rw [show (1 / 4 : ℂ) - ((1 / 4 : ℂ) - z ^ 2) = z ^ 2 by ring, mul_pow, pow_mul z 2 k]

/-- **Mathlib `jacobiTheta` Bridge (`v4.36.0` Exact Identity):** -/
theorem parityThetaKernel_principal_eq_jacobiTheta {t : ℝ} (_ht : 0 < t) :
    parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (Complex.I * (t : ℂ)) := by
  unfold parityThetaKernel jacobiTheta
  refine tsum_congr fun n => ?_
  simp only [Int.cast_one, one_mul, Nat.cast_one, div_one]
  congr 1
  calc -((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ))
      = (Real.pi : ℂ) * (Complex.I * Complex.I) * (n : ℂ) ^ 2 * (t : ℂ) := by
        rw [Complex.I_mul_I]; ring
    _ = (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * (t : ℂ)) := by ring

private theorem theta_exp_re (q : ℕ) (t : ℝ) (n : ℤ) :
    (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))).re =
      -(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 := by
  have hcast : (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) =
      ((-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

private theorem summable_nat_mul_exp_neg_sq {a b : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-a * (n : ℝ) ^ 2 + b * (n : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|b| + 2) / a)
  have hgeo : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have htail : Summable (fun n : ℕ =>
      (((n + N₀ : ℕ) : ℝ) + 1) * Real.exp (-a * ((n + N₀ : ℕ) : ℝ) ^ 2 + b * ((n + N₀ : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hgeo.mul_left (Real.exp 1))
    set m : ℝ := ((n + N₀ : ℕ) : ℝ)
    have hm_ge : (N₀ : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
    have ham : |b| + 2 ≤ a * m := by have := (div_lt_iff₀ ha).mp hN₀; nlinarith
    have hbm : b * m ≤ |b| * m := mul_le_mul_of_nonneg_right (le_abs_self b) (Nat.cast_nonneg _)
    have hexp_le : -a * m ^ 2 + b * m ≤ -(2 * m) := by nlinarith [Nat.cast_nonneg (α := ℝ) (n + N₀)]
    have hm1_le : m + 1 ≤ Real.exp (m + 1) := by linarith [Real.add_one_le_exp (m + 1)]
    refine (mul_le_mul hm1_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    have h2 : m + 1 + -(2 * m) ≤ 1 + -(n : ℝ) := by
      have : (n : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
      linarith
    calc Real.exp (m + 1 + -(2 * m))
        ≤ Real.exp (1 + -(n : ℝ)) := Real.exp_le_exp.mpr h2
      _ = Real.exp 1 * Real.exp (-(n : ℝ)) := Real.exp_add _ _
      _ = Real.exp 1 * (Real.exp (-1)) ^ n := by congr 1; rw [← Real.exp_natCast_mul]; congr 1; ring
  exact (summable_nat_add_iff N₀).mp htail

private theorem summable_int_mul_exp_neg_sq {a b : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => ((|((n : ℝ))| + 1) * Real.exp (-a * (n : ℝ) ^ 2 + b * |((n : ℝ))|))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat := summable_nat_mul_exp_neg_sq (a := a) (b := b) ha
  exact ⟨hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
    hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩

private theorem norm_exp_theta_term {q : ℕ} {t : ℝ} {n : ℤ} {θ : ℂ} :
    ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)‖ ≤
      Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + ‖θ‖ * |(n : ℝ)|) := by
  rw [Complex.norm_exp, Complex.add_re, theta_exp_re]
  refine Real.exp_le_exp.mpr ?_
  have hre2 : (Complex.I * (n : ℂ) * θ).re ≤ ‖θ‖ * |(n : ℝ)| := by
    calc (Complex.I * (n : ℂ) * θ).re ≤ ‖Complex.I * (n : ℂ) * θ‖ := Complex.re_le_norm _
      _ = ‖θ‖ * |(n : ℝ)| := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_comm]
  linarith

private theorem summable_absorber_series (R u : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => R ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
  refine (Real.hasSum_cosh (Real.sqrt R * u)).summable.congr fun k => ?_
  rw [mul_pow, pow_mul (Real.sqrt R) 2 k, Real.sq_sqrt hR]

private theorem norm_absorberCoshKernel_le (A u : ℂ) :
    ‖absorberCoshKernel A u‖ ≤ Real.cosh (Real.sqrt ‖(1 / 4 : ℂ) - A‖ * ‖u‖) := by
  have hsum := Real.hasSum_cosh (Real.sqrt ‖(1 / 4 : ℂ) - A‖ * ‖u‖)
  have hle : ∀ k : ℕ,
      ‖((1 / 4 : ℂ) - A) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ)‖ ≤
        (Real.sqrt ‖(1 / 4 : ℂ) - A‖ * ‖u‖) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) := fun k => by
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      mul_pow, pow_mul (Real.sqrt _) 2 k, Real.sq_sqrt (norm_nonneg _)]
  exact (norm_tsum_le_tsum_norm (hsum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans
    (hsum.tsum_eq ▸ Summable.tsum_le_tsum hle
      (hsum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hsum.summable)

private theorem absorber_deriv_term_le (R u : ℝ) (hR : 0 < R) (hu : 0 ≤ u) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * R ^ k * u ^ (2 * (k + 1)) / ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) ≤
      u ^ 2 * (R ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
  have hfac : ((k + 1 : ℕ) : ℝ) * ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
      ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) := by
    have hnat : (k + 1) * Nat.factorial (2 * k) ≤ Nat.factorial (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      exact (Nat.mul_le_mul_right _ (by linarith)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfac0_pos : (0 : ℝ) < ((Nat.factorial (2 * k) : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [show u ^ (2 * (k + 1)) = u ^ 2 * u ^ (2 * k) by rw [← pow_add]; congr 1; ring, div_le_iff₀ hfac_pos]
  rw [show u ^ 2 * (R ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) *
      ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) =
      R ^ k * (u ^ 2 * u ^ (2 * k)) *
        (((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) by
    field_simp [hfac0_pos.ne']]
  calc ((k + 1 : ℕ) : ℝ) * R ^ k * (u ^ 2 * u ^ (2 * k))
      = R ^ k * (u ^ 2 * u ^ (2 * k)) * ((k + 1 : ℕ) : ℝ) := by ring
    _ ≤ R ^ k * (u ^ 2 * u ^ (2 * k)) *
          (((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hfac0_pos).mpr hfac) (by positivity)

private theorem summable_absorber_deriv_bound (R u : ℝ) (hR : 0 < R) (hu : 0 ≤ u) :
    Summable (fun k : ℕ => (k : ℝ) * R ^ (k - 1) * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_absorber_series R u hR.le).mul_left (u ^ 2))
  rw [Nat.add_sub_cancel]
  exact absorber_deriv_term_le R u hR hu k

private noncomputable def absorberCoshKernelDeriv (A u : ℂ) : ℂ :=
  ∑' k : ℕ,
    -(((k : ℂ) * ((1 / 4 : ℂ) - A) ^ (k - 1) * u ^ (2 * k)) / ((Nat.factorial (2 * k) : ℕ) : ℂ))

private theorem hasDerivAt_absorberCoshKernel (A₀ u : ℂ) :
    HasDerivAt (fun A : ℂ => absorberCoshKernel A u) (absorberCoshKernelDeriv A₀ u) A₀ := by
  let R : ℝ := ‖(1 / 4 : ℂ) - A₀‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let bound : ℕ → ℝ := fun k =>
    (k : ℝ) * R ^ (k - 1) * ‖u‖ ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)
  have hterm_deriv : ∀ (k : ℕ) (A : ℂ),
      HasDerivAt (fun z : ℂ => ((1 / 4 : ℂ) - z) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ))
        (-(((k : ℂ) * ((1 / 4 : ℂ) - A) ^ (k - 1) * u ^ (2 * k)) / ((Nat.factorial (2 * k) : ℕ) : ℂ))) A := by
    intro k A
    have h1 : HasDerivAt (fun z : ℂ => (1 / 4 : ℂ) - z) (-1 : ℂ) A := by
      simpa using (hasDerivAt_id A).const_sub (1 / 4 : ℂ)
    convert ((h1.pow k).mul_const (u ^ (2 * k))).div_const ((Nat.factorial (2 * k) : ℕ) : ℂ) using 1
    ring
  have hterm_bound : ∀ (k : ℕ) (A : ℂ), A ∈ Metric.ball A₀ 1 →
      ‖-(((k : ℂ) * ((1 / 4 : ℂ) - A) ^ (k - 1) * u ^ (2 * k)) / ((Nat.factorial (2 * k) : ℕ) : ℂ))‖ ≤
        bound k := by
    intro k A hA
    have hdist : ‖(1 / 4 : ℂ) - A‖ ≤ R := by
      have hd : ‖A - A₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hA
      rw [show (1 / 4 : ℂ) - A = ((1 / 4 : ℂ) - A₀) - (A - A₀) by ring]
      exact (norm_sub_le _ _).trans (by dsimp only [R]; linarith)
    dsimp only [bound]
    rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow, norm_pow]
    gcongr
  have hsum0 : Summable (fun k : ℕ => ((1 / 4 : ℂ) - A₀) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ)) :=
    Summable.of_norm ((summable_absorber_series ‖(1 / 4 : ℂ) - A₀‖ ‖u‖ (norm_nonneg _)).congr fun k => by
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast])
  exact hasDerivAt_tsum_of_isPreconnected (summable_absorber_deriv_bound R ‖u‖ hR_pos (norm_nonneg u))
    Metric.isOpen_ball (convex_ball A₀ 1).isPreconnected (fun k A _ => hterm_deriv k A) hterm_bound
    (Metric.mem_ball_self zero_lt_one) hsum0 (Metric.mem_ball_self zero_lt_one)

private theorem norm_absorberCoshKernelDeriv_le (A u : ℂ) :
    ‖absorberCoshKernelDeriv A u‖ ≤
      ‖u‖ ^ 2 * Real.cosh (Real.sqrt (‖(1 / 4 : ℂ) - A‖ + 1) * ‖u‖) := by
  let R : ℝ := ‖(1 / 4 : ℂ) - A‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hA_le : ‖(1 / 4 : ℂ) - A‖ ≤ R := by dsimp only [R]; linarith
  have hmaj := (Real.hasSum_cosh (Real.sqrt R * ‖u‖)).mul_left (‖u‖ ^ 2)
  have hle : ∀ k : ℕ,
      ‖-((((k + 1 : ℕ) : ℂ) * ((1 / 4 : ℂ) - A) ^ k * u ^ (2 * (k + 1))) /
        ((Nat.factorial (2 * (k + 1)) : ℕ) : ℂ))‖ ≤
        ‖u‖ ^ 2 * ((Real.sqrt R * ‖u‖) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := fun k => by
    rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow, norm_pow, mul_pow, pow_mul (Real.sqrt R) 2 k, Real.sq_sqrt hR_pos.le]
    exact (show ((k + 1 : ℕ) : ℝ) * ‖(1 / 4 : ℂ) - A‖ ^ k * ‖u‖ ^ (2 * (k + 1)) /
        ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * R ^ k * ‖u‖ ^ (2 * (k + 1)) / ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ) by gcongr).trans
      (absorber_deriv_term_le R ‖u‖ hR_pos (norm_nonneg u) k)
  have hsum_d : Summable (fun k : ℕ =>
      -(((k : ℂ) * ((1 / 4 : ℂ) - A) ^ (k - 1) * u ^ (2 * k)) / ((Nat.factorial (2 * k) : ℕ) : ℂ))) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.add_sub_cancel] using Summable.of_norm_bounded hmaj.summable hle)
  have hshift : absorberCoshKernelDeriv A u =
      ∑' k : ℕ, -((((k + 1 : ℕ) : ℂ) * ((1 / 4 : ℂ) - A) ^ k * u ^ (2 * (k + 1))) /
        ((Nat.factorial (2 * (k + 1)) : ℕ) : ℂ)) := by
    unfold absorberCoshKernelDeriv; rw [hsum_d.tsum_eq_zero_add]; simp
  rw [hshift]
  exact (norm_tsum_le_tsum_norm (hmaj.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans
    (hmaj.tsum_eq ▸ Summable.tsum_le_tsum hle
      (hmaj.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hmaj.summable)

private theorem cosh_sqrt_half_log_le {r R t : ℝ} (ht : 1 < t) (hrR : r ≤ R) :
    Real.cosh (Real.sqrt r * ((1 / 2 : ℝ) * Real.log t)) ≤ t ^ (Real.sqrt R / 2) := by
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have harg_le : Real.sqrt r * ((1 / 2 : ℝ) * Real.log t) ≤ (Real.sqrt R / 2) * Real.log t := by
    have := Real.sqrt_le_sqrt hrR; nlinarith
  have hc1 : Real.cosh (Real.sqrt r * ((1 / 2 : ℝ) * Real.log t)) ≤
      Real.exp (Real.sqrt r * ((1 / 2 : ℝ) * Real.log t)) := by
    rw [Real.cosh_eq]
    have : Real.exp (-(Real.sqrt r * ((1 / 2 : ℝ) * Real.log t))) ≤
        Real.exp (Real.sqrt r * ((1 / 2 : ℝ) * Real.log t)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg r])
    linarith
  exact (hc1.trans (Real.exp_le_exp.mpr harg_le)).trans (by rw [Real.rpow_def_of_pos ht_pos, mul_comm])

private theorem integrableOn_exp_neg_mul_rpow_Ioi {c α : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t) * t ^ α) (Set.Ioi 1) := by
  have hbig : (fun t : ℝ => Real.exp (-c * t) * t ^ α) =O[atTop] (fun t : ℝ => Real.exp (-(c / 2) * t)) := by
    obtain ⟨M, hM⟩ := (isLittleO_exp_neg_mul_rpow_atTop (show 0 < c / 2 by linarith) (-α)).isBigO.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨M, ?_⟩
    filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(c / 2) * t) ≤ M * t ^ (-α) := by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using ht
    have h2 : Real.exp (-(c / 2) * t) * t ^ α ≤ M := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ht0 α).le
      rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one] at hm; exact hm
    calc Real.exp (-c * t) * t ^ α
        = (Real.exp (-(c / 2) * t) * t ^ α) * Real.exp (-(c / 2) * t) := by
            rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ M * Real.exp (-(c / 2) * t) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(c / 2) * t)) (Set.Ioi 1) :=
    integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 1
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * t) * t ^ α) (Set.Ioi 1) :=
    (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [Set.mem_Ioi.mp ht])))
  obtain ⟨M, hM⟩ := hbig.bound
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hM
  let T' : ℝ := max 1 T
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left 1 T)).symm]
  refine IntegrableOn.union ?_ ?_
  · exact ((ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (show id t ≠ 0 by dsimp only [id]; linarith [ht.1]))).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · refine (hint_exp.mono_set (Set.Ioi_subset_Ioi (le_max_left 1 T)) |>.const_mul M).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi (le_max_left 1 T))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hT t ((le_max_right 1 T).trans (le_of_lt ht))

/-- Reusable differentiability engine for Mellin-absorber integrals with exponentially decaying kernels. -/
private theorem differentiable_absorber_integral {K : ℝ → ℂ} {c M_K : ℝ} {expPow : ℂ}
    (hc : 0 < c) (hMK : 0 ≤ M_K)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (Set.Ioi (1 : ℝ))))
    (hK_decay : ∀ t ∈ Set.Ioi (1 : ℝ), ‖K t‖ ≤ M_K * Real.exp (-c * t)) :
    Differentiable ℂ (fun A : ℂ =>
      ∫ t in Set.Ioi (1 : ℝ), K t * ((t : ℂ) ^ expPow) * absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))) := by
  intro A₀
  let R : ℝ := ‖(1 / 4 : ℂ) - A₀‖ + 2
  let α : ℝ := expPow.re + Real.sqrt R / 2 + 2
  let bound : ℝ → ℝ := fun t => M_K * (Real.exp (-c * t) * t ^ α)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_exp_neg_mul_rpow_Ioi (c := c) (α := α) hc).const_mul M_K
  have hcont_pow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ expPow) (Set.Ioi (1 : ℝ)) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      Complex.continuousAt_ofReal_cpow_const t expPow (Or.inr (ne_of_gt (by linarith [Set.mem_Ioi.mp ht])))
  have hF_meas : ∀ A : ℂ, AEStronglyMeasurable
      (fun t : ℝ => K t * ((t : ℂ) ^ expPow) * absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := fun A => by
    have hcont2 : ContinuousOn (fun t : ℝ => absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))) (Set.Ioi (1 : ℝ)) := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((1 / 4 : ℂ) - A) (by norm_num : 0 < 2)
      have hA_eq : spectralAbsorberA z = A := by unfold spectralAbsorberA; rw [hz]; ring
      rw [show (fun t : ℝ => absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))) =
          (fun t : ℝ => Complex.cosh (z * ((1 / 2 : ℂ) * (Real.log t : ℂ)))) by
        ext t; rw [← hA_eq, absorberCoshKernel_eq_cosh]]
      refine Complex.continuous_cosh.continuousOn.comp
        (ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [Set.mem_Ioi.mp ht])))))
        (Set.mapsTo_univ _ _)
    exact (hK_meas.mul (hcont_pow.aestronglyMeasurable measurableSet_Ioi)).mul
      (hcont2.aestronglyMeasurable measurableSet_Ioi)
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => K t * ((t : ℂ) ^ expPow) * absorberCoshKernelDeriv A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont2 : ContinuousOn (fun t : ℝ => absorberCoshKernelDeriv A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ)))
        (Set.Ioi (1 : ℝ)) := by
      refine continuousOn_of_forall_continuousAt fun t₀ ht₀ => ?_
      have ht0_gt : 1 < t₀ := Set.mem_Ioi.mp ht₀
      let U : Set ℝ := Set.Ioo ((1 + t₀) / 2) (t₀ + 1)
      let L_u : ℝ := (1 / 2 : ℝ) * Real.log (t₀ + 1)
      let R0 : ℝ := ‖(1 / 4 : ℂ) - A₀‖ + 1
      have hcont_on : ContinuousOn (fun t : ℝ => absorberCoshKernelDeriv A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ))) U := by
        unfold absorberCoshKernelDeriv
        refine continuousOn_tsum (u := fun k : ℕ =>
            (k : ℝ) * R0 ^ (k - 1) * L_u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ))
          (fun k => ContinuousOn.neg (ContinuousOn.div_const (ContinuousOn.mul continuousOn_const
            (ContinuousOn.pow (ContinuousOn.mul continuousOn_const (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])))) _)) _))
          (summable_absorber_deriv_bound R0 L_u (by dsimp only [R0]; positivity)
            (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
          fun k t ht => ?_
        rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
          norm_pow, norm_pow]
        have hA_le : ‖(1 / 4 : ℂ) - A₀‖ ≤ R0 := by dsimp only [R0]; linarith
        have hu_le : ‖(1 / 2 : ℂ) * (Real.log t : ℂ)‖ ≤ L_u := by
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [ht.1]))]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [ht.1]) ht.2.le) (by norm_num)
        gcongr
      exact hcont_on.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    exact (hK_meas.mul (hcont_pow.aestronglyMeasurable measurableSet_Ioi)).mul
      (hcont2.aestronglyMeasurable measurableSet_Ioi)
  have hF0_int : Integrable
      (fun t : ℝ => K t * ((t : ℂ) ^ expPow) * absorberCoshKernel A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine hbound_int.mono' (hF_meas A₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht_pos : 0 < t := by linarith
    have hnorm_u : ‖(1 / 2 : ℂ) * (Real.log t : ℂ)‖ = (1 / 2 : ℝ) * Real.log t := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have h2 : ‖absorberCoshKernel A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ))‖ ≤ t ^ (Real.sqrt R / 2) := by
      have h2a := norm_absorberCoshKernel_le A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ))
      rw [hnorm_u] at h2a
      exact h2a.trans (cosh_sqrt_half_log_le ht1 (by dsimp only [R]; linarith))
    have ht_pow_le : t ^ expPow.re * t ^ (Real.sqrt R / 2) ≤ t ^ α := by
      rw [← Real.rpow_add ht_pos]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le (by dsimp only [α]; linarith)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    calc ‖K t‖ * t ^ expPow.re * ‖absorberCoshKernel A₀ ((1 / 2 : ℂ) * (Real.log t : ℂ))‖
        ≤ (M_K * Real.exp (-c * t)) * t ^ expPow.re * t ^ (Real.sqrt R / 2) := by
          have h1 := hK_decay t ht; gcongr
      _ = M_K * (Real.exp (-c * t) * (t ^ expPow.re * t ^ (Real.sqrt R / 2))) := by ring
      _ ≤ bound t := by dsimp only [bound]; gcongr
  have hF'_bound : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), ∀ A ∈ Metric.ball A₀ 1,
      ‖K t * ((t : ℂ) ^ expPow) * absorberCoshKernelDeriv A ((1 / 2 : ℂ) * (Real.log t : ℂ))‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht A hA
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht_pos : 0 < t := by linarith
    have hnorm_u : ‖(1 / 2 : ℂ) * (Real.log t : ℂ)‖ = (1 / 2 : ℝ) * Real.log t := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have hA_le : ‖(1 / 4 : ℂ) - A‖ + 1 ≤ R := by
      have hd : ‖A - A₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hA
      rw [show (1 / 4 : ℂ) - A = ((1 / 4 : ℂ) - A₀) - (A - A₀) by ring]
      have hns := norm_sub_le ((1 / 4 : ℂ) - A₀) (A - A₀)
      dsimp only [R]; linarith
    have hlog_le : ((1 / 2 : ℝ) * Real.log t) ^ 2 ≤ t ^ (2 : ℝ) := by
      have h1 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      simpa using (show ((1 / 2 : ℝ) * Real.log t) ^ 2 ≤ t ^ 2 by nlinarith)
    have hderiv_le : ‖absorberCoshKernelDeriv A ((1 / 2 : ℂ) * (Real.log t : ℂ))‖ ≤ t ^ (Real.sqrt R / 2 + 2) := by
      have h1 := norm_absorberCoshKernelDeriv_le A ((1 / 2 : ℂ) * (Real.log t : ℂ))
      rw [hnorm_u] at h1
      refine h1.trans ?_
      calc ((1 / 2 : ℝ) * Real.log t) ^ 2 *
              Real.cosh (Real.sqrt (‖(1 / 4 : ℂ) - A‖ + 1) * ((1 / 2 : ℝ) * Real.log t))
          ≤ t ^ (2 : ℝ) * t ^ (Real.sqrt R / 2) :=
            mul_le_mul hlog_le (cosh_sqrt_half_log_le ht1 hA_le) (Real.cosh_pos _).le (by positivity)
        _ = t ^ (Real.sqrt R / 2 + 2) := by rw [← Real.rpow_add ht_pos, add_comm]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    calc ‖K t‖ * t ^ expPow.re * ‖absorberCoshKernelDeriv A ((1 / 2 : ℂ) * (Real.log t : ℂ))‖
        ≤ (M_K * Real.exp (-c * t)) * t ^ expPow.re * t ^ (Real.sqrt R / 2 + 2) := by
          have h1 := hK_decay t ht; gcongr
      _ = M_K * (Real.exp (-c * t) * (t ^ expPow.re * t ^ (Real.sqrt R / 2 + 2))) := by ring
      _ = bound t := by dsimp only [bound, α]; rw [← Real.rpow_add ht_pos]; ring_nf
  have hdiff : ∀ᵐ t ∂volume.restrict (Set.Ioi (1 : ℝ)), ∀ A ∈ Metric.ball A₀ 1,
      HasDerivAt (fun z : ℂ => K t * ((t : ℂ) ^ expPow) * absorberCoshKernel z ((1 / 2 : ℂ) * (Real.log t : ℂ)))
        (K t * ((t : ℂ) ^ expPow) * absorberCoshKernelDeriv A ((1 / 2 : ℂ) * (Real.log t : ℂ))) A :=
    Filter.Eventually.of_forall fun t A _ =>
      (hasDerivAt_absorberCoshKernel A ((1 / 2 : ℂ) * (Real.log t : ℂ))).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds A₀ zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF0_int hF'_meas hF'_bound hbound_int hdiff).2.differentiableAt

private noncomputable def parityThetaTerm (q : ℕ) (χ : ℤ → ℤ) (ε : CharParity) (t : ℝ) (n : ℤ) : ℂ :=
  match ε with
  | .even0 => (χ n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))
  | .odd1  => (χ n : ℂ) * (n : ℂ) * Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))

private theorem norm_parityThetaTerm_le {q : ℕ} {χ : ℤ → ℤ} {ε : CharParity} {C : ℝ}
    (hC : ∀ n : ℤ, |(χ n : ℝ)| ≤ C) (hC_nn : 0 ≤ C) (t : ℝ) (n : ℤ) :
    ‖parityThetaTerm q χ ε t n‖ ≤
      C * (|(n : ℝ)| + 1) * Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2) := by
  have he_nn := (Real.exp_pos (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2)).le
  cases ε
  · dsimp only [parityThetaTerm]
    rw [norm_mul, Complex.norm_intCast, Complex.norm_exp, theta_exp_re]
    exact (mul_le_mul_of_nonneg_right (hC n) he_nn).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_nn (by linarith [abs_nonneg (n : ℝ)])) he_nn)
  · dsimp only [parityThetaTerm]
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_exp, theta_exp_re]
    have h1 : |(χ n : ℝ)| * |(n : ℝ)| ≤ C * (|(n : ℝ)| + 1) :=
      (mul_le_mul_of_nonneg_right (hC n) (abs_nonneg (n : ℝ))).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
    exact mul_le_mul_of_nonneg_right h1 he_nn

/-! ## 3. OFM Wave Identities, Global Entirety & Mathlib `completedRiemannZeta₀` Bridge -/

/-- **Pillar G Part 1 — Pure-Sine Collapse of `ofmSignedThetaWave` Under Odd Weights (`h_odd + h_bdd`):** -/
theorem ofmWave_odd_eq_pure_sine
    {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t) (θ : ℂ)
    (h_odd : ∀ n : ℤ, χ (-n) = -χ n)
    (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    ofmSignedThetaWave q χ t θ =
      2 * Complex.I * ∑' n : ℕ, (χ ((n + 1 : ℕ) : ℤ) : ℂ) *
        Complex.sin (((n + 1 : ℕ) : ℂ) * θ) *
        Complex.exp (-((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 * (t : ℂ) / (q : ℂ))) := by
  obtain ⟨C, hC⟩ := h_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have ha : 0 < Real.pi * t / (q : ℝ) := div_pos (mul_pos Real.pi_pos ht) (by exact_mod_cast hq)
  let f : ℤ → ℂ := fun n => (χ n : ℂ) *
    Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_int_mul_exp_neg_sq (a := Real.pi * t / (q : ℝ)) (b := ‖θ‖) ha).mul_left C) fun n => ?_
    dsimp only [f]; rw [norm_mul, Complex.norm_intCast]
    have hnn := (Real.exp_pos (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + ‖θ‖ * |(n : ℝ)|)).le
    exact (mul_le_mul (hC n) (norm_exp_theta_term (q := q) (t := t) (n := n) (θ := θ))
      (norm_nonneg _) hC_nn).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnn (by linarith [abs_nonneg (n : ℝ)])) hC_nn)
  have hf0 : f 0 = 0 := by
    have h0 := h_odd 0; simp at h0; simp [f, show χ 0 = 0 by linarith]
  have hsplit := hf_sum.hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hsplit
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, hf0, add_zero, sub_zero] at hsplit
  unfold ofmSignedThetaWave
  rw [← hsplit.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only [f]
  have hodd_n := h_odd ((n + 1 : ℕ) : ℤ)
  rw [hodd_n, Int.cast_neg, Int.cast_neg, Int.cast_natCast, neg_sq, Complex.exp_add, Complex.exp_add, Complex.sin]
  push_cast
  rw [show Complex.I * -(((n : ℂ) + 1)) * θ = -(((n : ℂ) + 1) * θ * Complex.I) by ring,
      show Complex.I * ((n : ℂ) + 1) * θ = ((n : ℂ) + 1) * θ * Complex.I by ring]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Pillar G Part 2 — OFM Sine-to-Odd-Theta Derivative Law (Holds for ANY Bounded `χ`, `h_bdd` Alone):** -/
theorem odd_theta_eq_neg_I_deriv_ofmWave
    {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} {t : ℝ} (ht : 0 < t)
    (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    -Complex.I * deriv (fun θ : ℂ => ofmSignedThetaWave q χ t θ) 0 =
      parityThetaKernel q χ .odd1 t := by
  obtain ⟨C, hC⟩ := h_bdd
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have ha : 0 < Real.pi * t / (q : ℝ) := div_pos (mul_pos Real.pi_pos ht) (by exact_mod_cast hq)
  let g : ℤ → ℂ → ℂ := fun n θ => (χ n : ℂ) *
    Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)
  let g' : ℤ → ℂ → ℂ := fun n θ => (χ n : ℂ) * (Complex.I * (n : ℂ)) *
    Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)
  let u : ℤ → ℝ := fun n =>
    C * ((|(n : ℝ)| + 1) * Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|))
  have hu : Summable u := (summable_int_mul_exp_neg_sq (a := Real.pi * t / (q : ℝ)) (b := 1) ha).mul_left C
  have hg_deriv : ∀ (n : ℤ) (θ : ℂ), θ ∈ Metric.ball (0 : ℂ) 1 → HasDerivAt (g n) (g' n θ) θ := fun n θ _ => by
    have h1 : HasDerivAt (fun z : ℂ => -((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * z)
        (Complex.I * (n : ℂ)) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (Complex.I * (n : ℂ))).const_add (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)))
    convert (h1.cexp).const_mul (χ n : ℂ) using 1
    dsimp only [g']; ring
  have hg'_bound : ∀ (n : ℤ) (θ : ℂ), θ ∈ Metric.ball (0 : ℂ) 1 → ‖g' n θ‖ ≤ u n := fun n θ hθ => by
    have hθ_lt : ‖θ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hθ
    dsimp only [g', u]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hexp : ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * θ)‖ ≤
        Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|) :=
      (norm_exp_theta_term (q := q) (t := t) (n := n) (θ := θ)).trans
        (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (n : ℝ)]))
    have hnn := (Real.exp_pos (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|)).le
    have h1 : |(χ n : ℝ)| * |(n : ℝ)| ≤ C * (|(n : ℝ)| + 1) :=
      (mul_le_mul_of_nonneg_right (hC n) (abs_nonneg (n : ℝ))).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC_nn)
    rw [← mul_assoc]
    exact mul_le_mul h1 hexp (norm_nonneg _) (by positivity)
  have hg0 : Summable (fun n : ℤ => g n 0) := by
    refine Summable.of_norm_bounded hu fun n => ?_
    dsimp only [g, u]; rw [norm_mul, Complex.norm_intCast]
    have hexp : ‖Complex.exp (-((Real.pi : ℂ) * (n : ℂ) ^ 2 * (t : ℂ) / (q : ℂ)) + Complex.I * (n : ℂ) * 0)‖ ≤
        Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|) :=
      (norm_exp_theta_term (q := q) (t := t) (n := n) (θ := 0)).trans
        (Real.exp_le_exp.mpr (by simp only [norm_zero, zero_mul, add_zero, one_mul]; linarith [abs_nonneg (n : ℝ)]))
    have hnn := (Real.exp_pos (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 + 1 * |(n : ℝ)|)).le
    exact (mul_le_mul (hC n) hexp (norm_nonneg _) hC_nn).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnn (by linarith [abs_nonneg (n : ℝ)])) hC_nn)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hg_deriv hg'_bound
    (Metric.mem_ball_self zero_lt_one) hg0 (Metric.mem_ball_self zero_lt_one)
  change -Complex.I * deriv (fun θ : ℂ => ∑' n : ℤ, g n θ) 0 = _
  rw [hderiv.deriv]
  have hpull : (∑' n : ℤ, g' n 0) = Complex.I * parityThetaKernel q χ .odd1 t := by
    unfold parityThetaKernel; rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [g']; simp only [mul_zero, add_zero]; ring
  rw [hpull, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- **Entirety of `completedXiAbsorber` and `completedCharAbsorber`:** -/
theorem completedAbsorbers_entire
    {q : ℕ} (hq : 1 ≤ q) {χ : ℤ → ℤ} (ε : CharParity)
    (h_zero : χ 0 = 0)
    (h_bdd : ∃ C : ℝ, ∀ n : ℤ, |(χ n : ℝ)| ≤ C) :
    Differentiable ℂ completedXiAbsorber ∧
    Differentiable ℂ (completedCharAbsorber q χ ε) := by
  constructor
  · have hK_cont : ContinuousOn (fun t : ℝ => jacobiTheta (Complex.I * (t : ℂ)) - 1) (Set.Ioi (1 : ℝ)) :=
      (continuousOn_of_forall_continuousAt fun t ht =>
        (continuousAt_jacobiTheta (by simp; linarith [Set.mem_Ioi.mp ht])).comp
          (f := fun x : ℝ => Complex.I * (x : ℂ))
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).sub continuousOn_const
    have hK_meas : AEStronglyMeasurable (fun t : ℝ => parityThetaKernel 1 (fun _ => 1) .even0 t - 1)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hK_cont.aestronglyMeasurable measurableSet_Ioi).congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
        dsimp only; rw [parityThetaKernel_principal_eq_jacobiTheta (by linarith [Set.mem_Ioi.mp ht])])
    have hM_pos : 0 < 1 - Real.exp (-Real.pi) := by
      have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]); linarith
    have hK_decay : ∀ t ∈ Set.Ioi (1 : ℝ),
        ‖parityThetaKernel 1 (fun _ => 1) .even0 t - 1‖ ≤ (2 / (1 - Real.exp (-Real.pi))) * Real.exp (-Real.pi * t) := by
      intro t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      rw [parityThetaKernel_principal_eq_jacobiTheta (by linarith)]
      have him : (Complex.I * (t : ℂ)).im = t := by simp
      have h1 := norm_jacobiTheta_sub_one_le (τ := Complex.I * (t : ℂ)) (by rw [him]; linarith)
      rw [him] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) hM_pos
          (by linarith [Real.exp_le_exp.mpr (show -Real.pi * t ≤ -Real.pi by nlinarith [Real.pi_pos])]))
        (Real.exp_pos _).le)
    unfold completedXiAbsorber
    exact (differentiable_const _).sub (((differentiable_const _).mul differentiable_id).mul
      (differentiable_absorber_integral (c := Real.pi) (M_K := 2 / (1 - Real.exp (-Real.pi)))
        (expPow := -(3 / 4 : ℂ)) Real.pi_pos (div_nonneg (by norm_num) hM_pos.le) hK_meas hK_decay))
  · obtain ⟨C, hC⟩ := h_bdd
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    let c : ℝ := Real.pi / (2 * (q : ℝ))
    have hc_pos : 0 < c := div_pos Real.pi_pos (by positivity)
    have h_tail_sum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (summable_nat_mul_exp_neg_sq (a := c) (b := 0) hc_pos)
      simp only [zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    let M_K : ℝ := 2 * C * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)
    have hMK_nn : 0 ≤ M_K := mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
    have hker_eq : ∀ t : ℝ, parityThetaKernel q χ ε t = ∑' n : ℤ, parityThetaTerm q χ ε t n := fun t => by
      cases ε <;> rfl
    have hK_cont : ContinuousOn (fun t : ℝ => parityThetaKernel q χ ε t) (Set.Ioi (1 : ℝ)) := by
      rw [show (fun t : ℝ => parityThetaKernel q χ ε t) = (fun t : ℝ => ∑' n : ℤ, parityThetaTerm q χ ε t n) by
        ext t; exact hker_eq t]
      let maj : ℤ → ℝ := fun n =>
        C * ((|(n : ℝ)| + 1) * Real.exp (-(Real.pi / (q : ℝ)) * (n : ℝ) ^ 2 + 0 * |(n : ℝ)|))
      have hterm_cont : ∀ n : ℤ, ContinuousOn (fun t : ℝ => parityThetaTerm q χ ε t n) (Set.Ioi (1 : ℝ)) := by
        intro n; cases ε <;> dsimp only [parityThetaTerm] <;>
          exact ContinuousOn.mul continuousOn_const (Complex.continuous_exp.comp_continuousOn (by fun_prop))
      refine continuousOn_tsum (u := maj) hterm_cont
        ((summable_int_mul_exp_neg_sq (a := Real.pi / (q : ℝ)) (b := 0) (div_pos Real.pi_pos hq_pos)).mul_left C)
        fun n t ht => ?_
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      dsimp only [maj]; rw [zero_mul, add_zero, ← mul_assoc]
      refine (norm_parityThetaTerm_le hC hC_nn t n).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      rw [show -(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 = -(Real.pi / (q : ℝ)) * (n : ℝ) ^ 2 * t by ring]
      nlinarith [mul_nonneg (div_pos Real.pi_pos hq_pos).le (sq_nonneg (n : ℝ))]
    have hK_decay : ∀ t ∈ Set.Ioi (1 : ℝ), ‖parityThetaKernel q χ ε t‖ ≤ M_K * Real.exp (-c * t) := by
      intro t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have hterm_le : ∀ n : ℤ, n ≠ 0 →
          C * |(n : ℝ)| * Real.exp (-(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2) ≤
            C * |(n : ℝ)| * Real.exp (-c * (n : ℝ) ^ 2) * Real.exp (-c * t) := by
        intro n hn0
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast (Int.one_le_abs hn0)
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
        have htn1 : (n : ℝ) ^ 2 ≤ t * (n : ℝ) ^ 2 := by nlinarith
        have htn2 : t ≤ t * (n : ℝ) ^ 2 := by nlinarith
        have hsplit : -(Real.pi * t / (q : ℝ)) * (n : ℝ) ^ 2 ≤ -c * (n : ℝ) ^ 2 + (-c * t) := by
          rw [show Real.pi * t / (q : ℝ) = 2 * c * t by dsimp only [c]; ring]; nlinarith
        rw [mul_assoc (C * |(n : ℝ)|), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsplit) (by positivity)
      have hterm0 : parityThetaTerm q χ ε t 0 = 0 := by cases ε <;> simp [parityThetaTerm, h_zero]
      have hbound_pos : ∀ n : ℕ,
          ‖parityThetaTerm q χ ε t ((n + 1 : ℕ) : ℤ)‖ + ‖parityThetaTerm q χ ε t (-((n + 1 : ℕ) : ℤ))‖ ≤
            2 * C * ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * t) := by
        intro n
        have h_one : ∀ m : ℤ, m = ((n + 1 : ℕ) : ℤ) ∨ m = -((n + 1 : ℕ) : ℤ) →
            ‖parityThetaTerm q χ ε t m‖ ≤
              C * ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * t) := by
          intro m hm
          have habs : |(m : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
            rcases hm with rfl | rfl
            · simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
            · simp only [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
          have hsq : (m : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
            rcases hm with rfl | rfl <;> (push_cast; ring)
          have hm0 : m ≠ 0 := by
            rcases hm with rfl | rfl
            · exact_mod_cast Nat.succ_ne_zero n
            · exact neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
          have hle_m : ‖parityThetaTerm q χ ε t m‖ ≤
              C * |(m : ℝ)| * Real.exp (-(Real.pi * t / (q : ℝ)) * (m : ℝ) ^ 2) := by
            have h1_le : (1 : ℝ) ≤ |(m : ℝ)| := by rw [habs]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
            have he_nn := (Real.exp_pos (-(Real.pi * t / (q : ℝ)) * (m : ℝ) ^ 2)).le
            cases ε
            · dsimp only [parityThetaTerm]; rw [norm_mul, Complex.norm_intCast, Complex.norm_exp, theta_exp_re]
              exact (mul_le_mul_of_nonneg_right (hC m) he_nn).trans
                (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_nn h1_le) he_nn)
            · dsimp only [parityThetaTerm]
              rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, Complex.norm_exp, theta_exp_re]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC m) (abs_nonneg (m : ℝ))) he_nn
          exact (hle_m.trans (hterm_le m hm0)).trans (by rw [habs, hsq])
        linarith [h_one _ (Or.inl rfl), h_one _ (Or.inr rfl)]
      have hsum_term : Summable (parityThetaTerm q χ ε t) := by
        refine Summable.of_norm_bounded
          ((summable_int_mul_exp_neg_sq (a := Real.pi * t / (q : ℝ)) (b := 0)
            (div_pos (mul_pos Real.pi_pos (by linarith)) hq_pos)).mul_left C) fun n => ?_
        rw [zero_mul, add_zero, ← mul_assoc]
        exact norm_parityThetaTerm_le hC hC_nn t n
      have hsplit := hsum_term.hasSum.nat_add_neg
      rw [← hasSum_nat_add_iff' 1] at hsplit
      simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, hterm0, add_zero, sub_zero] at hsplit
      rw [hker_eq t, ← hsplit.tsum_eq]
      have hmaj_t : Summable (fun n : ℕ =>
          2 * C * ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * t)) :=
        ((h_tail_sum.mul_left (2 * C)).mul_right (Real.exp (-c * t))).congr fun _ => by ring
      have hle_n : ∀ n : ℕ, ‖parityThetaTerm q χ ε t ((n + 1 : ℕ) : ℤ) +
          parityThetaTerm q χ ε t (-((n + 1 : ℕ) : ℤ))‖ ≤
          2 * C * ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * t) := fun n => by
        simpa [Nat.cast_add, Nat.cast_one] using (norm_add_le _ _).trans (hbound_pos n)
      refine (norm_tsum_le_tsum_norm (hmaj_t.of_nonneg_of_le (fun _ => norm_nonneg _) hle_n)).trans ?_
      refine (Summable.tsum_le_tsum hle_n (hmaj_t.of_nonneg_of_le (fun _ => norm_nonneg _) hle_n) hmaj_t).trans ?_
      rw [show (fun n : ℕ => 2 * C * ((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * t)) =
          (fun n : ℕ => (2 * C * (((n + 1 : ℕ) : ℝ) * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2))) * Real.exp (-c * t)) by
        ext n; ring, tsum_mul_right, tsum_mul_left]
    unfold completedCharAbsorber
    exact differentiable_absorber_integral hc_pos hMK_nn
      (hK_cont.aestronglyMeasurable measurableSet_Ioi) hK_decay

/-- **Global Pole-Free Bridge to Mathlib's Entire `completedRiemannZeta₀` (Holds for ALL `s : ℂ`, Including `s = 0, 1`):** -/
theorem completedXiAbsorber_eq_completedRiemannZeta₀ (s : ℂ) :
    completedXiAbsorber (s * (1 - s)) =
      (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ) := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let h_top : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (fun t => jacobiTheta (Complex.I * (t : ℂ)) - 1)
  have hf_on_Ioi1 : ∀ t : ℝ, 1 < t → P.f_modif t = jacobiTheta (Complex.I * (t : ℂ)) - 1 := fun t ht => by
    have hcos : P.f t = jacobiTheta (Complex.I * (t : ℂ)) := by
      change ((HurwitzZeta.evenKernel 0 t : ℝ) : ℂ) = jacobiTheta (Complex.I * (t : ℂ))
      rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero, ← QuotientAddGroup.mk_zero,
        HurwitzZeta.cosKernel_def, jacobiTheta_eq_jacobiTheta₂]; simp
    simp only [WeakFEPair.f_modif, Pi.add_apply, Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
      Set.indicator_of_notMem (Set.notMem_Ioo_of_ge ht.le), add_zero, hcos]
    simp [P, HurwitzZeta.hurwitzEvenFEPair]
  have hf_on_Ioo : ∀ t : ℝ, 0 < t → t < 1 →
      P.f_modif t = (t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹ := fun t ht0 ht1 => by
    have hinv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht1
    have hfe := P.hf_modif_FE t⁻¹ (inv_pos.mpr ht0)
    rw [one_div, inv_inv] at hfe
    have hsymm : P.g_modif t⁻¹ = P.f_modif t⁻¹ := by
      change (HurwitzZeta.hurwitzEvenFEPair 0).symm.f_modif t⁻¹ = (HurwitzZeta.hurwitzEvenFEPair 0).f_modif t⁻¹
      rw [HurwitzZeta.hurwitzEvenFEPair_zero_symm]
    rw [hfe, hsymm, hf_on_Ioi1 t⁻¹ hinv_gt1]
    have hcp : (((t⁻¹ : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, Complex.ofReal_cpow ht0.le]; push_cast; rfl
    simp only [P, HurwitzZeta.hurwitzEvenFEPair, one_mul, smul_eq_mul, hcp, h_top,
      Set.indicator_of_mem (Set.mem_Ioi.mpr hinv_gt1)]
  have hmellin_top : ∀ w : ℂ, MellinConvergent h_top w ∧
      mellin h_top w = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) * (jacobiTheta (Complex.I * (t : ℂ)) - 1) := by
    intro w
    have hint1 := ((P.isStrongFEPair_toStrongFEPair.hasMellin w).1).mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint_htop : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) • h_top t) (Set.Ioi (0 : ℝ)) := by
      rw [show (fun t : ℝ => (t : ℂ) ^ (w - 1) • h_top t) =
          (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) • P.f_modif t) by
        ext t; by_cases ht : 1 < t
        · simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr ht), hf_on_Ioi1 t ht]
        · simp [h_top, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))],
        IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
      exact hint1
    refine ⟨hint_htop, ?_⟩
    unfold mellin
    rw [show (fun t : ℝ => (t : ℂ) ^ (w - 1) • h_top t) =
        (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (w - 1) * (jacobiTheta (Complex.I * (t : ℂ)) - 1)) by
      ext t; by_cases ht : 1 < t
      · simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · simp [h_top, Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt ht))],
      setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  have hmellin_bot : mellin (fun t : ℝ => (t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹) (s / 2) =
      mellin h_top ((1 - s) / 2) := by
    have hshift : mellin (fun t : ℝ => (t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹) (s / 2) =
        mellin (fun t : ℝ => h_top t⁻¹) (s / 2 - 1 / 2) := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
      simp only [smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ htc]; congr 2; ring
    rw [hshift, mellin_comp_inv]; congr 1; ring
  have hmc_bot : MellinConvergent (fun t : ℝ => (t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹) (s / 2) := by
    have hint_oo : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) (Set.Ioo (0 : ℝ) 1) :=
      ((P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1).mono_set Set.Ioo_subset_Ioi_self
    change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • ((t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹)) (Set.Ioi (0 : ℝ))
    rw [show (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • ((t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t) by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem ht, hf_on_Ioo t ht.1 ht.2]
      · rw [Set.indicator_of_notMem ht]
        have hnot : t⁻¹ ∉ Set.Ioi (1 : ℝ) := fun hgt => by
          have ht0 : 0 < t := inv_pos.mp (by linarith [Set.mem_Ioi.mp hgt])
          exact ht ⟨ht0, (one_lt_inv₀ ht0).mp (Set.mem_Ioi.mp hgt)⟩
        simp [h_top, Set.indicator_of_notMem hnot],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact hint_oo
  have hf_ae : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (t : ℂ) ^ (s / 2 - 1) • P.f_modif t =
        (t : ℂ) ^ (s / 2 - 1) • h_top t +
          (t : ℂ) ^ (s / 2 - 1) • ((t : ℂ) ^ (-(1 / 2 : ℂ)) * h_top t⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))] with t ht ht1
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have h1 : h_top t = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.mpr hlt.le) _
      rw [hf_on_Ioo t (Set.mem_Ioi.mp ht) hlt, h1, smul_zero, zero_add]
    · have h2 : h_top t⁻¹ = 0 := Set.indicator_of_notMem (Set.notMem_Ioi.mpr (inv_lt_one_of_one_lt₀ hgt).le) _
      rw [hf_on_Ioi1 t hgt, h2, mul_zero, smul_zero, add_zero]
      simp [h_top, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt)]
  have hLambda0_eq :
      completedRiemannZeta₀ s =
        ∫ t in Set.Ioi (1 : ℝ),
          (parityThetaKernel 1 (fun _ => 1) .even0 t - 1) *
            ((t : ℂ) ^ (-(3 / 4 : ℂ))) *
            absorberCoshKernel (s * (1 - s)) ((1 / 2 : ℂ) * (Real.log t : ℂ)) := by
    have hsplit_int : P.Λ₀ (s / 2) = mellin h_top (s / 2) + mellin h_top ((1 - s) / 2) := by
      rw [WeakFEPair.Λ₀, ← hmellin_bot]; unfold mellin
      rw [integral_congr_ae hf_ae, integral_add (hmellin_top (s / 2)).1 hmc_bot]
    change P.Λ₀ (s / 2) / 2 = _
    rw [hsplit_int, (hmellin_top (s / 2)).2, (hmellin_top ((1 - s) / 2)).2]
    have hint_mk : ∀ w : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * (jacobiTheta (Complex.I * (t : ℂ)) - 1))
        (Set.Ioi (1 : ℝ)) := fun w =>
      ((hmellin_top w).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun t ht => by simp [h_top, Set.indicator_of_mem ht]) measurableSet_Ioi
    rw [← integral_add (hint_mk (s / 2)) (hint_mk ((1 - s) / 2)), div_eq_inv_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    rw [parityThetaKernel_principal_eq_jacobiTheta ht0,
      (spectralAbsorberA_critical_line_and_siegel_window s 0 0).1.symm, absorberCoshKernel_eq_cosh, Complex.cosh]
    have hlog_c : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
    have hexp_p : Complex.exp ((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log t : ℂ))) = (t : ℂ) ^ ((s - 1 / 2) / 2) := by
      rw [Complex.cpow_def_of_ne_zero htc, hlog_c]; congr 1; ring
    have hexp_m : Complex.exp (-((s - 1 / 2) * ((1 / 2 : ℂ) * (Real.log t : ℂ)))) = (t : ℂ) ^ (-((s - 1 / 2) / 2)) := by
      rw [Complex.cpow_def_of_ne_zero htc, hlog_c]; congr 1; ring
    have hpow1 : (t : ℂ) ^ (-(3 / 4 : ℂ)) * (t : ℂ) ^ ((s - 1 / 2) / 2) = (t : ℂ) ^ (s / 2 - 1) := by
      rw [← Complex.cpow_add _ _ htc]; congr 1; ring
    have hpow2 : (t : ℂ) ^ (-(3 / 4 : ℂ)) * (t : ℂ) ^ (-((s - 1 / 2) / 2)) = (t : ℂ) ^ ((1 - s) / 2 - 1) := by
      rw [← Complex.cpow_add _ _ htc]; congr 1; ring
    rw [hexp_p, hexp_m, ← hpow1, ← hpow2]; ring
  unfold completedXiAbsorber
  rw [← hLambda0_eq]; ring

/-- **Immediate 3-Line Corollary Linking `completedXiAbsorber` Directly to `completedRiemannZeta`:** -/
theorem completedXiAbsorber_eq_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedXiAbsorber (s * (1 - s)) =
      (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [completedXiAbsorber_eq_completedRiemannZeta₀, completedRiemannZeta_eq]
  field_simp [hs0, h1s]; ring

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
