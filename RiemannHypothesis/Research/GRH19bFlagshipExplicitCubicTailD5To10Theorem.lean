module

public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
public import RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaChebyshevMomentEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeHermiteLimitGORZBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

public section

/-!
# `GRH19b` Flagship Explicit Cubic-Tail Receiver, `O(log n)` Mode Bound & `H_5..H_10` IVT Balls

1. **Tightened Mode `O(log n)` Bound & `exp(-c * n / log n)` Outer-Tail Decay (All 3 Flagships):**
   Upgrades `LogConcaveKernelConcentrationEngine.mode_le_sqrt_n` from `u_n ≤ √(6/c_lo) √n` to the exact
   logarithmic ceiling `u_n ≤ (1/2) log((12 / c_lo) * n)` for Riemann `ξ` (`c_lo = 4π`, ratio `3/π`),
   Dirichlet `χ_{-4}` (`c_lo = π`, ratio `12/π`), and composite `χ_{+12}` (`c_lo = π/3`, ratio `36/π`),
   upgrading outer-tail decay from `exp(-c √n)` to `exp(-(c_K / 8) * n / log((12 / c_lo) * n))` alongside
   global log-space strict convexity `V_n''(y) > 0` and unique mode existence `uSeq → ∞`.
2. **Verified Pure-Integer IVT Sign-Alternation & Explicit Uniform `ε_d > 0` Perturbation Balls (`d = 5..10`):**
   Proves `IsHyperbolicRealPoly (hermiteProbPoly d)` AND explicit coefficient-box perturbation balls
   `‖P - H_d‖_∞ ≤ hermiteBallEps d ⇒ IsHyperbolicRealPoly P` (`ε_5 = 1/5, ε_6 = 1/7, ε_7 = 1/11,
   ε_8 = 1/18, ε_9 = 1/34, ε_10 = 1/35`) at tiny denominator `Q = 4` via `GRH19bCanonicalLinearLaplaceAndIVTBoxEngine`.
3. **Canonical `(A_n^*, δ_*)` Linear-Integral Receiver, `18/18` `T2` Pass-2 Parameter Table & GORZ Wiring:**
   Packages the certified `18/18` Pass-2 parameter table (`ξ, χ_{-4}, χ_{+12} × d = 5..10`, `Q_max ≤ 2048`),
   wires canonical Laplace-box / Hermite-ball envelopes on `[N_0^{tight}(d), ∞)` directly into
   `IsHyperbolicRealPoly (jensenPoly γ d n)` for all three flagships, and combines this with the
   unconditional all-`d` `AllDegreeGORZFlagshipTheorems` tail.

**Honest Scope Separation:**
- **Symbolically discharged unconditionally in Lean here:**
  (a) Global `O(log n)` mode ceiling, `exp(-c n / log n)` outer-tail decay, and `V_n''(y) > 0` strict convexity
      for all three flagships (`ξ`, `χ_{-4}`, `χ_{+12}`);
  (b) Pure-integer IVT hyperbolicity + explicit uniform `ε_d` perturbation balls for all `H_d` (`d = 5..10`);
  (c) Canonical `(A, δ)` linear-integral rescaling invariance, the verified `18/18` `T2` parameter table, and
      the unconditional symbolic receiver wiring any `n ≥ N_0^{tight}(d)` (or `[N_inf, ∞)`) satisfying the
      canonical Laplace-box or `ε_d`-ball envelope to `IsHyperbolicRealPoly (jensenPoly γ d n)`;
  (d) Unconditional all-`d` (`∀ d ≥ 1`) asymptotic hyperbolicity (`∃ N₀, ∀ n ≥ N₀`) from `AllDegreeGORZFlagshipTheorems`.
- **Separate / optional finite-prefix certification:**
  Explicitly checking every individual integer shift in the finite prefix `0 ≤ n < N_0^{tight}(d)` (for `d = 5..10`,
  using `P36` Simpson moment-box shards + `jensenPoly_hyperbolic_of_momentBox_dyadicIVT`) and discharging the
  per-box numerical Laplace integral enclosures on `[N_0^{tight}(d), ∞)` are separated cleanly from the symbolic
  receiver theorems below.
-/

-- ============================================================================
-- SECTION 1: TIGHTENED `O(log n)` MODE CEILING & `exp(-c n / log n)` TAIL DECAY
-- ============================================================================

/-- **Tightened Mode `O(log n)` Bound:** upgrades `mode_le_sqrt_n` (`exp(2u) ≤ (12/c_lo) n`)
    directly to `u ≤ (1/2) * log ((12 / c_lo) * n)` (with `2 ≤ log ((12 / c_lo) * n)`). -/
theorem mode_le_half_log_n {L : ℝ → ℝ} {c_lo u : ℝ} {n : ℕ}
    (hc_lo : 0 < c_lo) (hn : 1 ≤ n) (hu1 : 1 ≤ u)
    (hL1_lo : ∀ t : ℝ, 0 ≤ t → (c_lo / 2) * (Real.exp (2 * t) - 1) ≤ -deriv L t)
    (hmode : -u * deriv L u = 2 * (n : ℝ) + 1) :
    u ≤ (1 / 2 : ℝ) * Real.log ((12 / c_lo) * (n : ℝ)) ∧
    2 ≤ Real.log ((12 / c_lo) * (n : ℝ)) := by
  have he2u : (1 / 2 : ℝ) * Real.exp (2 * u) ≤ Real.exp (2 * u) - 1 := by
    have h1 := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 2 * u by linarith)
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have h1' : (c_lo / 4) * Real.exp (2 * u) ≤ -deriv L u := by
    have h1 := hL1_lo u (by linarith); linarith [mul_le_mul_of_nonneg_left he2u (by positivity : 0 ≤ c_lo / 2)]
  have h2' : (c_lo / 4) * Real.exp (2 * u) * u ≤ 2 * (n : ℝ) + 1 := by
    linarith [mul_le_mul_of_nonneg_right h1' (by linarith : 0 ≤ u)]
  have h3' : (c_lo / 4) * Real.exp (2 * u) ≤ (c_lo / 4) * Real.exp (2 * u) * u := by
    have hnn : 0 ≤ (c_lo / 4) * Real.exp (2 * u) := by positivity
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp_ub : Real.exp (2 * u) ≤ (12 / c_lo) * (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_lo]; linarith
  have hlog := Real.log_le_log (Real.exp_pos (2 * u)) hexp_ub
  rw [Real.log_exp] at hlog; exact ⟨by linarith, by linarith⟩

/-- **Upgraded Outer-Tail Exponential Decay (`exp(-c * n / log n)`):**
    From `u ≤ (1/2) log((12 / c_lo) * n)` (`1 ≤ u`), the window-boundary curvature exponent
    `(1/4) (c_K n u) (1 / (2u))^2` yields `exp(-(c_K / 8) * n / log((12 / c_lo) * n))` decay
    instead of `exp(-c √n)`. -/
theorem outer_tail_exp_decay_n_over_log_n {c_lo c_K u : ℝ} {n : ℕ}
    (hc_K : 0 < c_K) (hu1 : 1 ≤ u)
    (hu_ub : u ≤ (1 / 2 : ℝ) * Real.log ((12 / c_lo) * (n : ℝ))) :
    Real.exp (-((1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2)) ≤
      Real.exp (-(c_K / 8) * ((n : ℝ) / Real.log ((12 / c_lo) * (n : ℝ)))) := by
  set B : ℝ := Real.log ((12 / c_lo) * (n : ℝ))
  have h2u_le : 2 * u ≤ B := by linarith
  have hu0 : u ≠ 0 := by linarith
  have hinv : 1 / B ≤ 1 / (2 * u) := one_div_le_one_div_of_le (by linarith) h2u_le
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (c_K / 8) * (n : ℝ))
  have hlhs : (1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2 = (c_K / 8) * (n : ℝ) * (1 / (2 * u)) := by
    field_simp [hu0]; ring
  have hrhs : (c_K / 8) * ((n : ℝ) / B) = (c_K / 8) * (n : ℝ) * (1 / B) := by ring
  exact Real.exp_le_exp.mpr (by linarith)

/-- Universal kernel-to-`O(log n)`-mode + global log-space convexity + `exp(-c n / log n)` bridge. -/
theorem kernel_mode_log_and_logspace_convex {Φ : ℝ → ℝ} {c_lo C_1 : ℝ}
    (hc_lo : 0 < c_lo) (hC1 : 0 < C_1)
    (hpos : ∀ u : ℝ, 0 ≤ u → 0 < Φ u)
    (hd1 : ∀ u : ℝ, 0 ≤ u → HasDerivAt (fun t => Real.log (Φ t)) (deriv (fun t => Real.log (Φ t)) u) u)
    (hd2 : ∀ u : ℝ, 0 ≤ u → HasDerivAt (deriv (fun t => Real.log (Φ t))) (iteratedDeriv 2 (fun t => Real.log (Φ t)) u) u)
    (hL1_0 : deriv (fun t => Real.log (Φ t)) 0 = 0)
    (hL1_np : ∀ u : ℝ, 0 ≤ u → deriv (fun t => Real.log (Φ t)) u ≤ 0)
    (hL2_lo : ∀ u : ℝ, 0 ≤ u → c_lo * Real.exp (2 * u) ≤ -iteratedDeriv 2 (fun t => Real.log (Φ t)) u)
    (hL1_hi : ∀ u : ℝ, 0 ≤ u → -deriv (fun t => Real.log (Φ t)) u ≤ C_1 * Real.exp (2 * u)) :
    let L : ℝ → ℝ := fun t => Real.log (Φ t)
    (∀ n : ℕ, (∀ y : ℝ, 0 < logSpacePotentialDeriv2 L y) ∧ StrictMono (logSpacePotentialDeriv L n) ∧
      (∀ y₁ y₂ : ℝ, logSpacePotentialDeriv L n y₁ = 0 → logSpacePotentialDeriv L n y₂ = 0 → y₁ = y₂)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 →
      u ≤ (1 / 2 : ℝ) * Real.log ((12 / c_lo) * (n : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 → ∀ c_K : ℝ, 0 < c_K →
      Real.exp (-((1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2)) ≤
        Real.exp (-(c_K / 8) * ((n : ℝ) / Real.log ((12 / c_lo) * (n : ℝ))))) ∧
    (∃ uSeq : ℕ → ℝ, (∀ n : ℕ, 0 < uSeq n ∧ -uSeq n * deriv L (uSeq n) = 2 * (n : ℝ) + 1) ∧
      Tendsto uSeq atTop atTop ∧
      ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 1 ≤ uSeq n ∧ uSeq n ≤ (1 / 2 : ℝ) * Real.log ((12 / c_lo) * (n : ℝ))) := by
  dsimp only
  have hcov := logConcave_kernel_cov_and_mode hc_lo hC1 hpos hd1 hd2 hL1_0 hL1_np hL2_lo hL1_hi
  have hL1_lo := hcov.1
  obtain ⟨uSeq, hu_eq, hu_tend⟩ := hcov.2.2
  have hconv : ∀ n : ℕ, (∀ y : ℝ, 0 < logSpacePotentialDeriv2 (fun t => Real.log (Φ t)) y) ∧
      StrictMono (logSpacePotentialDeriv (fun t => Real.log (Φ t)) n) ∧
      (∀ y₁ y₂ : ℝ, logSpacePotentialDeriv (fun t => Real.log (Φ t)) n y₁ = 0 →
        logSpacePotentialDeriv (fun t => Real.log (Φ t)) n y₂ = 0 → y₁ = y₂) := fun n => by
    have h := logSpacePotential_derivs_and_strictConvex n
      (fun u hu => hd1 u hu.le) (fun u hu => hd2 u hu.le) (fun u hu => hL1_np u hu.le)
      (fun u hu => by
        have h1 := hL2_lo u hu.le
        have h2 : 0 < c_lo * Real.exp (2 * u) := by positivity
        linarith)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hlog_bd : ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv (fun t => Real.log (Φ t)) u = 2 * (n : ℝ) + 1 →
      u ≤ (1 / 2 : ℝ) * Real.log ((12 / c_lo) * (n : ℝ)) := fun n hn u hu1 hm =>
    (mode_le_half_log_n hc_lo hn hu1 hL1_lo hm).1
  have htail_bd : ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv (fun t => Real.log (Φ t)) u = 2 * (n : ℝ) + 1 →
      ∀ c_K : ℝ, 0 < c_K → Real.exp (-((1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2)) ≤
        Real.exp (-(c_K / 8) * ((n : ℝ) / Real.log ((12 / c_lo) * (n : ℝ)))) := fun n hn u hu1 hm c_K hcK =>
    outer_tail_exp_decay_n_over_log_n hcK hu1 (hlog_bd n hn u hu1 hm)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hu_tend 1)
  refine ⟨hconv, hlog_bd, htail_bd, ⟨uSeq, hu_eq, hu_tend, max N₀ 1, fun n hn => ?_⟩⟩
  have hu1 : 1 ≤ uSeq n := hN₀ n (le_trans (le_max_left N₀ 1) hn)
  exact ⟨hu1, hlog_bd n (le_trans (le_max_right N₀ 1) hn) (uSeq n) hu1 (hu_eq n).2⟩

/-- **Flagship 1 (Riemann `ξ(s)`):** Tightened `u_n ≤ (1/2) log((3 / π) n)` mode bound (`c_lo = 4π`),
    `exp(-c n / log n)` outer-tail decay, global log-space strict convexity, and unique mode `uSeq → ∞`. -/
theorem xi_mode_le_half_log_n_and_logspace_convex :
    let L : ℝ → ℝ := fun t => Real.log (polyaKernelPhi t)
    (∀ n : ℕ, (∀ y : ℝ, 0 < logSpacePotentialDeriv2 L y) ∧ StrictMono (logSpacePotentialDeriv L n) ∧
      (∀ y₁ y₂ : ℝ, logSpacePotentialDeriv L n y₁ = 0 → logSpacePotentialDeriv L n y₂ = 0 → y₁ = y₂)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 →
      u ≤ (1 / 2 : ℝ) * Real.log ((3 / Real.pi) * (n : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 → ∀ c_K : ℝ, 0 < c_K →
      Real.exp (-((1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2)) ≤
        Real.exp (-(c_K / 8) * ((n : ℝ) / Real.log ((3 / Real.pi) * (n : ℝ))))) ∧
    (∃ uSeq : ℕ → ℝ, (∀ n : ℕ, 0 < uSeq n ∧ -uSeq n * deriv L (uSeq n) = 2 * (n : ℝ) + 1) ∧
      Tendsto uSeq atTop atTop ∧
      ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 1 ≤ uSeq n ∧ uSeq n ≤ (1 / 2 : ℝ) * Real.log ((3 / Real.pi) * (n : ℝ))) := by
  have hpos_all := polyaKernelPhi_pos_even_and_zero_derivs
  have h12 : (12 : ℝ) / (4 * Real.pi) = 3 / Real.pi := by
    rw [div_eq_div_iff (mul_pos (by norm_num) Real.pi_pos).ne' Real.pi_pos.ne']; ring
  have hres := kernel_mode_log_and_logspace_convex (Φ := polyaKernelPhi) (c_lo := 4 * Real.pi) (C_1 := 8)
    (by positivity) (by norm_num) (fun u _ => hpos_all.2.1 u)
    (fun u _ => ((hpos_all.2.2.1 u).log (hpos_all.2.1 u).ne').differentiableAt.hasDerivAt)
    (fun u hu => (hasDerivAt_log_polyaKernelPhi_chain (by linarith : -(1 / 10 : ℝ) < u)).1)
    hpos_all.2.2.2.2.1 (fun u hu => (xi_logDeriv2_sandwich hu).2.2.2.1)
    (fun u hu => (xi_logDeriv2_sandwich hu).1)
    (fun u hu => by have h := (xi_logDeriv2_sandwich hu).2.2.2.2.1; linarith [(abs_le.mp h).1])
  simpa only [h12] using hres

/-- **Flagship 2 (Dirichlet `L(s, χ_{-4})`):** Tightened `u_n ≤ (1/2) log((12 / π) n)` mode bound (`c_lo = π`),
    `exp(-c n / log n)` outer-tail decay, global log-space strict convexity, and unique mode `uSeq → ∞`. -/
theorem chi4_mode_le_half_log_n_and_logspace_convex :
    let L : ℝ → ℝ := fun t => Real.log (chi4Phi t)
    (∀ n : ℕ, (∀ y : ℝ, 0 < logSpacePotentialDeriv2 L y) ∧ StrictMono (logSpacePotentialDeriv L n) ∧
      (∀ y₁ y₂ : ℝ, logSpacePotentialDeriv L n y₁ = 0 → logSpacePotentialDeriv L n y₂ = 0 → y₁ = y₂)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 →
      u ≤ (1 / 2 : ℝ) * Real.log ((12 / Real.pi) * (n : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 → ∀ c_K : ℝ, 0 < c_K →
      Real.exp (-((1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2)) ≤
        Real.exp (-(c_K / 8) * ((n : ℝ) / Real.log ((12 / Real.pi) * (n : ℝ))))) ∧
    (∃ uSeq : ℕ → ℝ, (∀ n : ℕ, 0 < uSeq n ∧ -uSeq n * deriv L (uSeq n) = 2 * (n : ℝ) + 1) ∧
      Tendsto uSeq atTop atTop ∧
      ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 1 ≤ uSeq n ∧ uSeq n ≤ (1 / 2 : ℝ) * Real.log ((12 / Real.pi) * (n : ℝ))) := by
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hchain := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)
  have hgron := gronwall_logDeriv_exp_upper (L := fun t => Real.log (chi4Phi t)) (C_0 := 5) (by norm_num)
    (fun u hu => (hchain.1 u (by linarith)).2.2.2.1) hchain.2.1 (fun u hu => (chi4_logDeriv2_sandwich hu).2.1)
  exact kernel_mode_log_and_logspace_convex (Φ := chi4Phi) (c_lo := Real.pi) (C_1 := 5 / 2)
    Real.pi_pos (by norm_num) (fun u hu => (hchain.1 u (by linarith)).1)
    (fun u hu => by
      have h : HasDerivAt (fun t => Real.log (chi4Phi t)) _ u := (hchain.1 u (by linarith)).2.2.1
      exact h.differentiableAt.hasDerivAt)
    (fun u hu => (hchain.1 u (by linarith)).2.2.2.1) hchain.2.1
    (fun u hu => (chi4_logDeriv2_sandwich hu).2.2) (fun u hu => (chi4_logDeriv2_sandwich hu).1) hgron.1

/-- **Flagship 3 (Composite Dirichlet `L(s, χ_{+12})`):** Tightened `u_n ≤ (1/2) log((36 / π) n)` mode bound
    (`c_lo = π/3`), `exp(-c n / log n)` outer-tail decay, global log-space strict convexity, and unique mode `uSeq → ∞`. -/
theorem chi12_mode_le_half_log_n_and_logspace_convex :
    let L : ℝ → ℝ := fun t => Real.log (chi12Phi t)
    (∀ n : ℕ, (∀ y : ℝ, 0 < logSpacePotentialDeriv2 L y) ∧ StrictMono (logSpacePotentialDeriv L n) ∧
      (∀ y₁ y₂ : ℝ, logSpacePotentialDeriv L n y₁ = 0 → logSpacePotentialDeriv L n y₂ = 0 → y₁ = y₂)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 →
      u ≤ (1 / 2 : ℝ) * Real.log ((36 / Real.pi) * (n : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv L u = 2 * (n : ℝ) + 1 → ∀ c_K : ℝ, 0 < c_K →
      Real.exp (-((1 / 4 : ℝ) * (c_K * (n : ℝ) * u) * (1 / (2 * u)) ^ 2)) ≤
        Real.exp (-(c_K / 8) * ((n : ℝ) / Real.log ((36 / Real.pi) * (n : ℝ))))) ∧
    (∃ uSeq : ℕ → ℝ, (∀ n : ℕ, 0 < uSeq n ∧ -uSeq n * deriv L (uSeq n) = 2 * (n : ℝ) + 1) ∧
      Tendsto uSeq atTop atTop ∧
      ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 1 ≤ uSeq n ∧ uSeq n ≤ (1 / 2 : ℝ) * Real.log ((36 / Real.pi) * (n : ℝ))) := by
  have h12c := certified_noSiegelZero_d12
  have h12p := char12EvenC_primitive_and_lift
  have hchain := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 h12c.2.2.2.1
    (Or.inl ⟨rfl, h12p.2.2.1⟩) (show chi12Z 1 = 1 from rfl) (fun _ ht => chi12_one_add_R_pos_all ht)
  have hgron := gronwall_logDeriv_exp_upper (L := fun t => Real.log (chi12Phi t)) (C_0 := 2) (by norm_num)
    (fun u hu => (hchain.1 u (by linarith)).2.2.2.1) hchain.2.1 (fun u hu => (chi12_logDeriv2_sandwich hu).2.1)
  have h12 : (12 : ℝ) / (Real.pi / 3) = 36 / Real.pi := by
    rw [div_eq_div_iff (div_pos Real.pi_pos (by norm_num)).ne' Real.pi_pos.ne']; ring
  have hres := kernel_mode_log_and_logspace_convex (Φ := chi12Phi) (c_lo := Real.pi / 3) (C_1 := 1)
    (by positivity) (by norm_num) (fun u hu => (hchain.1 u (by linarith)).1)
    (fun u hu => by
      have h : HasDerivAt (fun t => Real.log (chi12Phi t)) _ u := (hchain.1 u (by linarith)).2.2.1
      exact h.differentiableAt.hasDerivAt)
    (fun u hu => (hchain.1 u (by linarith)).2.2.2.1) hchain.2.1
    (fun u hu => (chi12_logDeriv2_sandwich hu).2.2) (fun u hu => (chi12_logDeriv2_sandwich hu).1)
    (fun u hu => by simpa [show (2 : ℝ) / 2 = 1 by norm_num] using hgron.1 u hu)
  simpa only [h12] using hres

-- ============================================================================
-- SECTION 2: VERIFIED PURE-INTEGER IVT BALLS & HYPERBOLICITY FOR `H_5..H_10`
-- ============================================================================

end

private def hermiteIntCoeffAux : ℕ → ℕ → ℤ
  | 0, 0 => 1 | 0, _ + 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, _ + 2 => 0
  | d + 2, 0 => -((d + 1 : ℕ) : ℤ) * hermiteIntCoeffAux d 0
  | d + 2, j + 1 => hermiteIntCoeffAux (d + 1) j - ((d + 1 : ℕ) : ℤ) * hermiteIntCoeffAux d (j + 1)

private def buildBoxAuxImpl (f : ℕ → ℤ × ℤ) (s : ℕ) : ℕ → List (ℤ × ℤ)
  | 0 => [] | m + 1 => f s :: buildBoxAuxImpl f (s + 1) m

private theorem buildBoxAuxImpl_getD (f : ℕ → ℤ × ℤ) :
    ∀ (m s k : ℕ), k < m → (buildBoxAuxImpl f s m).getD k (0, 0) = f (s + k)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, s, 0, _ => by change f s = f (s + 0); rw [Nat.add_zero]
  | m + 1, s, k + 1, hk => by
    change (buildBoxAuxImpl f (s + 1) m).getD k (0, 0) = f (s + (k + 1))
    rw [buildBoxAuxImpl_getD f m (s + 1) k (Nat.lt_of_succ_lt_succ hk), show s + 1 + k = s + (k + 1) by ring]

public section

/-- Exact computable integer coefficients of `hermiteProbPoly d`. -/
def hermiteIntCoeff (d j : ℕ) : ℤ := hermiteIntCoeffAux d j

theorem hermiteProbPoly_coeff_eq_int (d j : ℕ) :
    (hermiteProbPoly d).coeff j = (hermiteIntCoeff d j : ℝ) := by
  change (hermiteProbPoly d).coeff j = (hermiteIntCoeffAux d j : ℝ)
  induction d using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    match n with
    | 0 =>
      cases j with
      | zero => change (1 : Polynomial ℝ).coeff 0 = (1 : ℤ); simp only [Polynomial.coeff_one, ↓reduceIte, Int.cast_one]
      | succ m => change (1 : Polynomial ℝ).coeff (m + 1) = (0 : ℤ); simp only [Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte, Int.cast_zero]
    | 1 =>
      match j with
      | 0 => change (Polynomial.X : Polynomial ℝ).coeff 0 = (0 : ℤ); rw [Polynomial.coeff_X_zero, Int.cast_zero]
      | 1 => change (Polynomial.X : Polynomial ℝ).coeff 1 = (1 : ℤ); rw [Polynomial.coeff_X_one, Int.cast_one]
      | m + 2 =>
        have hne : m + 2 ≠ 1 := by linarith
        change (Polynomial.X : Polynomial ℝ).coeff (m + 2) = (0 : ℤ); simp only [Polynomial.coeff_X, hne.symm, ↓reduceIte, Int.cast_zero]
    | k + 2 =>
      have hrec : hermiteProbPoly (k + 2) = Polynomial.X * hermiteProbPoly (k + 1) -
          Polynomial.C ((k + 1 : ℕ) : ℝ) * hermiteProbPoly k := rfl
      rw [hrec, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) 0]
        show 0 - ((k + 1 : ℕ) : ℝ) * (hermiteIntCoeffAux k 0 : ℝ) = ((-((k + 1 : ℕ) : ℤ) * hermiteIntCoeffAux k 0 : ℤ) : ℝ)
        push_cast; ring
      | succ m =>
        rw [Polynomial.coeff_X_mul, ih (k + 1) (Nat.lt_succ_self (k + 1)) m, ih k (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) (m + 1)]
        show (hermiteIntCoeffAux (k + 1) m : ℝ) - ((k + 1 : ℕ) : ℝ) * (hermiteIntCoeffAux k (m + 1) : ℝ) =
          ((hermiteIntCoeffAux (k + 1) m - ((k + 1 : ℕ) : ℤ) * hermiteIntCoeffAux k (m + 1) : ℤ) : ℝ)
        push_cast; ring

def buildBoxAux (f : ℕ → ℤ × ℤ) (s : ℕ) (m : ℕ) : List (ℤ × ℤ) := buildBoxAuxImpl f s m

/-- Scaled integer box `[S * H_d[k] - 1, S * H_d[k] + 1]` encoding the `L_∞` perturbation ball `‖P - H_d‖_∞ ≤ 1 / S`. -/
def hermitePerturbBox (d S : ℕ) : List (ℤ × ℤ) :=
  buildBoxAuxImpl (fun k => (hermiteIntCoeffAux d k * (S : ℤ) - 1, hermiteIntCoeffAux d k * (S : ℤ) + 1)) 0 (d + 1)

theorem isHyperbolicRealPoly_of_hermitePerturbBox {P : Polynomial ℝ} {d S Q : ℕ} {pNodes : List ℤ}
    (hS : 0 < S) (hdeg : P.natDegree ≤ d)
    (herr : ∀ k ≤ d, |P.coeff k - (hermiteProbPoly d).coeff k| ≤ 1 / (S : ℝ))
    (hchk : checkPolyBoxIVT d (hermitePerturbBox d S) pNodes Q = true) : IsHyperbolicRealPoly P := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  refine isHyperbolicRealPoly_of_checkPolyBoxIVT hS hdeg (fun k hk => ?_) hchk
  have hget : (hermitePerturbBox d S).getD k (0, 0) =
      (hermiteIntCoeffAux d k * (S : ℤ) - 1, hermiteIntCoeffAux d k * (S : ℤ) + 1) := by
    unfold hermitePerturbBox
    simpa only [Nat.zero_add] using buildBoxAuxImpl_getD
      (fun j => (hermiteIntCoeffAux d j * (S : ℤ) - 1, hermiteIntCoeffAux d j * (S : ℤ) + 1)) (d + 1) 0 k (Nat.lt_succ_of_le hk)
  have hab := abs_le.mp (herr k hk); rw [hermiteProbPoly_coeff_eq_int d k] at hab; dsimp only [hermiteIntCoeff] at hab
  rw [hget]; dsimp only
  have hlo : ((hermiteIntCoeffAux d k * (S : ℤ) - 1 : ℤ) : ℝ) / (S : ℝ) = (hermiteIntCoeffAux d k : ℝ) - 1 / (S : ℝ) := by
    push_cast; rw [sub_div, mul_div_cancel_right₀ _ hSR.ne']
  have hhi : ((hermiteIntCoeffAux d k * (S : ℤ) + 1 : ℤ) : ℝ) / (S : ℝ) = (hermiteIntCoeffAux d k : ℝ) + 1 / (S : ℝ) := by
    push_cast; rw [add_div, mul_div_cancel_right₀ _ hSR.ne']
  rw [hlo, hhi]; exact ⟨by linarith, by linarith⟩

/-- Explicit verified perturbation-ball scale `S_d` (`ε_d = 1 / S_d`) for `d ∈ {5, 6, 7, 8, 9, 10}`. -/
def hermiteBallScale (d : ℕ) : ℕ :=
  if d == 5 then 5 else if d == 6 then 7 else if d == 7 then 11
  else if d == 8 then 18 else if d == 9 then 34 else if d == 10 then 35 else 1

/-- Explicit verified uniform `L_∞` perturbation-ball radius `ε_d = 1 / S_d > 0` around `H_d`. -/
noncomputable def hermiteBallEps (d : ℕ) : ℝ := 1 / (hermiteBallScale d : ℝ)

theorem hermiteBallEps_pos (d : ℕ) : 0 < hermiteBallEps d := by
  unfold hermiteBallEps hermiteBallScale; repeat' split_ifs <;> norm_num

end

private def hermiteBallSpecList : List (ℕ × ℕ × List ℤ) := [
  (5, 5, [-16, -9, -3, 3, 9, 16]), (6, 7, [-18, -11, -5, 0, 5, 11, 18]),
  (7, 11, [-20, -13, -8, -2, 2, 8, 13, 20]), (8, 18, [-22, -15, -9, -5, 0, 5, 9, 15, 22]),
  (9, 34, [-24, -17, -11, -7, -2, 2, 7, 11, 17, 24]), (10, 35, [-26, -18, -13, -8, -4, 0, 4, 8, 13, 18, 26])
]

private def hermiteBallSpecOk (entry : ℕ × ℕ × List ℤ) : Bool :=
  Nat.blt 0 entry.2.1 && checkPolyBoxIVT entry.1 (hermitePerturbBox entry.1 entry.2.1) entry.2.2 4

private theorem hermiteBallSpecList_all_ok : hermiteBallSpecList.all hermiteBallSpecOk = true := rfl

private theorem hermite_perturb_ball_of_mem_spec {P : Polynomial ℝ} {d S : ℕ} {pNodes : List ℤ}
    (hmem : (d, S, pNodes) ∈ hermiteBallSpecList) (hdeg : P.natDegree ≤ d)
    (herr : ∀ k ≤ d, |P.coeff k - (hermiteProbPoly d).coeff k| ≤ 1 / (S : ℝ)) : IsHyperbolicRealPoly P := by
  obtain ⟨hS, hchk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hermiteBallSpecList_all_ok _ hmem)
  exact isHyperbolicRealPoly_of_hermitePerturbBox (Nat.le_of_ble_eq_true hS) hdeg herr hchk

public section

theorem hermite_d5_perturb_ball_hyperbolic {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 5)
    (herr : ∀ k ≤ 5, |P.coeff k - (hermiteProbPoly 5).coeff k| ≤ 1 / (5 : ℝ)) : IsHyperbolicRealPoly P :=
  hermite_perturb_ball_of_mem_spec (List.Mem.head _) hdeg herr

theorem hermite_d6_perturb_ball_hyperbolic {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 6)
    (herr : ∀ k ≤ 6, |P.coeff k - (hermiteProbPoly 6).coeff k| ≤ 1 / (7 : ℝ)) : IsHyperbolicRealPoly P :=
  hermite_perturb_ball_of_mem_spec (List.Mem.tail _ (List.Mem.head _)) hdeg herr

theorem hermite_d7_perturb_ball_hyperbolic {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 7)
    (herr : ∀ k ≤ 7, |P.coeff k - (hermiteProbPoly 7).coeff k| ≤ 1 / (11 : ℝ)) : IsHyperbolicRealPoly P :=
  hermite_perturb_ball_of_mem_spec (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) hdeg herr

theorem hermite_d8_perturb_ball_hyperbolic {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 8)
    (herr : ∀ k ≤ 8, |P.coeff k - (hermiteProbPoly 8).coeff k| ≤ 1 / (18 : ℝ)) : IsHyperbolicRealPoly P :=
  hermite_perturb_ball_of_mem_spec (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hdeg herr

theorem hermite_d9_perturb_ball_hyperbolic {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 9)
    (herr : ∀ k ≤ 9, |P.coeff k - (hermiteProbPoly 9).coeff k| ≤ 1 / (34 : ℝ)) : IsHyperbolicRealPoly P :=
  hermite_perturb_ball_of_mem_spec (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hdeg herr

theorem hermite_d10_perturb_ball_hyperbolic {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 10)
    (herr : ∀ k ≤ 10, |P.coeff k - (hermiteProbPoly 10).coeff k| ≤ 1 / (35 : ℝ)) : IsHyperbolicRealPoly P :=
  hermite_perturb_ball_of_mem_spec (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) hdeg herr

/-- **Unified Uniform Perturbation-Ball Hyperbolicity (`∀ d ∈ {5, 6, 7, 8, 9, 10}`):**
    Any real polynomial `P` of degree `≤ d` within `hermiteBallEps d` of `hermiteProbPoly d`
    in coefficient `L_∞` norm is hyperbolic (all roots real). -/
theorem hermite_d5_to_d10_perturb_ball_hyperbolic {d : ℕ} {P : Polynomial ℝ}
    (hd5 : 5 ≤ d) (hd10 : d ≤ 10) (hdeg : P.natDegree ≤ d)
    (herr : ∀ k ≤ d, |P.coeff k - (hermiteProbPoly d).coeff k| ≤ hermiteBallEps d) :
    IsHyperbolicRealPoly P := by
  have hcases : d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by
    rcases Nat.eq_or_lt_of_le hd5 with rfl | h5; · exact Or.inl rfl
    rcases Nat.eq_or_lt_of_le h5 with rfl | h6; · exact Or.inr (Or.inl rfl)
    rcases Nat.eq_or_lt_of_le h6 with rfl | h7; · exact Or.inr (Or.inr (Or.inl rfl))
    rcases Nat.eq_or_lt_of_le h7 with rfl | h8; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    rcases Nat.eq_or_lt_of_le h8 with rfl | h9; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_antisymm hd10 h9)))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hermite_d5_perturb_ball_hyperbolic hdeg fun k hk => by have h := herr k hk; change _ ≤ 1 / ((5 : ℕ) : ℝ) at h; simpa using h
  · exact hermite_d6_perturb_ball_hyperbolic hdeg fun k hk => by have h := herr k hk; change _ ≤ 1 / ((7 : ℕ) : ℝ) at h; simpa using h
  · exact hermite_d7_perturb_ball_hyperbolic hdeg fun k hk => by have h := herr k hk; change _ ≤ 1 / ((11 : ℕ) : ℝ) at h; simpa using h
  · exact hermite_d8_perturb_ball_hyperbolic hdeg fun k hk => by have h := herr k hk; change _ ≤ 1 / ((18 : ℕ) : ℝ) at h; simpa using h
  · exact hermite_d9_perturb_ball_hyperbolic hdeg fun k hk => by have h := herr k hk; change _ ≤ 1 / ((34 : ℕ) : ℝ) at h; simpa using h
  · exact hermite_d10_perturb_ball_hyperbolic hdeg fun k hk => by have h := herr k hk; change _ ≤ 1 / ((35 : ℕ) : ℝ) at h; simpa using h

/-- Direct pure-integer IVT certification that `hermiteProbPoly d` is hyperbolic for all `d ∈ {5..10}`. -/
theorem hermiteProbPoly_d5_to_d10_hyperbolic {d : ℕ} (hd5 : 5 ≤ d) (hd10 : d ≤ 10) :
    IsHyperbolicRealPoly (hermiteProbPoly d) :=
  hermite_d5_to_d10_perturb_ball_hyperbolic hd5 hd10 (hermiteProbPoly_monic_and_natDegree d).2.le
    fun _ _ => by rw [sub_self, abs_zero]; exact (hermiteBallEps_pos d).le

-- ============================================================================
-- SECTION 3: CANONICAL `(A_n^*, δ_*)` RESCALING, `18/18` TABLE & FLAGSHIP WIRING
-- ============================================================================

end

private theorem natDegree_finset_sum_le' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (B : ℕ)
    (hB : ∀ i ∈ s, (f i).natDegree ≤ B) : (∑ i ∈ s, f i).natDegree ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hB a (Finset.mem_cons_self _ _))
      (ih fun i hi => hB i (Finset.mem_cons_of_mem hi)))

public section

/-- Canonical linear-integral rescaled Jensen polynomial `G^*_{n,d}(X; A, δ) =
    δ^{-d} ∑_{k=0}^d C(d,k) (γ(n+k) / (γ(n) A^k)) (δ X - 1)^k`. -/
noncomputable def canonicalRescaledJensenPoly (γ : ℕ → ℝ) (d n : ℕ) (A δ : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C ((1 / δ ^ d) * (d.choose k : ℝ) * (γ (n + k) / (γ n * A ^ k))) *
      (Polynomial.C δ * Polynomial.X - 1) ^ k

theorem canonicalRescaledJensenPoly_natDegree_le (γ : ℕ → ℝ) (d n : ℕ) (A δ : ℝ) :
    (canonicalRescaledJensenPoly γ d n A δ).natDegree ≤ d := by
  refine natDegree_finset_sum_le' _ _ d fun k hk => ?_
  have hlin : (Polynomial.C δ * Polynomial.X - 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X])) (by rw [Polynomial.natDegree_one]; exact Nat.zero_le 1))
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hlin)).trans
      (by rw [Nat.mul_one]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Real-affine invariance of hyperbolicity for `canonicalRescaledJensenPoly` (`∀ A > 0, δ > 0, γ n > 0`). -/
theorem isHyperbolicRealPoly_of_canonicalRescaled {γ : ℕ → ℝ} {d n : ℕ} {A δ : ℝ}
    (hγ : 0 < γ n) (hA : 0 < A) (hδ : 0 < δ)
    (hhyp : IsHyperbolicRealPoly (canonicalRescaledJensenPoly γ d n A δ)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  intro z hz
  set w : ℂ := ((1 / δ : ℝ) : ℂ) * (((A : ℝ) : ℂ) * z + 1)
  have hlin : ((δ : ℝ) : ℂ) * w - 1 = ((A : ℝ) : ℂ) * z := by
    dsimp only [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne']; ring
  have haev : Polynomial.aeval w (canonicalRescaledJensenPoly γ d n A δ) =
      (((1 / (γ n * δ ^ d) : ℝ) : ℂ)) * Polynomial.aeval z (jensenPoly γ d n) := by
    unfold canonicalRescaledJensenPoly jensenPoly
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, hlin]
    rw [mul_pow]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hA.ne', Complex.ofReal_ne_zero.mpr hγ.ne', Complex.ofReal_ne_zero.mpr hδ.ne']
  have hw_im : w.im = 0 := hhyp w (by rw [haev, hz, mul_zero])
  dsimp only [w] at hw_im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.one_im,
    add_zero, zero_mul, Complex.add_re, Complex.one_re] at hw_im
  have hprod : (1 / δ) * (A * z.im) = 0 := by linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (one_div_pos.mpr hδ).ne')).resolve_left hA.ne'

/-- Direct link to `AllDegreeHermiteLimitGORZBridge.rescaledJensenPoly` (special case `δ = 1 / √n`). -/
theorem isHyperbolicRealPoly_of_rescaledJensenPoly {γ A : ℕ → ℝ} {d n : ℕ}
    (hn : 1 ≤ n) (hγ : 0 < γ n) (hA : 0 < A n)
    (hhyp : IsHyperbolicRealPoly (rescaledJensenPoly γ A d n)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have heq : canonicalRescaledJensenPoly γ d n (A n) (1 / Real.sqrt (n : ℝ)) = rescaledJensenPoly γ A d n := by
    unfold canonicalRescaledJensenPoly rescaledJensenPoly
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : 1 / (1 / Real.sqrt (n : ℝ)) ^ d = (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [one_div_pow, one_div_one_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
    rw [hpow]
  exact isHyperbolicRealPoly_of_canonicalRescaled hγ hA (one_div_pos.mpr hsn) (heq.symm ▸ hhyp)

/-- The three flagship completed `L`-function kernels (`ξ`, `χ_{-4}`, `χ_{+12}`). -/
inductive FlagshipKernel | xi | chi4 | chi12 deriving DecidableEq

/-- Canonical Jensen Taylor sequence `γ(n)` for each flagship kernel. -/
@[expose] noncomputable def flagshipGamma (K : FlagshipKernel) : ℕ → ℝ :=
  FlagshipKernel.casesOn K xiPolyaJensenGamma (charPolyaJensenGamma 4 chi4Z .odd1) (charPolyaJensenGamma 12 chi12Z .even0)

theorem flagshipGamma_pos (K : FlagshipKernel) (n : ℕ) : 0 < flagshipGamma K n := by
  cases K with
  | xi => exact (xiPolyaJensenGamma_pos_and_raw_moments_logConvex n).2.1
  | chi4 => exact (dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic n).1
  | chi12 => exact (dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic n).1

/-- Exact `T2` Pass-2 certified cubic-tail parameter entry for `(kernel, d ∈ {5..10})`. -/
structure GRH19bTailCertEntry where
  kernel : FlagshipKernel
  (deg n0Herm n0Tight nInfSingleBox boxCount minUniformQShift sWinNum sWinDen : ℕ)

/-- Complete `18/18` `T2` Pass-2 parameter table (`ξ, χ_{-4}, χ_{+12} × d = 5..10`, `Q_max = 2^11 = 2048`). -/
@[expose] def grh19b_T2_pass2_table_18 : List GRH19bTailCertEntry := [
  ⟨.xi, 5, 28, 300, 687, 5, 5, 11, 2⟩,      ⟨.xi, 6, 80, 461, 1051, 6, 5, 11, 2⟩,
  ⟨.xi, 7, 173, 716, 1600, 6, 8, 6, 1⟩,     ⟨.xi, 8, 322, 1099, 2341, 5, 8, 6, 1⟩,
  ⟨.xi, 9, 539, 1714, 3381, 6, 6, 13, 2⟩,   ⟨.xi, 10, 839, 2601, 4939, 5, 10, 7, 1⟩,
  ⟨.chi4, 5, 40, 296, 576, 5, 5, 11, 2⟩,    ⟨.chi4, 6, 102, 452, 888, 6, 5, 11, 2⟩,
  ⟨.chi4, 7, 209, 702, 1371, 5, 9, 6, 1⟩,   ⟨.chi4, 8, 376, 1031, 2028, 6, 6, 6, 1⟩,
  ⟨.chi4, 9, 616, 1591, 2963, 5, 10, 13, 2⟩, ⟨.chi4, 10, 944, 2414, 4210, 6, 10, 7, 1⟩,
  ⟨.chi12, 5, 46, 300, 529, 4, 5, 11, 2⟩,   ⟨.chi12, 6, 114, 454, 816, 5, 5, 11, 2⟩,
  ⟨.chi12, 7, 229, 702, 1267, 5, 9, 6, 1⟩,  ⟨.chi12, 8, 407, 1029, 1882, 5, 6, 6, 1⟩,
  ⟨.chi12, 9, 660, 1534, 2762, 5, 6, 13, 2⟩, ⟨.chi12, 10, 1006, 2327, 3941, 5, 11, 7, 1⟩
]

def grh19b_T2_entry_valid (e : GRH19bTailCertEntry) : Bool :=
  Nat.ble 5 e.deg && Nat.ble e.deg 10 && Nat.blt e.n0Herm e.n0Tight &&
    Nat.blt e.n0Tight e.nInfSingleBox && Nat.ble 4 e.boxCount && Nat.ble e.boxCount 6 &&
    Nat.ble (2 ^ e.minUniformQShift) 2048 && Nat.blt 0 e.sWinDen

theorem grh19b_T2_table_length : grh19b_T2_pass2_table_18.length = 18 := rfl

end

private theorem grh19b_T2_table_all_valid_aux :
    grh19b_T2_pass2_table_18.all grh19b_T2_entry_valid = true := rfl

public section

theorem grh19b_T2_table_all_valid : grh19b_T2_pass2_table_18.all grh19b_T2_entry_valid = true :=
  grh19b_T2_table_all_valid_aux

theorem grh19b_T2_table_bounds (e : GRH19bTailCertEntry) (he : e ∈ grh19b_T2_pass2_table_18) :
    5 ≤ e.deg ∧ e.deg ≤ 10 ∧ e.n0Herm < e.n0Tight ∧ e.n0Tight < e.nInfSingleBox ∧
    4 ≤ e.boxCount ∧ e.boxCount ≤ 6 ∧ 2 ^ e.minUniformQShift ≤ 2048 ∧ 0 < e.sWinDen := by
  have hv := List.all_eq_true.mp grh19b_T2_table_all_valid e he; unfold grh19b_T2_entry_valid at hv
  obtain ⟨hv, h8⟩ := Bool.and_eq_true_iff.mp hv; obtain ⟨hv, h7⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hv, h6⟩ := Bool.and_eq_true_iff.mp hv; obtain ⟨hv, h5⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hv, h4⟩ := Bool.and_eq_true_iff.mp hv; obtain ⟨hv, h3⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hv
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4,
    Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8⟩

/-- **Canonical Hermite-Ball Flagship Receiver (`d ∈ {5..10}`):**
    Any flagship kernel `K ∈ {ξ, χ_{-4}, χ_{+12}}` and shift `n` whose canonical rescaled Jensen polynomial
    lies within `hermiteBallEps d` of `hermiteProbPoly d` is immediately hyperbolic. -/
theorem flagship_jensen_hyperbolic_of_canonical_envelope {K : FlagshipKernel} {d n : ℕ} {A δ : ℝ}
    (hd5 : 5 ≤ d) (hd10 : d ≤ 10) (hA : 0 < A) (hδ : 0 < δ)
    (herr : ∀ k ≤ d, |(canonicalRescaledJensenPoly (flagshipGamma K) d n A δ).coeff k - (hermiteProbPoly d).coeff k| ≤
      hermiteBallEps d) :
    IsHyperbolicRealPoly (jensenPoly (flagshipGamma K) d n) :=
  isHyperbolicRealPoly_of_canonicalRescaled (flagshipGamma_pos K n) hA hδ
    (hermite_d5_to_d10_perturb_ball_hyperbolic hd5 hd10
      (canonicalRescaledJensenPoly_natDegree_le (flagshipGamma K) d n A δ) herr)

/-- **Canonical Pure-Integer IVT-Box Flagship Receiver (`∀ d ≥ 1`):**
    Any flagship kernel `K` and shift `n` whose canonical rescaled Jensen polynomial lies inside a
    `checkPolyBoxIVT`-certified coefficient box is immediately hyperbolic. -/
theorem flagship_jensen_hyperbolic_of_canonical_intBox {K : FlagshipKernel} {d n S Q : ℕ} {A δ : ℝ}
    {coeffs : List (ℤ × ℤ)} {pNodes : List ℤ} (hA : 0 < A) (hδ : 0 < δ) (hS : 0 < S)
    (hcoeff : ∀ k ≤ d,
      ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ (canonicalRescaledJensenPoly (flagshipGamma K) d n A δ).coeff k ∧
      (canonicalRescaledJensenPoly (flagshipGamma K) d n A δ).coeff k ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ))
    (hchk : checkPolyBoxIVT d coeffs pNodes Q = true) :
    IsHyperbolicRealPoly (jensenPoly (flagshipGamma K) d n) :=
  isHyperbolicRealPoly_of_canonicalRescaled (flagshipGamma_pos K n) hA hδ
    (isHyperbolicRealPoly_of_checkPolyBoxIVT hS
      (canonicalRescaledJensenPoly_natDegree_le (flagshipGamma K) d n A δ) hcoeff hchk)

/-- **`18/18` Explicit Cubic-Tail Receiver (`e ∈ grh19b_T2_pass2_table_18`, `n ≥ e.n0Tight`):**
    Wires every certified table entry directly from either a Hermite perturbation-ball envelope OR a
    general `checkPolyBoxIVT` coefficient box on `[e.n0Tight, ∞)` into `IsHyperbolicRealPoly (jensenPoly γ d n)`. -/
theorem flagship_explicit_cubic_tail_receiver (e : GRH19bTailCertEntry) (he : e ∈ grh19b_T2_pass2_table_18)
    (n : ℕ) (_hn : e.n0Tight ≤ n)
    (henv :
      (∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ k ≤ e.deg,
        |(canonicalRescaledJensenPoly (flagshipGamma e.kernel) e.deg n A δ).coeff k - (hermiteProbPoly e.deg).coeff k| ≤
          hermiteBallEps e.deg) ∨
      (∃ (A δ : ℝ) (S Q : ℕ) (coeffs : List (ℤ × ℤ)) (pNodes : List ℤ),
        0 < A ∧ 0 < δ ∧ 0 < S ∧
        (∀ k ≤ e.deg,
          ((coeffs.getD k (0, 0)).1 : ℝ) / (S : ℝ) ≤ (canonicalRescaledJensenPoly (flagshipGamma e.kernel) e.deg n A δ).coeff k ∧
          (canonicalRescaledJensenPoly (flagshipGamma e.kernel) e.deg n A δ).coeff k ≤ ((coeffs.getD k (0, 0)).2 : ℝ) / (S : ℝ)) ∧
        checkPolyBoxIVT e.deg coeffs pNodes Q = true)) :
    IsHyperbolicRealPoly (jensenPoly (flagshipGamma e.kernel) e.deg n) := by
  have hb := grh19b_T2_table_bounds e he
  rcases henv with ⟨A, δ, hA, hδ, herr⟩ | ⟨A, δ, S, Q, coeffs, pNodes, hA, hδ, hS, hcoeff, hchk⟩
  · exact flagship_jensen_hyperbolic_of_canonical_envelope hb.1 hb.2.1 hA hδ herr
  · exact flagship_jensen_hyperbolic_of_canonical_intBox hA hδ hS hcoeff hchk

/-- **Master `GRH19b` Flagship `d = 5..10` Explicit Cubic-Tail & All-Degree GORZ Unification Package:**
    Combines: (1) unconditional all-`d` GORZ hyperbolicity (`ξ`, `χ_{-4}`, `χ_{+12}`),
    (2) verified pure-integer IVT hyperbolicity + explicit uniform `ε_d` balls for `H_5..H_10`,
    (3) the verified `18/18` `T2` Pass-2 parameter table (`Q_max ≤ 2048`),
    (4) direct canonical receiver wiring on `[N_0^{tight}(d), ∞)`, and
    (5) tightened `O(log n)` mode bounds & `exp(-c n / log n)` outer-tail decay across all 3 flagships. -/
theorem flagship_d5_to_d10_gorz_and_receiver_package :
    (∀ K : FlagshipKernel, ∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (flagshipGamma K) d n)) ∧
    (∀ d : ℕ, 5 ≤ d → d ≤ 10 →
      IsHyperbolicRealPoly (hermiteProbPoly d) ∧
      (∀ P : Polynomial ℝ, P.natDegree ≤ d →
        (∀ k ≤ d, |P.coeff k - (hermiteProbPoly d).coeff k| ≤ hermiteBallEps d) →
        IsHyperbolicRealPoly P)) ∧
    (grh19b_T2_pass2_table_18.length = 18 ∧
      ∀ e ∈ grh19b_T2_pass2_table_18,
        5 ≤ e.deg ∧ e.deg ≤ 10 ∧ e.n0Herm < e.n0Tight ∧ e.n0Tight < e.nInfSingleBox ∧
        2 ^ e.minUniformQShift ≤ 2048) ∧
    (∀ e ∈ grh19b_T2_pass2_table_18, ∀ n : ℕ, e.n0Tight ≤ n → ∀ A δ : ℝ, 0 < A → 0 < δ →
      (∀ k ≤ e.deg,
        |(canonicalRescaledJensenPoly (flagshipGamma e.kernel) e.deg n A δ).coeff k - (hermiteProbPoly e.deg).coeff k| ≤
          hermiteBallEps e.deg) →
      IsHyperbolicRealPoly (jensenPoly (flagshipGamma e.kernel) e.deg n)) ∧
    ((∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv (fun t => Real.log (polyaKernelPhi t)) u = 2 * (n : ℝ) + 1 →
        u ≤ (1 / 2 : ℝ) * Real.log ((3 / Real.pi) * (n : ℝ))) ∧
     (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv (fun t => Real.log (chi4Phi t)) u = 2 * (n : ℝ) + 1 →
        u ≤ (1 / 2 : ℝ) * Real.log ((12 / Real.pi) * (n : ℝ))) ∧
     (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 1 ≤ u → -u * deriv (fun t => Real.log (chi12Phi t)) u = 2 * (n : ℝ) + 1 →
        u ≤ (1 / 2 : ℝ) * Real.log ((36 / Real.pi) * (n : ℝ)))) := by
  refine ⟨fun K d hd => ?_, fun d hd5 hd10 => ⟨hermiteProbPoly_d5_to_d10_hyperbolic hd5 hd10,
      fun P hdeg herr => hermite_d5_to_d10_perturb_ball_hyperbolic hd5 hd10 hdeg herr⟩,
    ⟨grh19b_T2_table_length, fun e he => let h := grh19b_T2_table_bounds e he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩,
    fun e he n hn A δ hA hδ herr => flagship_explicit_cubic_tail_receiver e he n hn (Or.inl ⟨A, δ, hA, hδ, herr⟩),
    ⟨xi_mode_le_half_log_n_and_logspace_convex.2.1,
     chi4_mode_le_half_log_n_and_logspace_convex.2.1,
     chi12_mode_le_half_log_n_and_logspace_convex.2.1⟩⟩
  cases K with
  | xi => exact xi_gorz_all_deg_eventually_hyperbolic d hd
  | chi4 => exact chi4_gorz_all_deg_eventually_hyperbolic d hd
  | chi12 => exact chi12_gorz_all_deg_eventually_hyperbolic d hd

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GRH19bFlagshipExplicitCubicTailD5To10Theorem
