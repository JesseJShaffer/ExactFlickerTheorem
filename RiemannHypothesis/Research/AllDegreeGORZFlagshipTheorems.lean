module

public import RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine
public import RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
public import RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
public import RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems

open Complex Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.CertifiedHeegner163AndHardDiscriminants
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaLogDeriv4Decomposition
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.XiLogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelCalculusPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.LogConcaveKernelConcentrationEngine

@[expose] public section

/-!
# `GRH19b.2b` (Option A): Unconditional All-Degree (`∀ d ≥ 1`) Griffin–Ono–Rolen–Zagier (GORZ) Flagship Theorems

Proves unconditionally, for EVERY degree `d ≥ 1`, that there exists `N₀ : ℕ` such that for all
`n ≥ N₀`, the degree-`d` shift-`n` Jensen polynomial `jensenPoly γ d n` is hyperbolic (all roots
real) for ALL THREE flagship completed `L`-functions:
1. **Riemann `ξ(s)` (`xiPolyaJensenGamma`)** — Griffin–Ono–Rolen–Zagier (PNAS 2019), fully formalized in Lean 4!
2. **Dirichlet `L(s, χ_{-4})` (`charPolyaJensenGamma 4 chi4Z .odd1`)** — first odd real primitive Dirichlet character!
3. **Composite Dirichlet `L(s, χ_{+12})` (`charPolyaJensenGamma 12 chi12Z .even0`)** — first composite even real primitive Dirichlet character!

**Honest Scope Note:** This closes the analytic asymptotic tail (`∀ d ≥ 1, ∃ N₀(d), ∀ n ≥ N₀(d)`)
unconditionally across ALL degrees simultaneously. Full RH/GRH via Pólya–Jensen (`GRH7`) additionally
requires the finite prefix `0 ≤ n < N₀(d)` (in particular row `n = 0` for all `d ≥ 9`).
-/

/-- **`GRH19b.3` (Unconditional All-Degree GORZ Theorem for Riemann `ξ(s)`):**
    For EVERY degree `d ≥ 1`, there exists `N₀ : ℕ` such that for ALL `n ≥ N₀`,
    `IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n)`! -/
theorem xi_gorz_all_deg_eventually_hyperbolic (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n) := by
  have hpos_all := polyaKernelPhi_pos_even_and_zero_derivs
  have hres := logConcave_expCurvature_kernel_gorz (Φ := polyaKernelPhi)
    (c_lo := 4 * Real.pi) (C_1 := 8) (C_hi := 35)
    (by positivity) (by norm_num) (by norm_num)
    (fun u _ => hpos_all.2.1 u)
    (fun u _ => ((hpos_all.2.2.1 u).log (hpos_all.2.1 u).ne').differentiableAt.hasDerivAt)
    (fun u hu => (hasDerivAt_log_polyaKernelPhi_chain (by linarith : -(1 / 10 : ℝ) < u)).1)
    hpos_all.2.2.2.2.1
    (fun u hu => (xi_logDeriv2_sandwich hu).2.2.2.1)
    (fun u hu => (xi_logDeriv2_sandwich hu).1)
    (fun u hu => by
      have h := (xi_logDeriv2_sandwich hu).2.2.2.2.1
      linarith [(abs_le.mp h).1])
    (fun u hu => by
      have h := (xi_logDeriv2_sandwich hu).2.2.2.2.2
      linarith [(abs_le.mp h).1])
    d hd
  have hγ : (fun n : ℕ => ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * polyaKernelPhi u) = xiPolyaJensenGamma :=
    funext fun _ => rfl
  rwa [hγ] at hres

/-- **`GRH19b.4` (Unconditional All-Degree GORZ Theorem for Odd Dirichlet `L(s, χ_{-4})`):**
    For EVERY degree `d ≥ 1`, there exists `N₀ : ℕ` such that for ALL `n ≥ N₀`,
    `IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n)`! -/
theorem chi4_gorz_all_deg_eventually_hyperbolic (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n) := by
  have h4 := certified_all_nine_heegner_discriminants.2.1
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h4.1 h4.2.1 h4.2.2.1 h4.2.2.2.1
    (Or.inr ⟨rfl, char4_char8_primitive_and_lifts.1.2.2.1⟩) (show chi4Z 1 = 1 from rfl)
    (fun _ ht => chi4_one_add_R_pos_all ht)
  have hgron := gronwall_logDeriv_exp_upper (L := fun t => Real.log (chi4Phi t)) (C_0 := 5) (by norm_num)
    (fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1)
    hchain_all.2.1
    (fun u hu => (chi4_logDeriv2_sandwich hu).2.1)
  have hres := logConcave_expCurvature_kernel_gorz (Φ := chi4Phi)
    (c_lo := Real.pi) (C_1 := 5 / 2) (C_hi := 10)
    Real.pi_pos (by norm_num) (by norm_num)
    (fun u hu => (hchain_all.1 u (by linarith)).1)
    (fun u hu => by
      have h : HasDerivAt (fun t => Real.log (chi4Phi t)) _ u := (hchain_all.1 u (by linarith)).2.2.1
      exact h.differentiableAt.hasDerivAt)
    (fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1)
    hchain_all.2.1
    (fun u hu => (chi4_logDeriv2_sandwich hu).2.2)
    (fun u hu => (chi4_logDeriv2_sandwich hu).1)
    hgron.1
    (fun u hu => by simpa [show (2 : ℝ) * 5 = 10 by norm_num] using hgron.2 u hu)
    d hd
  have hγ : (fun n : ℕ => ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) = charPolyaJensenGamma 4 chi4Z .odd1 :=
    funext fun _ => rfl
  rwa [hγ] at hres

/-- **`GRH19b.5` (Unconditional All-Degree GORZ Theorem for Even Composite `L(s, χ_{+12})`):**
    For EVERY degree `d ≥ 1`, there exists `N₀ : ℕ` such that for ALL `n ≥ N₀`,
    `IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n)`! -/
theorem chi12_gorz_all_deg_eventually_hyperbolic (d : ℕ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n) := by
  have h12c := certified_noSiegelZero_d12
  have h12p := char12EvenC_primitive_and_lift
  have hchain_all := hasDerivAt_log_charPolyaKernel_chain (by norm_num) h12c.1 h12c.2.1 h12c.2.2.1 h12c.2.2.2.1
    (Or.inl ⟨rfl, h12p.2.2.1⟩) (show chi12Z 1 = 1 from rfl)
    (fun _ ht => chi12_one_add_R_pos_all ht)
  have hgron := gronwall_logDeriv_exp_upper (L := fun t => Real.log (chi12Phi t)) (C_0 := 2) (by norm_num)
    (fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1)
    hchain_all.2.1
    (fun u hu => (chi12_logDeriv2_sandwich hu).2.1)
  have hres := logConcave_expCurvature_kernel_gorz (Φ := chi12Phi)
    (c_lo := Real.pi / 3) (C_1 := 1) (C_hi := 4)
    (by positivity) (by norm_num) (by norm_num)
    (fun u hu => (hchain_all.1 u (by linarith)).1)
    (fun u hu => by
      have h : HasDerivAt (fun t => Real.log (chi12Phi t)) _ u := (hchain_all.1 u (by linarith)).2.2.1
      exact h.differentiableAt.hasDerivAt)
    (fun u hu => (hchain_all.1 u (by linarith)).2.2.2.1)
    hchain_all.2.1
    (fun u hu => (chi12_logDeriv2_sandwich hu).2.2)
    (fun u hu => (chi12_logDeriv2_sandwich hu).1)
    (fun u hu => by simpa [show (2 : ℝ) / 2 = 1 by norm_num] using hgron.1 u hu)
    (fun u hu => by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hgron.2 u hu)
    d hd
  have hγ : (fun n : ℕ => ((Nat.factorial n : ℝ) / (Nat.factorial (2 * n) : ℝ)) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u) = charPolyaJensenGamma 12 chi12Z .even0 :=
    funext fun _ => rfl
  rwa [hγ] at hres

/-- **`GRH19b` Master Flagship Package:** Unifies all three unconditional all-degree (`∀ d ≥ 1`)
    Griffin–Ono–Rolen–Zagier asymptotic hyperbolicity theorems (`ξ`, `χ_{-4}`, `χ_{+12}`). -/
theorem grh19b_flagship_all_deg_gorz_package :
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d n)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d n)) :=
  ⟨xi_gorz_all_deg_eventually_hyperbolic,
   chi4_gorz_all_deg_eventually_hyperbolic,
   chi12_gorz_all_deg_eventually_hyperbolic⟩

end

#print axioms xi_gorz_all_deg_eventually_hyperbolic
#print axioms chi4_gorz_all_deg_eventually_hyperbolic
#print axioms chi12_gorz_all_deg_eventually_hyperbolic
#print axioms grh19b_flagship_all_deg_gorz_package

end ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeGORZFlagshipTheorems
