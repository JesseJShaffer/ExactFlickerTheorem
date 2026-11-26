module

public import RiemannHypothesis.Research.Chi12QuarticPrefixBands0To59
public import RiemannHypothesis.Research.Chi12QuarticPrefixBands60To119
public import RiemannHypothesis.Research.Chi12AllNGe120QuarticTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNQuarticJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticPrefixBands0To59
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticPrefixBands60To119
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNGe120QuarticTailTheorem

@[expose] public section

/-- **`GRH17b` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY
    THEOREM FOR `L(s, χ_{+12})`):**
    For EVERY natural number `n : ℕ`, the degree-4 Dirichlet–Pólya Jensen polynomial
    `J^{4,n}_{χ_{+12}}(X)` of the primitive even composite-conductor character
    `χ_{+12} = χ_{-3} · χ_{-4}` (`d = +12`) is unconditionally hyperbolic (all 4 real roots).
    Combines:
    - `0 ≤ n ≤ 59`: THREE certified `P36` 3-point bands `Q1 (0..19)`, `Q2 (20..39)`, `Q3 (40..59)`;
    - `60 ≤ n ≤ 119`: THREE certified `wide512` `P36` 3-point bands `Q4 (60..79)`, `Q5 (80..99)`,
      and `e^{11}`-shifted `Q6 (100..119)`;
    - `120 ≤ n`: unconditional linear-in-`(V2, V3, V4)` 3-point quartic bridge + 4th-moment
      Brascamp–Lieb + exact `u_*`-root `h_n` infimum + global tangent-convexity `V_3` bound
      across 16 zero-gap analytic regimes covering ALL `n ≥ 120` to `∞`. -/
theorem chi12_all_n_deg4_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  by_cases h59 : n ≤ 59
  · exact chi12_prefix_0_to_59_deg4_jensen_hyperbolic n h59
  · by_cases h119 : n ≤ 119
    · exact chi12_prefix_60_to_119_deg4_jensen_hyperbolic n (by linarith) h119
    · exact chi12_all_n_ge_120_deg4_jensen_hyperbolic n (by linarith)

end

#print axioms chi12_all_n_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNQuarticJensenTheorem
