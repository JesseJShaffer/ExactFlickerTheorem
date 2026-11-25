module

public import RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem
public import RiemannHypothesis.Research.XiQuarticPrefixBands1To59
public import RiemannHypothesis.Research.XiQuarticPrefixBands60To99
public import RiemannHypothesis.Research.XiQuarticPrefixBands100To139
public import RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNQuarticJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticPrefixBands1To59
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticPrefixBands60To99
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticPrefixBands100To139
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem

@[expose] public section

/-- **`GRH18` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY
    THEOREM FOR RIEMANN `ξ(s)`):**
    For EVERY natural number `n : ℕ`, the degree-4 Pólya–Jensen polynomial `J^{4,n}_ξ(X)` of
    the completed Riemann zeta function `ξ(s)` is unconditionally hyperbolic (all 4 real roots).
    Combines:
    - `n = 0`: `GRH12c` certified row-0 degree-4 hyperbolicity (`XiRow0Deg4To8JensenTheorem`);
    - `1 ≤ n ≤ 59`: THREE certified `P36` 3-point bands `Q1 (1..19)` (unshifted),
      `Q2 (20..39, S0=25)`, `Q3 (40..59, S0=40)`;
    - `60 ≤ n ≤ 99`: TWO certified fused `e^{S0}`-shifted `P36` 3-point bands
      `Q4 (60..79, S0=52)`, `Q5 (80..99, S0=64)`;
    - `100 ≤ n ≤ 139`: TWO certified fused `e^{S0}`-shifted `P36` 3-point bands
      `Q6 (100..119, S0=74)`, `Q7 (120..139, S0=84)`;
    - `140 ≤ n`: unconditional two-sided `V_3` quartic bridge + 8.3×-sharpened Brascamp–Lieb +
      4th-moment envelope + matched-`9y` boosted MGF across 25 zero-gap analytic regimes
      covering ALL `n ≥ 140` to `∞`. -/
theorem xi_all_n_deg4_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  rcases n with _ | m
  · exact xi_deg4_jensen_hyperbolic_row0
  · by_cases h59 : m + 1 ≤ 59
    · exact xi_prefix_1_to_59_deg4_jensen_hyperbolic (m + 1) (Nat.succ_pos m) h59
    · by_cases h99 : m + 1 ≤ 99
      · exact xi_prefix_60_to_99_deg4_jensen_hyperbolic (m + 1) (by linarith) h99
      · by_cases h139 : m + 1 ≤ 139
        · exact xi_prefix_100_to_139_deg4_jensen_hyperbolic (m + 1) (by linarith) h139
        · exact xi_all_n_ge_140_deg4_jensen_hyperbolic (m + 1) (by linarith)

end

#print axioms xi_all_n_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNQuarticJensenTheorem
