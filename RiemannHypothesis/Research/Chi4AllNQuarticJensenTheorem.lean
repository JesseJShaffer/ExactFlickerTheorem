module

public import RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem
public import RiemannHypothesis.Research.Chi4QuarticPrefixBands1To59
public import RiemannHypothesis.Research.Chi4QuarticPrefixBands60To99
public import RiemannHypothesis.Research.Chi4QuarticPrefixBands100To119
public import RiemannHypothesis.Research.Chi4AllNGe120QuarticTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNQuarticJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticPrefixBands1To59
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticPrefixBands60To99
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticPrefixBands100To119
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNGe120QuarticTailTheorem

@[expose] public section

/-- **`GRH18b` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY
    THEOREM FOR `L(s, χ_{-4})`):**
    For EVERY natural number `n : ℕ`, the degree-4 Dirichlet–Pólya Jensen polynomial
    `J^{4,n}_{χ_{-4}}(X)` of the primitive odd Dirichlet character `χ_{-4}` (Catalan/Leibniz
    `L`-function, conductor `4`) is unconditionally hyperbolic (all 4 real roots).
    Combines:
    - `n = 0`: `GRH12b` certified row-0 degree-4 hyperbolicity (`Chi4Row0Deg4To8JensenTheorem`);
    - `1 ≤ n ≤ 59`: THREE certified `P36` 3-point bands `Q1 (1..19)` (unshifted) and
      `Q2 (20..39)`, `Q3 (40..59)` (`wide512`);
    - `60 ≤ n ≤ 99`: TWO certified `e^{S0}`-shifted `wide512` `P36` 3-point bands
      `Q4 (60..79, S0=10)`, `Q5 (80..99, S0=14)`;
    - `100 ≤ n ≤ 119`: certified `e^{S0}`-shifted `wide512` `P36` 3-point band
      `Q6 (100..119, S0=17)`;
    - `120 ≤ n`: unconditional two-sided `V_3` quartic bridge + sharpened Brascamp–Lieb +
      4th-moment envelope + boosted MGF across 17 zero-gap analytic regimes covering ALL
      `n ≥ 120` to `∞`. -/
theorem chi4_all_n_deg4_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  rcases n with _ | m
  · exact chi4_deg4_jensen_hyperbolic_row0
  · by_cases h59 : m + 1 ≤ 59
    · exact chi4_prefix_1_to_59_deg4_jensen_hyperbolic (m + 1) (Nat.succ_pos m) h59
    · by_cases h99 : m + 1 ≤ 99
      · exact chi4_prefix_60_to_99_deg4_jensen_hyperbolic (m + 1) (by linarith) h99
      · by_cases h119 : m + 1 ≤ 119
        · exact chi4_prefix_100_to_119_deg4_jensen_hyperbolic (m + 1) (by linarith) h119
        · exact chi4_all_n_ge_120_deg4_jensen_hyperbolic (m + 1) (by linarith)

end

#print axioms chi4_all_n_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNQuarticJensenTheorem
