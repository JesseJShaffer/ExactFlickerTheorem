module

public import RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
public import RiemannHypothesis.Research.Chi4PrefixBands1To34
public import RiemannHypothesis.Research.Chi4PrefixBands35To74
public import RiemannHypothesis.Research.Chi4AllNGe75CubicTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNCubicJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4PrefixBands1To34
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4PrefixBands35To74
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNGe75CubicTailTheorem

@[expose] public section

/-- **`GRH10` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR `L(s, χ_{-4})`):**
    For EVERY natural number `n : ℕ`, the degree-3 Jensen polynomial `J^{3,n}_{χ_{-4}}(X)`
    of the Dirichlet `L`-function `L(s, χ_{-4})` is unconditionally hyperbolic (all 3 roots real).
    Combines:
    - `n = 0`: certified `P12` enclosure (`chi4_deg3_jensen_hyperbolic_row0`),
    - `1 ≤ n ≤ 34`: certified `P36` single-pass bands `B1`, `B2` (`chi4_prefix_1_to_34_deg3_jensen_hyperbolic`),
    - `35 ≤ n ≤ 74`: certified `P36` single-pass bands `B3`, `B4` (`chi4_prefix_35_to_74_deg3_jensen_hyperbolic`),
    - `75 ≤ n`: unconditional Cramér–Rao + Brascamp–Lieb + MGF tail (`chi4_all_n_ge_75_deg3_jensen_hyperbolic`). -/
theorem chi4_all_n_deg3_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) := by
  by_cases h0 : n = 0
  · subst h0
    exact chi4_deg3_jensen_hyperbolic_row0
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    by_cases h34 : n ≤ 34
    · exact chi4_prefix_1_to_34_deg3_jensen_hyperbolic n h1 h34
    · by_cases h74 : n ≤ 74
      · exact chi4_prefix_35_to_74_deg3_jensen_hyperbolic n (by linarith) h74
      · exact chi4_all_n_ge_75_deg3_jensen_hyperbolic n (by linarith)

end

#print axioms chi4_all_n_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNCubicJensenTheorem
