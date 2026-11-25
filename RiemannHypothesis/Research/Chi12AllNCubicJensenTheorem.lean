module

public import RiemannHypothesis.Research.Chi12PrefixBands0To49
public import RiemannHypothesis.Research.Chi12AllNGe50CubicTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNCubicJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12PrefixBands0To49
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNGe50CubicTailTheorem

@[expose] public section

/-- **`GRH16` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR `L(s, χ_{+12})`):**
    For EVERY natural number `n : ℕ`, the degree-3 Dirichlet–Pólya Jensen polynomial
    `J^{3,n}_{χ_{+12}}(X)` of the first even primitive composite-conductor character
    `χ_{+12} = χ_{-3} · χ_{-4}` (`d = +12`) is unconditionally hyperbolic (all 3 roots real).
    Combines:
    - `0 ≤ n ≤ 49`: TWO certified `P36` single-pass bands `C1 (0..24)` & `C2 (25..49)`
      (`chi12_prefix_0_to_49_deg3_jensen_hyperbolic`),
    - `50 ≤ n`: unconditional Cramér–Rao (`C_CR = 2`) + Brascamp–Lieb + MGF tail
      (`chi12_all_n_ge_50_deg3_jensen_hyperbolic`). -/
theorem chi12_all_n_deg3_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 3 n) := by
  by_cases h49 : n ≤ 49
  · exact chi12_prefix_0_to_49_deg3_jensen_hyperbolic n h49
  · exact chi12_all_n_ge_50_deg3_jensen_hyperbolic n (by linarith)

end

#print axioms chi12_all_n_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNCubicJensenTheorem
