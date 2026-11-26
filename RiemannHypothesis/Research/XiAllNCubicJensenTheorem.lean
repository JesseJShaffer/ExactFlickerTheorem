module

public import RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
public import RiemannHypothesis.Research.XiPrefixBands1To49
public import RiemannHypothesis.Research.XiAllNGe50CubicTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNCubicJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.XiPrefixBands1To49
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe50CubicTailTheorem

@[expose] public section

/-- **`GRH15` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR RIEMANN `ξ(s)`):**
    For EVERY natural number `n : ℕ`, the degree-3 Riemann–Pólya Jensen polynomial `J^{3,n}_ξ(X)`
    is unconditionally hyperbolic (all 3 roots real). Combines:
    - `n = 0`: certified `P12` enclosure (`xi_deg3_jensen_hyperbolic_row0`),
    - `1 ≤ n ≤ 49`: TWO certified `P36` single-pass bands `X1 (1..24)` & `X2 (25..49)`
      (`xi_prefix_1_to_49_deg3_jensen_hyperbolic`),
    - `50 ≤ n`: unconditional Cramér–Rao + sharpened Brascamp–Lieb + matched-`9 y_n` MGF tail
      (`xi_all_n_ge_50_deg3_jensen_hyperbolic`). -/
theorem xi_all_n_deg3_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 n) := by
  by_cases h0 : n = 0
  · subst h0
    exact xi_deg3_jensen_hyperbolic_row0
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    by_cases h49 : n ≤ 49
    · exact xi_prefix_1_to_49_deg3_jensen_hyperbolic n h1 h49
    · exact xi_all_n_ge_50_deg3_jensen_hyperbolic n (by linarith)

end

#print axioms xi_all_n_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNCubicJensenTheorem
