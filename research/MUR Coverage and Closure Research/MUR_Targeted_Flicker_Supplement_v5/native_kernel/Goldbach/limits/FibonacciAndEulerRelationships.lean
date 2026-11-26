module

public import Goldbach.limits.PureNDyadicPrimeSupply
public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate
public import ExactSpecies.Catalan.CatalanWeightingFunctions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.limits.FibonacciAndEulerRelationships

@[expose] public section

/-- Bilateral Goldbach Catalan convolution sum `∑_{r=1}^{M-3} w_G(M - r) * w_G(M + r)` in `ℚ`. -/
def bilateralCatalanGoldbachSum (M : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc 1 (M - 3),
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M - r) *
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M + r)

theorem bilateralCatalanGoldbach_term_sign_uniform {M r : ℕ}
    (hr : r < M) (hOdd : (M - r) % 2 = 1) :
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M - r) *
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ (M + r) =
      (if M % 2 = 0 then (-1 : ℚ) else 1) /
        ((((M - r : ℕ) : ℚ) ^ 2) * (((M + r : ℕ) : ℚ) ^ 2)) := by
  have hsub : M - r + r = M := Nat.sub_add_cancel (le_of_lt hr)
  have href : 2 * M - (M - r) = M + r := Nat.sub_eq_of_eq_add (by linarith)
  have hmul :=
    ExactSpecies.Catalan.CatalanWeightingFunctions.catalanWeightQ_reflected_goldbach_mul
      (M := M) (a := M - r) (by linarith) hOdd
  rw [href] at hmul
  rw [hmul]
  rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
  · simp [hm0]
  · simp [hm1]

end
end ExactFlickerTheorem.Goldbach.limits.FibonacciAndEulerRelationships
