module

public import Topologies.EuclideanFractionSignatures
public import RiemannHypothesis.Research.GRH19bStieltjesJacobi.StieltjesWeylTransfer
public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalJacobiCharpoly
public import RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1
@[expose] public section
open Topologies.EuclideanFractionSignatures V331 V338
open Polynomial
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

theorem uniform_all_degree_weyl_cubic_threshold {d n : ℕ} (hd : 2 ≤ d) (hn : d^3 ≤ n) :
    ((d : ℝ) - 2) / Real.sqrt n + 2 * (d * Real.sqrt d / (4 * (n : ℝ))) <
      1 / Real.sqrt d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (d : ℝ)^3 ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < d := by linarith
  have hnp : (0 : ℝ) < n := (by positivity : 0 < (d : ℝ)^3).trans_le hn'
  have hs : (d : ℝ) * Real.sqrt d ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hp.le]
    linarith
  have he : (d : ℝ) * Real.sqrt d / (4*n) ≤ 1 / (4 * Real.sqrt n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg n)
    rw [Real.mul_self_sqrt hnp.le] at h
    linarith
  calc
    _ ≤ ((d : ℝ) - 2) / Real.sqrt n + 2 * (1 / (4 * Real.sqrt n)) := by linarith
    _ = ((d : ℝ) - 3/2) / Real.sqrt n := by ring
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [Real.sqrt_pos.2 hp]

theorem diag_sharpness_alpha_three {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    ((d : ℝ) - 2) / Real.sqrt n < 1 / Real.sqrt d ↔ ((d : ℝ) - 2)^2 * d < n := by
  have hp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (0 : ℝ) < d := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
      ← sq_lt_sq₀ (mul_nonneg (sub_nonneg.mpr hp) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hp'.le, Real.sq_sqrt hn'.le]

theorem jensen_of_uniform_cubic_weyl {γ : ℕ → ℝ} {d n : ℕ} {c α β : ℝ}
    (hc : c ≠ 0) (hα : α ≠ 0) (hd : 2 ≤ d) (hn : d^3 ≤ n) (D E : ℕ → ℝ)
    (heq : tschirnhausNormalize (C c * jensenPoly γ d n) d α β = (jacobiMat D E d).charpoly)
    (hD : ∀ i < d, |D i - diagH i| ≤ ((d : ℝ)-2) / Real.sqrt n)
    (hE : ∀ i, i+1 < d → |E i - offH i| ≤ d * Real.sqrt d / (4 * (n : ℝ))) :
    IsHyperbolicRealPoly (jensenPoly γ d n) :=
  jensen_of_weyl hc hα hd D E heq (by positivity) hD hE
    (uniform_all_degree_weyl_cubic_threshold hd hn)

/-- Decimal enclosure test with the exact denominator of the cell. -/
theorem radix_weyl_test {d m R S : ℕ} (hd : 2 ≤ d)
    (h : d * (R + 2*S)^2 < ((radixAnchor 10 (by norm_num)).prod m)^2) :
    (R : ℝ)/10^m + 2 * (S / (10:ℝ)^m) < 1 / Real.sqrt d := by
  rw [radixAnchor_prod] at h
  have hp : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  have h' : (d : ℝ) * (R + 2*(S : ℝ))^2 < ((10:ℝ)^m)^2 := by exact_mod_cast h
  rw [← mul_div_assoc, ← add_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
      ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hp.le, mul_comm]
  exact h'

end
end ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1
