module

public import Topologies.EuclideanFractionSignatures
public import RiemannHypothesis.Research.GRH19bStieltjesJacobi.StieltjesJacobiHyperbolicity
public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalJacobiCharpoly
public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalWeylPerturbation
public import RiemannHypothesis.Research.GRH19bJacobi.GRH19bUnconditionalAllDegreeClosure
public import RiemannHypothesis.Research.V331Promos.GRH19bAllDegreeRolleSturm
public import RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

public import RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V338
@[expose] public section
open Topologies.EuclideanFractionSignatures
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open V331 Polynomial
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

/-- Ordered movement and extremum signs on the same factorization. -/
theorem stieltjes_weyl_sign_preservation_of_bound
    {d : ℕ} (hd : 2 ≤ d) {P : Polynomial ℝ} (D E : ℕ → ℝ)
    (hP : P = (jacobiMat D E d).charpoly) {R S : ℝ} (hs : 0 ≤ S)
    (hD : ∀ i < d, |D i - diagH i| ≤ R)
    (hE : ∀ i, i+1 < d → |E i - offH i| ≤ S)
    (hsmall : R + 2*S < 1 / Real.sqrt d) :
    IsHyperbolicRealPoly P ∧
    (∀ i : Fin d, |ordered (jacobiMat_isHermitian D E d) i -
      ordered (jacobiMat_isHermitian diagH offH d) i| < 1 / Real.sqrt d) ∧
    ∀ x, heval (d-1) x = 0 → x^2 < 4*(d:ℝ)-2 ∧ 0 < heval d x * P.eval x := by
  subst P
  have hh := jacobiMat_isHermitian diagH offH d
  have hp := jacobiMat_isHermitian D E d
  have near (i : Fin d) : |ordered hp i - ordered hh i| < 1 / Real.sqrt d :=
    (weyl_sorted hh hp (M := R+2*S) (by
      rw [jacobi_difference]
      exact tridiag_weyl_bound _ _ hs hD hE) i).trans_lt hsmall
  refine ⟨(ordered_charpoly D E d).2.2.2, near, ?_⟩
  intro x hx
  have hr (y : ℝ) := (hermite_jacobi_charpoly d y).symm.trans (ordered_prod hh y)
  have hk : d-1+1 = d := Nat.sub_add_cancel (by linarith)
  have hkr : ((d-1:ℕ):ℝ)+1 = d := by exact_mod_cast hk
  refine ⟨by linarith only [rolle_ceiling hx,hkr],?_⟩
  rw [hr, ordered_prod hp, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro i _
  have hz : heval d (ordered hh i) = 0 := by
    rw [hr]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hg := adjacent_gap hx (r := ordered hh i) (by rw [hk]; exact hz)
  rw [hkr] at hg
  have h := abs_lt.mp ((near i).trans_le hg)
  rcases le_total x (ordered hh i) with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
  exact mul_pos (by linarith) (by linarith)

theorem jensen_normalization_transfer {γ : ℕ → ℝ} {d n : ℕ} {c α β : ℝ}
    (hc : c ≠ 0) (hα : α ≠ 0)
    (h : IsHyperbolicRealPoly (tschirnhausNormalize (C c * jensenPoly γ d n) d α β)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) :=
  (isHyperbolicRealPoly_C_mul_iff hc).mp
    ((isHyperbolicRealPoly_tschirnhausNormalize_iff (d := d) (β := β) hα).mp h)

theorem jensen_of_stieltjes {γ : ℕ → ℝ} {d n : ℕ} {c α β : ℝ} (hc : c ≠ 0) (hα : α ≠ 0)
    (P : ℕ → Polynomial ℝ) (D B : ℕ → ℝ)
    (h₀ : P 0 = 1) (h₁ : P 1 = X - C (D 0))
    (step : ∀ k, P (k+2) = (X - C (D (k+1))) * P (k+1) - C (B k) * P k)
    (pos : ∀ k, 0 ≤ B k)
    (heq : tschirnhausNormalize (C c * jensenPoly γ d n) d α β = P d) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  apply jensen_normalization_transfer (β := β) hc hα
  rw [heq]
  exact (stieltjes_jacobi_charpoly_and_hyperbolicity P D B h₀ h₁ step pos d).2.2.2.2

theorem jensen_of_weyl {γ : ℕ → ℝ} {d n : ℕ} {c α β : ℝ} (hc : c ≠ 0) (hα : α ≠ 0)
    (hd : 2 ≤ d) (D E : ℕ → ℝ)
    (heq : tschirnhausNormalize (C c * jensenPoly γ d n) d α β = (jacobiMat D E d).charpoly)
    {R S : ℝ} (hs : 0 ≤ S) (hD : ∀ i < d, |D i - diagH i| ≤ R)
    (hE : ∀ i, i+1 < d → |E i - offH i| ≤ S)
    (hsmall : R + 2*S < 1 / Real.sqrt d) :
    IsHyperbolicRealPoly (jensenPoly γ d n) :=
  jensen_normalization_transfer hc hα
    (stieltjes_weyl_sign_preservation_of_bound hd D E heq hs hD hE hsmall).1

theorem jensen_of_rational_read {γ : ℕ → ℝ} {d n : ℕ} {c α β : ℝ}
    (hc : c ≠ 0) (hα : α ≠ 0) (P : Polynomial ℚ) (yes : checkStieltjesPos P = true)
    (heq : tschirnhausNormalize (C c * jensenPoly γ d n) d α β = P.map (algebraMap ℚ ℝ)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) :=
  jensen_normalization_transfer (β := β) hc hα (heq.symm ▸ checkStieltjesPos_sound P yes)

theorem jensen_of_factorial_model {γ : ℕ → ℝ} {d n m : ℕ} {c α β : ℝ}
    (hc : c ≠ 0) (hα : α ≠ 0) (mode : Bool)
    (heq : tschirnhausNormalize (C c * jensenPoly γ d n) d α β = factPolynomial mode d m) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  apply jensen_normalization_transfer (β := β) hc hα
  rw [heq]
  exact (factPolynomial_hyperbolic mode d m).2.2


/-- Cross-multiplied sufficient Weyl test for outward-rounded row bounds. -/
theorem radix_weyl_test {d : ℕ} (hd : 2 ≤ d) (digits a b : ℕ)
    (h : (a + 2*b)^2 * d < ((radixAnchor 10 (by norm_num)).prod digits)^2) :
    (a:ℝ)/10^digits + 2*((b:ℝ)/10^digits) < 1 / Real.sqrt d := by
  rw [radixAnchor_prod] at h
  have hs : ((a:ℝ) + 2*b)^2 * d < ((10:ℝ)^digits)^2 := by exact_mod_cast h
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by linarith : 0 < d))
  have hsq : (((a:ℝ) + 2*b) * Real.sqrt d)^2 < ((10:ℝ)^digits)^2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hs
  have hlt : ((a:ℝ) + 2*b) * Real.sqrt d < (10:ℝ)^digits := by
    nlinarith [show 0 < (10:ℝ)^digits by positivity]
  rw [← mul_div_assoc, ← add_div]
  apply (div_lt_div_iff₀ (by positivity) hp).mpr
  rwa [one_mul]

end
end ExactFlickerTheorem.Research.V338
