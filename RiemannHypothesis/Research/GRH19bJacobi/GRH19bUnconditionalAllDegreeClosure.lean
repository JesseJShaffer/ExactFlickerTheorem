module

public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalWeylPerturbation
public import RiemannHypothesis.Research.GRH19bJacobi.TridiagonalJacobiCharpoly
public import RiemannHypothesis.Research.V331Promos.GRH19bAllDegreeRolleSturm
public import RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import Topologies.EuclideanFractionSignatures
public import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.V331

@[expose] public noncomputable section

open Polynomial Matrix Topologies.EuclideanFractionSignatures
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate

/-- Only the extremum sign test needs the starting rung. -/
theorem v334_grh19b_unconditional_all_degree_closure {d : ℕ} (hd : 2 ≤ d) :
    ∀ mode n, factStart mode d ≤ n → ∀ x, heval (d-1) x = 0 →
      x^2 < 4*(d:ℝ)-2 ∧ 0 < heval d x * factRead mode d n x :=
  v331_grh19b_all_degree_rolle_closure hd
    (fun mode n _ => jacobi_matching_unconditional hd mode n)

/-- The factorial polynomial behind factRead, with the same translation and scale. -/
def factPolynomial (mode : Bool) (d n : ℕ) : Polynomial ℝ :=
  let a := (n:ℝ)+1/2
  let b := if mode then (d:ℝ)-1 else 0
  let t := scaleJ mode d a
  C ((factorialAnchor.prod d:ℝ)/t^d) *
    (genLaguerrePoly (a-1) d).comp (C (a+b) - C t * X)

theorem factPolynomial_eval (mode : Bool) (d n : ℕ) (x : ℝ) :
    (factPolynomial mode d n).eval x = factRead mode d n x := by
  simp only [factPolynomial,eval_mul,eval_C,eval_comp,eval_sub,eval_X,factRead,lagRead]

theorem factPolynomial_eq_charpoly (mode : Bool) (d n : ℕ) :
    let a := (n:ℝ)+1/2
    let b := if mode then (d:ℝ)-1 else 0
    let t := scaleJ mode d a
    factPolynomial mode d n = (jacobiMat (diagL b t) (offL a t) d).charpoly := by
  apply Polynomial.funext
  intro x
  exact (factPolynomial_eval mode d n x).trans (laguerre_jacobi_charpoly mode d n x).symm

theorem factRead_ordered_product (mode : Bool) (d n : ℕ) :
    ∃ u : Fin d → ℝ, Monotone u ∧
      factPolynomial mode d n = ∏ i, (X - C (u i)) ∧
      ∀ x, factRead mode d n x = ∏ i, (x-u i) := by
  let a := (n:ℝ)+1/2
  let b := if mode then (d:ℝ)-1 else 0
  let t := scaleJ mode d a
  have h := jacobiMat_isHermitian (diagL b t) (offL a t) d
  have prod (x : ℝ) := (laguerre_jacobi_charpoly mode d n x).symm.trans (ordered_prod h x)
  refine ⟨ordered h,ordered_mono h,Polynomial.funext (fun x => ?_),prod⟩
  simp only [factPolynomial_eval,eval_prod,eval_sub,eval_C,eval_X,prod]

/-- Hyperbolicity holds even below factStart. The analytic Jensen moments
    have a separate coefficient sequence and are outside this statement. -/
theorem factPolynomial_hyperbolic (mode : Bool) (d n : ℕ) :
    (factPolynomial mode d n).Monic ∧ (factPolynomial mode d n).natDegree = d ∧
    IsHyperbolicRealPoly (factPolynomial mode d n) := by
  refine ⟨?_,?_,?_⟩
  · rw [factPolynomial_eq_charpoly]
    exact Matrix.charpoly_monic _
  · rw [factPolynomial_eq_charpoly,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  · obtain ⟨u,_,hu,_⟩ := factRead_ordered_product mode d n
    intro z hz
    rw [hu,map_prod] at hz
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hi
    rw [hi]
    exact Complex.ofReal_im _

end
end ExactFlickerTheorem.Research.V331
