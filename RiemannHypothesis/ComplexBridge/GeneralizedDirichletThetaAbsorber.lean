module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.ComplexExtensionTopology
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (SignedRootSquareFiber signedRootVal)

/-- Typed 5iBER carrier for any primitive Dirichlet character `chi mod q` (`q >= 1`)
    with root-reflection parity `parityEps in {0, 1}` (`chi(-1) = (-1)^parityEps`). -/
structure PrimitiveDirichletCarrier where
  conductor  : Nat
  h_cond_pos : 1 <= conductor
  parityEps  : Nat
  h_parity   : parityEps = 0 \/ parityEps = 1
  chiVal     : Int -> Complex
  h_neg_law  : forall n : Int,
    chiVal (-n) = (if parityEps = 0 then (1 : Complex) else (-1 : Complex)) * chiVal n

/-- Naive Odd-Character Annihilation (`parityEps = 1`):
    Without `SignedRootSquareFiber` root-sign retention, `+n` and `-n` cancel to `0`. -/
theorem odd_dirichlet_naive_pair_eq_zero (C : PrimitiveDirichletCarrier)
    (h_odd : C.parityEps = 1) (n : Int) :
    C.chiVal n + C.chiVal (-n) = 0 := by
  rw [C.h_neg_law n, ite_eq_right (by rw [h_odd]; exact Nat.one_ne_zero)]
  ring

/-- `q1Sign`-Preserved Odd-Character Theta Reinforcement (`parityEps = 1`):
    Retaining `signedRootVal` (`+m` vs `-m`) reinforces opposite root fibers to `2 * m * chi(m)`. -/
theorem odd_dirichlet_signed_root_pair_reinforces (C : PrimitiveDirichletCarrier)
    (h_odd : C.parityEps = 1) (m : Nat) (q2 : Int) (hq2 : q2 = 1 \/ q2 = -1) :
    let fPos : SignedRootSquareFiber :=
      { rootMag := m, q1Sign := 1, q2Sign := q2, hq1 := Or.inl rfl, hq2 := hq2 }
    let fNeg : SignedRootSquareFiber :=
      { rootMag := m, q1Sign := -1, q2Sign := q2, hq1 := Or.inr rfl, hq2 := hq2 }
    (signedRootVal fPos : Complex) * C.chiVal (signedRootVal fPos) +
    (signedRootVal fNeg : Complex) * C.chiVal (signedRootVal fNeg) =
      2 * (m : Complex) * C.chiVal (m : Int) := by
  intro fPos fNeg
  have h_pos_val : signedRootVal fPos = (m : Int) := by
    unfold signedRootVal fPos; dsimp only; ring
  have h_neg_val : signedRootVal fNeg = -(m : Int) := by
    unfold signedRootVal fNeg; dsimp only; ring
  rw [h_pos_val, h_neg_val, C.h_neg_law (m : Int), ite_eq_right (by rw [h_odd]; exact Nat.one_ne_zero)]
  push_cast
  ring

/-- Gauss-Sum Root-Number Absorption Theorem (`W(chi) * W(chi_bar) = 1`):
    For ANY primitive character pair `(LambdaChi, LambdaBar)` satisfying functional equations
    `LambdaChi(-z) = W * LambdaBar(z)` and `LambdaBar(-z) = Wbar * LambdaChi(z)` with `W * Wbar = 1`,
    their bilateral product `Pi(z) = LambdaChi(z) * LambdaBar(z)` is strictly EVEN (`Pi(-z) = Pi(z)`)
    with zero branch-cut square roots. -/
theorem bilateral_completed_pair_even_of_unit_root_number
    (LambdaChi LambdaBar : Complex -> Complex) (W Wbar : Complex)
    (h_unit : W * Wbar = 1)
    (h_fe_chi : forall z : Complex, LambdaChi (-z) = W * LambdaBar z)
    (h_fe_bar : forall z : Complex, LambdaBar (-z) = Wbar * LambdaChi z)
    (z : Complex) :
    LambdaChi (-z) * LambdaBar (-z) = LambdaChi z * LambdaBar z := by
  rw [h_fe_chi z, h_fe_bar z]
  calc
    (W * LambdaBar z) * (Wbar * LambdaChi z)
      = (W * Wbar) * (LambdaChi z * LambdaBar z) := by ring
    _ = 1 * (LambdaChi z * LambdaBar z) := by rw [h_unit]
    _ = LambdaChi z * LambdaBar z := by ring

/-- Bilateral Zero-Set Preservation:
    Because `Complex` is an integral domain, the bilateral product vanishes at `z`
    if and only if at least one of `LambdaChi z` or `LambdaBar z` vanishes. -/
theorem bilateral_completed_pair_zero_iff
    (LambdaChi LambdaBar : Complex -> Complex) (z : Complex) :
    LambdaChi z * LambdaBar z = 0 <-> (LambdaChi z = 0 \/ LambdaBar z = 0) :=
  mul_eq_zero

end

#print axioms odd_dirichlet_naive_pair_eq_zero
#print axioms odd_dirichlet_signed_root_pair_reinforces
#print axioms bilateral_completed_pair_even_of_unit_root_number
#print axioms bilateral_completed_pair_zero_iff

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber
