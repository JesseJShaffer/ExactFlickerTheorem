import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run35.SpeciesLeakageParityFlowAndShiftLiftBridge

theorem reactionA_large_prime_D2N_and_log_kernel (L a b c : ℚ) :
    (-2 - 1 + 3 : ℚ) = 0 ∧
    -2*L - (L-a-b-c) + (L-a) + (L-b) + (L-c) = 0 := by
  constructor <;> ring

theorem reactionB_cycle_rank_parity_and_log_kernel (e L head degrees : ℚ) :
    -(e-3)-e+1+(2*e-4) = 0 ∧ -(e-3)-e = -(2*e-3) ∧
    -(e-3)*L - (e*L-degrees) + (L-head) +
      ((2*e-4)*L-(degrees-head)) = 0 := by
  constructor
  · ring
  constructor <;> ring

theorem buf1_forbids_four_prime_matching_donor {p₁ p₂ p₃ p₄ n : ℕ}
    (a : p₁*p₂ ≤ n) (b : p₃*p₄ ≤ n) : p₁*p₂*p₃*p₄ ≤ n*n := by
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul a b

theorem p2_mix_crimp_forces_positive_target {P M R T u v : ℚ}
    (balance : P+M+R=T) (cap : M ≤ u) (other : R ≤ v)
    (gap : u+v<T) : 0<P := by linarith

end Saito.Run35.SpeciesLeakageParityFlowAndShiftLiftBridge
