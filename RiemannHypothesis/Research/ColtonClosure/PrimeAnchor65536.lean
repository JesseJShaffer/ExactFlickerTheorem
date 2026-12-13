module

public import RiemannHypothesis.Research.ColtonClosure.BalancedAnchorBlocks

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

open FlickerWaveform.EuclideanAnchorBridge
open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
theorem anchor65536 : 65465 ≤ log (lcmAnchorNat 65536 : ℝ) := by
  have h : (1 <<< 188895 : ℕ).ble (anchorTree 16 0 65536 * anchorTree 16 0 65536) = true :=
    by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  rw [Nat.ble_eq,anchor_zero 16 _ (by norm_num)] at h
  have z := lowBit (lcmAnchorNat_pos _) h
  push_cast at z
  linarith

theorem count65536 : (65536:ℕ).primeCounting = 6542 := by
  have h : (primeBlock 16 0 65536).beq 6542 = true := by run_tac (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  rw [Nat.beq_eq] at h
  have z := prime_block_exact 16 0 65536 (by norm_num) (by norm_num)
  rw [h,Nat.primeCounting_zero,zero_add,zero_add] at z
  exact z.symm


end
end
end ExactFlickerTheorem.Research.PegBoard
