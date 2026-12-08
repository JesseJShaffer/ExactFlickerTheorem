module

public import Topologies.CoordinateGridTopology
public import Topologies.ModularTopologies
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace ExactFlickerTheorem.Run44.CoordinateGridQRMulTensorAndNewtonSynchronizedBridge
open Topologies.CoordinateGridTopology Topologies.ModularTopologies Topologies.ModularSignatures
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open scoped BigOperators
@[expose] public section

def gridAsQR {A : ℕ} (g : GridCoord A) : QRCoordinate := (g.t_wave, g.r_slot)

theorem gridAsQR_reconstruct {A : ℕ} (g : GridCoord A) :
    qrDecode A (gridAsQR g) = ofGridCoord g := by
  unfold qrDecode gridAsQR ofGridCoord
  ring

theorem grid_qrmul_reconstruction {A : ℕ} (g h : GridCoord A) :
    qrDecode A (qrMul A (gridAsQR g) (gridAsQR h)) = ofGridCoord g * ofGridCoord h := by
  rw [qrDecode_qrMul, gridAsQR_reconstruct, gridAsQR_reconstruct]

theorem grid_qrmul_encoded {A : ℕ} (hA : 1 ≤ A) (x y : ℕ) :
    qrDecode A (qrMul A (gridAsQR (toGridCoord A hA x)) (gridAsQR (toGridCoord A hA y))) = x*y := by
  rw [grid_qrmul_reconstruction, ofGridCoord_toGridCoord, ofGridCoord_toGridCoord]

theorem repeated_owner_grid_controls :
    qrEncode 175 24 = (7,7) ∧ qrEncode 245 24 = (10,5) ∧
    chi4Nat 175 = -1 ∧ chi4Nat 245 = 1 ∧
    175 = 5^2 * 7 ∧ 245 = 5 * 7^2 := by
  norm_num [qrEncode, chi4Nat]

theorem synchronized_shadow_stride (S : Finset ℕ) (B p : ℕ) :
    (∑ x ∈ S, (shadowProperOwner B p (x + 4*(p*B)) - shadowProperOwner B p x)) =
      ∑ x ∈ S, (if x < p*p ∧ p*p ≤ x+4*(p*B) then shadowPeriodicInd B p x else 0) := by
  have hd : p*B ∣ 4*(p*B) := ⟨4, by ring⟩
  exact Finset.sum_congr rfl (fun x _ => newtons_shadow_clock_stride_cancel hd)

theorem synchronized_shell_stride (S : Finset ℕ) (B p k : ℕ) :
    (∑ x ∈ S, (shadowShellOwner B p k (x+4*(p^k*(p*B))) - shadowShellOwner B p k x)) =
      ∑ x ∈ S, (if x < p*p ∧ p*p ≤ x+4*(p^k*(p*B)) then shadowShellInd B p k x else 0) := by
  have hd : p^k*(p*B) ∣ 4*(p^k*(p*B)) := ⟨4, by ring⟩
  exact Finset.sum_congr rfl (fun x _ => newtons_shadow_clock_kshell_cancel hd)

end
end ExactFlickerTheorem.Run44.CoordinateGridQRMulTensorAndNewtonSynchronizedBridge
