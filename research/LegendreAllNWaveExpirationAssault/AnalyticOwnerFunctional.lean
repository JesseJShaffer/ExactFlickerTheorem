import AnalyticExteriorLift
import CofactorPulseArea
import ChargedColumns
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

/-- One physical source, one translated interval, one true cofactor. -/
noncomputable def ownerFunctional (N H L : ℕ) : (ℕ → ℤ) →+ ℝ where
  toFun f := ∑ p ∈ (Ioc N (N*N+2*N)).filter Nat.Prime,
    (↑(∑ s ∈ range L, ∑ j ∈ markedColumn (N*N+s) H p, f j):ℝ)*Real.log p
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply,sum_add_distrib,Int.cast_add,add_mul]

theorem owner_functional_eq {f g : ℕ → ℤ} (N H L : ℕ)
    (h : ∀ j, 1 ≤ j → f j = g j) :
    ownerFunctional N H L f = ownerFunctional N H L g := by
  simp only [ownerFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  refine sum_congr rfl fun p _ => ?_
  congr 2
  exact sum_congr rfl fun s _ => sum_congr rfl fun j hj =>
    h j ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)

theorem owner_at_pulse (N H L : ℕ) {d : ℕ} (hd : 0 < d) :
    ownerFunctional N H L (fun j => b_pulse_z j d) = outsideLog N H L d := by
  simp only [ownerFunctional,AddMonoidHom.coe_mk,ZeroHom.coe_mk,outsideLog]
  refine sum_congr rfl fun p hp => ?_
  rw [cofactor_pulse_area (mem_filter.mp hp).2.pos hd,Int.cast_natCast]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
