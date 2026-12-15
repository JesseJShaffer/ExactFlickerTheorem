import AnalyticPivotRates
import AnalyticArcSpectrum
import AnalyticSlotArc
import RemainderQuadratic
import ExactCarryArea
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def slotCharge (X H L d p : ℕ) :=
  (d:ℝ)*phaseArea X H L (d*p) - (L:ℝ)*H/p

theorem source_slot_charge {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (X H L : ℕ) :
    let t := fun a : ℕ => slotArc (((a:ℝ)/d)/p)
    2*(slotCharge X H L d p*Real.log p) =
    (d:ℝ)^2*(sourceRate p*(t (X+H+L) - t (X+H)) - sourceRate p*(t (X+L) - t X)) := by
  intro t
  have hq := Nat.mul_pos hd hp
  have h := congrArg (Int.cast (R:=ℝ)) (slot_curve_area hq X H L)
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast,slot_arc_exact hq,
    Nat.cast_mul] at h
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  apply mul_left_cancel₀ hp'.ne'
  unfold slotCharge sourceRate
  simp only [t,div_div]
  rw [mul_left_comm,←mul_assoc (p:ℝ) (_-_) _,mul_sub,mul_div_cancel₀ _ hp'.ne']
  linear_combination (Real.log p) * h

theorem source_arc_charge (S : Finset ℕ) (hs : ∀ p ∈ S, 0 < p)
    (X H L d : ℕ) (hd : 0 < d) :
    let t := fun a : ℕ => arcRead S sourceRate ((a:ℝ)/d)
    2*(∑ p ∈ S, slotCharge X H L d p*Real.log p) =
    (d:ℝ)^2*((t (X+H+L) - t (X+H)) - (t (X+L) - t X)) := by
  dsimp only [arcRead]
  simp only [←sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [source_slot_charge hd (hs p hp)]
  simp only [mul_sub]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
