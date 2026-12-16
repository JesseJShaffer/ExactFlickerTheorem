import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaSigns.SlopeRead
import Goldbach.Research.LegendreGammaSigns.GammaSigns
import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaReturn.ReturnSet
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N r v g : ℕ}

def phaseAllow (v g : ℕ) : Prop :=
  if v%12=11 then (g%4=1 ↔ g%3=1)
  else if v%12=7 then g%3=1 else g%4=1

instance phaseRead (v g : ℕ) : Decidable (phaseAllow v g) := by
  unfold phaseAllow
  split
  · infer_instance
  split <;> infer_instance

theorem phase_allow_iff (v : ℕ) (hp : g.Prime) (hh : 3 < g) :
    phaseAllow v g ↔ slopeHit (railShift v) g := by
  unfold phaseAllow railShift
  split
  · exact (reflected_shift hp hh).symm
  split
  · exact (positive_shifts hp hh).2.symm
  exact (positive_shifts hp hh).1.symm

theorem parent_scale_prime (hn : N < (r+1)^2) (hr : 3 ≤ r)
    (hv : v ∈ smallParents N r) :
    (parentLift N v).Prime ∧ 3 < parentLift N v := by
  obtain ⟨hi,ht,hs,hx,_⟩ := mem_filter.mp hv
  have hh := hr.trans_lt ht
  refine ⟨?_,hh⟩
  have hu := (mem_Ioc.mp (mem_filter.mp hx).1).2
  have hg : parentLift N v ≤ N := by
    by_contra! h
    have he := (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) (mem_Icc.mp hi).1).trans hu
    nlinarith only [he]
  have hm := above_head (show 1 < parentLift N v by linarith) hs
  by_contra hnp
  exact hn.not_ge (((Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hh) hnp)).trans hg)

theorem return_full_iff (hn : N < (r+1)^2) (hr : 3 ≤ r)
    (hv : v ∈ smallParents N r) :
    returnSlot N v ∈ fullRows N ↔ phaseAllow v (parentLift N v) := by
  obtain ⟨hg,ht⟩ := parent_scale_prime hn hr hv
  obtain ⟨_,_,_,hx,hm⟩ := mem_filter.mp hv
  have hs : railShift (returnSlot N v) = railShift v := by
    unfold railShift
    rw [rail_dilation (mem_filter.mp hx).2 (show returnSlot N v = (parentLift N v)^2*v from rfl)]
  rw [slope_read hx,hs,phase_allow_iff v hg ht]
  have hd : parentLift N v ∣ returnSlot N v :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num : 2 ≠ 0)) _
  refine ⟨fun h => slope_restrict h hd,fun h => ?_⟩
  have hc : (parentLift N v).Coprime 2 := hg.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by norm_num) (by linarith))
  have hk : ¬(parentLift N v:ℤ) ∣ railShift v := by
    have h3 : ¬(parentLift N v:ℤ) ∣ 3 := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt (by norm_num) ht
    unfold railShift
    split
    · rwa [dvd_neg]
    split
    · exact h3
    exact_mod_cast hg.not_dvd_one
  rw [returnSlot,sq,mul_assoc]
  exact slope_shear_step (slope_shear_step (full_slope hm) h hg hc hk) h hg hc hk

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
