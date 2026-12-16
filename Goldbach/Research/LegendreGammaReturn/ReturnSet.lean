import Goldbach.Research.LegendreGammaSigns.GammaDescent
import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.LegendreGammaReturn.ParentPrime
import Goldbach.Research.LegendreGammaReturn.FourthScale
import Goldbach.Research.LegendreGammaReturn.ScaleHead
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N r x v : ℕ}

def returnSlot (N v : ℕ) := (parentLift N v)^2*v

/-- This test only needs the smaller primitive shell and the multiplier. -/
def smallParents (N r : ℕ) :=
  (Icc 1 ((N*N+2*N)/(r+1)^2)).filter fun v =>
    r < parentLift N v ∧ isZRough r (parentLift N v) ∧
    returnSlot N v ∈ railRows N ∧ v ∈ fullRows (N / parentLift N v)

theorem lift_parent_mark (hv : v ∈ smallParents N r) :
    returnSlot N v ∈ markedRows N r := by
  obtain ⟨_,ht,hs,hx,hm⟩ := mem_filter.mp hv
  have hg := Nat.zero_lt_of_lt ht
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  obtain ⟨hh,⟨c,d⟩,hc,hd⟩ := mem_filter.mp hm
  have h := (mem_rail_cells (mem_filter.mp hh).1 _).mp hc
  have e : returnSlot N v = (parentLift N v)^2*v := rfl
  have hl := (cell_scale_iff hr hg e).mpr h
  refine mem_filter.mpr ⟨hx,(_, _),(mem_rail_cells hi _).mpr hl,?_⟩
  apply (leg_clear_read hx hl).mpr
  have hp := (mem_Icc.mp (mem_filter.mp hv).1).1
  rw [e,gamma_entry_scale hp hg,((gamma_entry_full hp).mpr hd).2]
  exact hs

theorem marked_parent (hx : x ∈ markedRows N r \ fullRows N) :
    ∃ v ∈ smallParents N r, returnSlot N v = x ∧
      (x ∉ repeatedRows N → v.Prime) ∧
      (N < (r+1)^2 → v.Prime → x ∉ repeatedRows N) := by
  obtain ⟨hm,hf⟩ := mem_sdiff.mp hx
  obtain ⟨hi,⟨a,b⟩,hw,hc⟩ := mem_filter.mp hm
  have h := (mem_rail_cells (mem_filter.mp hi).1 _).mp hw
  have he := (gamma_decode hi h).1
  have hh := (leg_clear_read hi h).mp hc
  have hg := scale_gap hi h hf
  have hr := (above_head hg hh).trans_le (Nat.minFac_le (Nat.zero_lt_of_lt hg))
  let v := (gammaEntry x a b).den
  have hslot : returnSlot N v = x := he.symm
  have hhi : v ≤ (N*N+2*N)/(r+1)^2 := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    rw [mul_comm]
    exact (Nat.mul_le_mul_right v (Nat.pow_le_pow_left hr 2)).trans
      (he.ge.trans (mem_Ioc.mp (mem_filter.mp hi).1).2)
  refine ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨Rat.den_pos _,hhi⟩,hr,hh,
    hslot ▸ hi,parent_full hi h⟩,hslot,?_,?_⟩
  · exact fun hd => singleton_den_prime hi h
      (le_of_not_gt fun hl => hd (mem_filter.mpr ⟨hi,hl⟩))
  intro hn hp hd
  exact (unique_parent_cell hi hf (scale_prime hn hi hf h hc) hp he).not_gt
    (mem_filter.mp hd).2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
