import Goldbach.Research.LegendreGammaSigns.GammaDescent
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge
variable {N x y a b c d : ℕ}

def parentLift (N v : ℕ) := crescentZeroGcdDecode N 1 v

theorem gamma_decode (hx : x ∈ railRows N) (h : railCell x a b) :
    x = (parentLift N (gammaEntry x a b).den)^2*(gammaEntry x a b).den ∧
    ∃ c d : ℕ, a = parentLift N (gammaEntry x a b).den*c ∧
      b = parentLift N (gammaEntry x a b).den*d ∧ c.Coprime d ∧
      railCell (gammaEntry x a b).den c d := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  obtain ⟨g,c,d,hg,ha,hb,hc,he,hd⟩ := gamma_parent hr (Nat.zero_lt_of_lt hl) h
  have hN : g ≤ N := (Nat.le_of_dvd (rail_cell_positive h).1 ⟨c,ha⟩).trans
    (rail_cell_bounds hi h).1
  have hh : parentLift N (gammaEntry x a b).den = g := by
    apply (crescent_zero_gcd_decoder_sound hN (Rat.den_pos _) _ _).1
    · rw [mul_one,←he,openShellHi,sq]
      exact hu
    · rw [mul_one,←he,openShellLo,sq]
      exact hl
  rw [hh]
  exact ⟨he,c,d,ha,hb,hc,hd⟩

theorem shared_denominator (hx : x ∈ railRows N) (hy : y ∈ railRows N)
    (h : railCell x a b) (j : railCell y c d)
    (he : (gammaEntry x a b).den = (gammaEntry y c d).den) : x = y := by
  exact (gamma_decode hx h).1.trans
    ((congrArg (fun v => (parentLift N v)^2*v) he).trans (gamma_decode hy j).1.symm)

theorem denominator_above_cut (hx : x ∈ railRows N) (h : railCell x a b)
    (r : ℕ) :
    N*N < r^2*(gammaEntry x a b).den ↔ parentLift N (gammaEntry x a b).den ≤ r := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have he := (gamma_decode hx h).1
  set v := (gammaEntry x a b).den
  have hv : 0 < v := Rat.den_pos _
  have hxv : (parentLift N v)^2*v = x := he.symm
  constructor
  · intro hr
    by_contra! ht
    have hN : parentLift N v ≤ N := by
      obtain ⟨i,_,ha,_⟩ := (gamma_decode hx h).2
      exact (Nat.le_of_dvd (rail_cell_positive h).1 ⟨i,ha⟩).trans
        (rail_cell_bounds (mem_filter.mp hx).1 h).1
    have hnv : N < r*v := by
      refine lt_of_not_ge fun h1 => hr.not_ge ?_
      rw [sq,mul_assoc]
      exact Nat.mul_le_mul (ht.le.trans hN) h1
    have hs := (Nat.mul_le_mul_right v (Nat.pow_le_pow_left ht 2)).trans (hxv.le.trans hu)
    nlinarith only [hs,hr,hnv,hv]
  intro hr
  exact hl.trans_le (hxv.ge.trans (Nat.mul_le_mul_right v (Nat.pow_le_pow_left hr 2)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
