import Goldbach.Research.LegendreGammaSigns.GammaSigns
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaSigns.RailContent
import Topologies.PrimeModularSignatures
import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ExactSpecies.FourRailPrimeSpecies Topologies.PrimeModularSignatures
variable {x p u t : ℕ}

/-- The nonidentity member of the two-rail subgroup for this physical row. -/
def otherRail (x : ℕ) := if x%12=1 then 5 else x%12

def railAccept (x u : ℕ) : Prop := u%12 = 1 ∨ u%12 = otherRail x

instance railAcceptRead (x u : ℕ) : Decidable (railAccept x u) := by
  unfold railAccept
  infer_instance

theorem parent_closed (hr : x%12 ∈ mod12UnitRailsFinset)
    (hp : railAccept x p) (hu : railAccept x u) : railAccept x (p*u) := by
  unfold railAccept
  rw [Nat.mul_mod]
  simp only [mod12UnitRailsFinset,mem_insert,mem_singleton] at hr
  rcases hp with hp|hp <;> rcases hu with hu|hu <;> rw [hp,hu] <;>
    rcases hr with hr|hr|hr|hr <;> norm_num [otherRail,hr]

theorem parent_self (x : ℕ) : railAccept x x := by
  unfold railAccept otherRail
  split <;> simp_all

theorem parent_return (hr : x%12 ∈ mod12UnitRailsFinset) (he : x=p*u)
    (hu : railAccept x u) : railAccept x p := by
  have h := parent_closed hr (parent_self x) hu
  have hh : u.Coprime 6 := (rail_six_unit hr).of_dvd_left ⟨p,he.trans (mul_comm ..)⟩
  have hz := rough_purePk_mod12_rail_determined_by_factors hh
  have hq : u^2%12 = 1 := by
    rw [Nat.pow_mod]
    simp only [mod12UnitRailsFinset,mem_insert,mem_singleton] at hz
    rcases hz with hz|hz|hz|hz <;> rw [hz]
  have ht : (x*u)%12 = p%12 := by
    rw [he,mul_assoc,←sq,Nat.mul_mod p,hq,mul_one,Nat.mod_mod]
  rwa [railAccept,ht] at h

theorem source_rail_iff (hr : x%12 ∈ mod12UnitRailsFinset)
    (hp : p.Prime) (hg : 3 < p) : slopeHit (railShift x) p ↔ railAccept x p := by
  have ht := rough_purePk_mod12_rail_determined_by_factors (n:=p)
    (hp.coprime_iff_not_dvd.mpr (by
      intro h
      have he : p ∣ 2*3 := h
      rcases hp.dvd_mul.mp he with h1|h1
      · exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two (by linarith) h1
      exact Nat.not_dvd_of_pos_of_lt (by norm_num) hg h1))
  obtain ⟨h1,h2⟩ := positive_shifts hp hg
  have h3 := reflected_shift hp hg
  simp only [mod12UnitRailsFinset,mem_insert,mem_singleton] at hr ht
  rcases hr with hr|hr|hr|hr <;>
    norm_num [railShift,hr] <;>
    simp only [h1,h2,h3,←Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 12),
      ←Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)] <;>
    rcases ht with ht|ht|ht|ht <;> norm_num [railAccept,otherRail,hr,ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
