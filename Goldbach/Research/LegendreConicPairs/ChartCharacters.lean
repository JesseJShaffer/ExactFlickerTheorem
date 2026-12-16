import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreGammaSigns.RailContent
import Topologies.PrimeModularSignatures
import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures ExactSpecies.FourRailPrimeSpecies
variable {x t u v : ℕ}

def chartLabels : Finset ℕ := {5,7,11}

theorem chart_label (hr : x%12 ∈ mod12UnitRailsFinset) : otherRail x ∈ chartLabels := by
  simp only [mod12UnitRailsFinset,mem_insert,mem_singleton] at hr
  rcases hr with hr|hr|hr|hr <;> norm_num [otherRail,hr,chartLabels]

/-- Zero off the unit rows. On units the parent chart accepts precisely the positive sign. -/
def chartSign (t u : ℕ) : ℤ :=
  if u%12 ∈ mod12UnitRailsFinset then
    if u%12=1 ∨ u%12=t then 1 else -1
  else 0

theorem chart_sign_accept (x : ℕ) (hc : u.Coprime 6) :
    chartSign (otherRail x) u = if railAccept x u then 1 else -1 := by
  simp [chartSign,rough_purePk_mod12_rail_determined_by_factors hc,railAccept]

theorem chart_sign_small (t u : ℕ) : |chartSign t u| ≤ 1 := by
  unfold chartSign
  split_ifs <;> norm_num

theorem chart_sign_off (t : ℕ) (h : ¬ u.Coprime 6) : chartSign t u = 0 :=
  ite_eq_right (fun hu => h (rail_six_unit hu))

theorem chart_sign_mul (ht : t ∈ chartLabels) (u v : ℕ) :
    chartSign t (u*v) = chartSign t u * chartSign t v := by
  by_cases hu : u.Coprime 6
  · by_cases hv : v.Coprime 6
    · have h1 := rough_purePk_mod12_rail_determined_by_factors hu
      have h2 := rough_purePk_mod12_rail_determined_by_factors hv
      have h3 := rough_purePk_mod12_rail_determined_by_factors (hu.mul_left hv)
      simp only [chartSign,h1,h2,h3,ite_true]
      rw [Nat.mul_mod]
      simp only [mod12UnitRailsFinset,chartLabels,mem_insert,mem_singleton] at h1 h2 ht
      rcases h1 with h1|h1|h1|h1 <;> rcases h2 with h2|h2|h2|h2 <;>
        rcases ht with rfl|rfl|rfl <;> norm_num [h1,h2]
    rw [chart_sign_off t hv,chart_sign_off t (u:=u*v)
      (fun h => hv (h.of_dvd_left (dvd_mul_left ..))),mul_zero]
  rw [chart_sign_off t hu,chart_sign_off t (u:=u*v)
    (fun h => hu (h.of_dvd_left (dvd_mul_right ..))),zero_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
