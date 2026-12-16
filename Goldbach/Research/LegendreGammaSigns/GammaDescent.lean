import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Topologies.PrimeModularSignatures
variable {x a b c d g v : ℕ}

theorem cell_scale_dvd (h : railCell x (g*c) (g*d)) : g^2 ∣ x := by
  have ha : g^2 ∣ (g*c)^2 := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  have hb : g^2 ∣ (g*d)^2 := pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
  unfold railCell at h
  split at h
  · apply (Nat.dvd_add_iff_right ha).mpr
    rw [h.2.2]
    exact dvd_mul_of_dvd_right hb _
  rw [←h.2.2.1]
  exact dvd_add ha (dvd_mul_of_dvd_right hb _)

theorem cell_scale_iff (hr : x%12 ∈ mod12UnitRailsFinset) (hg : 0 < g)
    (he : x = g^2*v) :
    railCell x (g*c) (g*d) ↔ railCell v c d := by
  have h1 (m : ℕ) : 0 < g*m ↔ 0 < m := Nat.mul_pos_iff_of_pos_left hg
  have h2 : g*c < g*d ↔ c < d := mul_lt_mul_iff_right₀ hg
  have h3 : 0 < g^2 := pow_pos hg _
  have hi : (g*c)^2+x = 3*(g*d)^2 ↔ c^2+v = 3*d^2 := by
    rw [he,show (g*c)^2+g^2*v = g^2*(c^2+v) by ring,
      show 3*(g*d)^2=g^2*(3*d^2) by ring,mul_right_inj' h3.ne']
  have hj (k : ℕ) : (g*c)^2+k*(g*d)^2 = x ↔ c^2+k*d^2 = v := by
    rw [he,show (g*c)^2+k*(g*d)^2=g^2*(c^2+k*d^2) by ring,mul_right_inj' h3.ne']
  unfold railCell
  rw [rail_dilation hr he]
  split
  · change (0 < g*c ∧ g*c < g*d ∧ (g*c)^2+x = 3*(g*d)^2) ↔ _
    rw [h1,h2,hi]
    rfl
  change (0 < g*c ∧ 0 < g*d ∧ _ ∧ _) ↔ _
  rw [h1,h1,hj,h2]
  rfl

theorem gamma_parent (hr : x%12 ∈ mod12UnitRailsFinset) (hx : 0 < x)
    (h : railCell x a b) :
    ∃ g c d : ℕ, 0 < g ∧ a = g*c ∧ b = g*d ∧ c.Coprime d ∧
      x = g^2*(gammaEntry x a b).den ∧ railCell (gammaEntry x a b).den c d := by
  obtain ⟨g,c,d,hg,hcd,ha,hb⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left b (rail_cell_positive h).1)
  rw [mul_comm] at ha hb
  subst a b
  obtain ⟨v,he⟩ := cell_scale_dvd h
  have hv : 0 < v := Nat.pos_of_mul_pos_left (he ▸ hx : 0 < g^2*v)
  have hs := (cell_scale_iff hr hg he).mp h
  have hm : v.Coprime 6 := (rail_six_unit hr).of_dvd_left (he ▸ dvd_mul_left _ _)
  have hd : (gammaEntry x (g*c) (g*d)).den = v := by
    rw [he,gamma_entry_scale hv hg]
    exact ((gamma_entry_full hv).mpr (rail_primitive hs hm hcd)).2
  exact ⟨g,c,d,hg,rfl,rfl,hcd,by rw [hd,he],by rw [hd]; exact hs⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
