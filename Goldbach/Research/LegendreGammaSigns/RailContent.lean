import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.RoundCells
import Topologies.PrimeModularSignatures
import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Topologies.PrimeModularSignatures ExactSpecies.FourRailPrimeSpecies
variable {x a b p g v : ℕ}

theorem rail_six_unit (hr : x%12 ∈ mod12UnitRailsFinset) : x.Coprime 6 := by
  have hm : x % 12 ≡ x [MOD 12] := Nat.mod_mod _ _
  have h := (hm.of_dvd (show 6 ∣ 12 by norm_num)).gcd_eq
  rw [Nat.coprime_iff_gcd_eq_one,← h]
  simp only [mod12UnitRailsFinset,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with hr|hr|hr|hr <;> rw [hr] <;> norm_num

theorem rail_dilation (hr : x%12 ∈ mod12UnitRailsFinset) (he : x = g^2*v) :
    x%12 = v%12 := by
  have hg : g.Coprime 6 := (rail_six_unit hr).of_dvd_left
    (he ▸ dvd_mul_of_dvd_left (dvd_pow_self g (by norm_num : 2 ≠ 0)) v)
  have hm := rough_purePk_mod12_rail_determined_by_factors hg
  have hs : g^2%12 = 1 := by
    rw [Nat.pow_mod]
    simp only [mod12UnitRailsFinset,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hm|hm|hm|hm <;> rw [hm]
  rw [he,Nat.mul_mod,hs,one_mul,Nat.mod_mod]

theorem rail_cell_positive (h : railCell x a b) : 0 < a ∧ 0 < b := by
  unfold railCell at h
  split at h
  · exact ⟨h.1,h.1.trans h.2.1⟩
  exact ⟨h.1,h.2.1⟩

theorem rail_common_source (h : railCell x a b) (hc : x.Coprime 6)
    (hp : p.Prime) (hx : p ∣ x) (hm : p ∣ 2*a*b) : p ∣ a ∧ p ∣ b := by
  have h6 : ¬p ∣ 6 := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hx)
  have h2 : ¬p ∣ 2 := fun he => h6 (he.trans (by norm_num))
  have h3 : ¬p ∣ 3 := fun he => h6 (he.trans (by norm_num))
  have hab : p ∣ a ∨ p ∣ b := hp.dvd_mul.mp
    ((hp.dvd_mul.mp (show p ∣ 2*(a*b) by rwa [←mul_assoc])).resolve_left h2)
  have hb : p ∣ 3*b^2 ↔ p ∣ b := by
    exact ⟨fun hd => hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left h3),
      fun hd => dvd_mul_of_dvd_right (dvd_pow hd (by norm_num : 2 ≠ 0)) _⟩
  have ha : ∀ c : ℕ, p ∣ c^2 ↔ p ∣ c :=
    fun c => ⟨hp.dvd_of_dvd_pow,fun hd => dvd_pow hd (by norm_num : 2 ≠ 0)⟩
  have he : p ∣ a ↔ p ∣ b := by
    unfold railCell at h
    split at h
    · rw [←ha a,←hb,←h.2.2,Nat.dvd_add_iff_left hx]
    have ho : p ∣ a^2 + (if x%12 = 7 then 3 else 1)*b^2 := h.2.2.1.symm ▸ hx
    have ht : p ∣ a^2 ↔ p ∣ (if x%12 = 7 then 3 else 1)*b^2 :=
      ⟨fun hd => (Nat.dvd_add_iff_right hd).mpr ho,
       fun hd => (Nat.dvd_add_iff_left hd).mpr ho⟩
    rw [←ha a,ht]
    split
    · exact hb
    rw [one_mul,ha]
  rcases hab with h1|h1
  · exact ⟨h1,he.mp h1⟩
  exact ⟨he.mpr h1,h1⟩

theorem rail_primitive (h : railCell x a b) (hc : x.Coprime 6) (hab : a.Coprime b) :
    x.Coprime (2*a*b) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hm
  obtain ⟨ha,hb⟩ := rail_common_source h hc hp hx hm
  exact hp.coprime_iff_not_dvd.mp (hab.of_dvd_left ha) hb

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
