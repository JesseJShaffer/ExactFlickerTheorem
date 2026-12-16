import ArcGrid
import ArcRuler
import RailContent
import RailCells
import RoundCells
import CrossoverFloor
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures
variable {x a b N H K : ℕ}

theorem arc_gaussian_rails (ho : (a+b)%2 = 1) (h : a.Coprime b) (he : a^2+b^2=x) :
    x%12 = 1 ∨ x%12 = 5 := by
  have hs (t : ℕ) : t^2%4 = t%2 := by
    rw [Nat.pow_mod,← Nat.mod_mod_of_dvd t (by norm_num : 2 ∣ 4)]
    have hu := Nat.mod_lt t (by norm_num : 0 < 4)
    interval_cases t%4 <;> norm_num
  have hx : x%4 = 1 := by
    rw [←he,Nat.add_mod,hs,hs]
    rw [Nat.add_mod] at ho
    rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;> rw [ha,hb] at ho ⊢ <;>
        norm_num at ho
  have ht (t : ℕ) : t^2%3 = 0 ∨ t^2%3 = 1 := by
    rw [Nat.pow_mod]
    have hu := Nat.mod_lt t (by norm_num : 0 < 3)
    interval_cases t%3 <;> norm_num
  have h3 : x%3 ≠ 0 := by
    rw [←he,Nat.add_mod]
    have hh : a^2%3=0 → b^2%3=0 → False := fun ha hb =>
      Nat.prime_three.coprime_iff_not_dvd.mp (h.of_dvd_left
        (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ha)))
          (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hb))
    rcases ht a with ha|ha <;> rcases ht b with hb|hb
    · exact (hh ha hb).elim
    all_goals rw [ha,hb]; norm_num
  rw [←Nat.mod_mod_of_dvd x (by norm_num : 4 ∣ 12)] at hx
  rw [←Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 12)] at h3
  have hu := Nat.mod_lt x (by norm_num : 0 < 12)
  interval_cases x%12 <;> norm_num at hx <;> norm_num at h3 <;> norm_num

def arcDen (N : ℕ) (v : ℕ × ℕ) := arcValue N v.1 v.2

def arcRows (N H K : ℕ) := (arcSheet N H K).image (arcDen N)

theorem arc_read {v : ℕ × ℕ} (hn : 8*K^2*H ≤ N) (hv : v ∈ arcSheet N H K) :
    let x := arcDen N v
    let c := arcPoint N v.1 v.2
    x ∈ fullRows N ∧ railCell x c.1 c.2 ∧ x.Coprime (2*c.1*c.2) := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hv
  obtain ⟨ht,hi⟩ := mem_product.mp hm
  obtain ⟨hs,ha,hab,_⟩ := arc_grid (mem_range.mp ht) (mem_range.mp hi) hn
  let x := arcDen N v
  let c := arcPoint N v.1 v.2
  have hr : x%12 = 1 ∨ x%12 = 5 := arc_gaussian_rails (arc_step_odd _) hc rfl
  have h1 : x%12 ∈ mod12UnitRailsFinset := by
    simp only [mod12UnitRailsFinset,mem_insert,mem_singleton]
    exact hr.imp_right Or.inl
  have hw : roundCell 1 x c.1 c.2 := ⟨ha,ha.trans hab,by rw [one_mul]; rfl,fun _ => hab⟩
  have hl : railCell x c.1 c.2 := by
    rcases hr with h|h <;> simpa only [railCell,h,show (1:ℕ) ≠ 7 by norm_num,
      show (1:ℕ) ≠ 11 by norm_num,show (5:ℕ) ≠ 7 by norm_num,show (5:ℕ) ≠ 11 by norm_num,
      ite_false] using hw
  have hd := rail_primitive hl (rail_six_unit h1) hc
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h1⟩,c,(mem_rail_cells hs c).mpr hl,hd⟩,hl,hd⟩

theorem arc_full (hn : 8*K^2*H ≤ N) : arcRows N H K ⊆ fullRows N := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact (arc_read hn hv).1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
