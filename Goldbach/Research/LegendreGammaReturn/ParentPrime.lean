import Goldbach.Research.LegendreGammaReturn.CrescentReturn
import Goldbach.Research.LegendreGammaSigns.GammaDescent
import Goldbach.Research.LegendreGammaReturn.ParentShell
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.GammaAddress
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N x a b g v : ℕ}

/-- Scaling any parent representation gives a cell on the initial shell. -/
theorem lift_cell_unique (hx : x ∈ railRows N) (hg : 0 < g) (he : x = g^2*v)
    (hs : (railCells N x).card ≤ 1) :
    (railCells (N/g) v).card ≤ 1 := by
  have hi := (mem_filter.mp hx).1
  have hv := (mem_filter.mp (parent_rail hx hg he).1).1
  have hh (m : ℕ × ℕ) (hm : m ∈ railCells (N/g) v) :
      (g*m.1,g*m.2) ∈ railCells N x :=
    (mem_rail_cells hi _).mpr ((cell_scale_iff (mem_filter.mp hx).2 hg he).mpr
      ((mem_rail_cells hv _).mp hm))
  apply card_le_one.mpr
  intro j hj k hk
  have hp := card_le_one.mp hs _ (hh j hj) _ (hh k hk)
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.fst hp))
    (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.snd hp))

theorem parent_full (hx : x ∈ railRows N) (h : railCell x a b) :
    (gammaEntry x a b).den ∈
      fullRows (N / parentLift N (gammaEntry x a b).den) := by
  obtain ⟨he,c,d,ha,hb,hc,hr⟩ := gamma_decode hx h
  have hg := Nat.pos_of_mul_pos_right (ha ▸ (rail_cell_positive h).1 :
    0 < parentLift N (gammaEntry x a b).den*c)
  have hm := (parent_rail hx hg he).1
  obtain ⟨hi,hu⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm,(c,d),(mem_rail_cells hi _).mpr hr,
    rail_primitive hr (rail_six_unit hu) hc⟩

/-- Forgetting the unit test still identifies a prime at the contracted scale. -/
theorem singleton_den_prime (hx : x ∈ railRows N) (h : railCell x a b)
    (hs : (railCells N x).card ≤ 1) : (gammaEntry x a b).den.Prime := by
  have he := (gamma_decode hx h).1
  have hg : 0 < parentLift N (gammaEntry x a b).den := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_pow (by norm_num : 2 ≠ 0),zero_mul] at he
    exact (Nat.ne_of_lt (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1)) he.symm
  obtain ⟨hm,hn⟩ := parent_rail hx hg he
  obtain ⟨hi,hu⟩ := mem_filter.mp hm
  exact (rail_cell_read hi hn hu).mp ((single_rail_card hi).mpr
    ⟨(mem_filter.mp (parent_full hx h)).2,lift_cell_unique hx hg he hs⟩)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
