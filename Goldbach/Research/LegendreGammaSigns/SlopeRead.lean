import Goldbach.Research.LegendreGammaSigns.SlopeNormalize
import Goldbach.Research.LegendreGammaSigns.SlopeGrid
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.RoundCells
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Topologies.PrimeModularSignatures
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures CubicRSCTrapezoidGrammar
variable {N x : ℕ}

theorem slope_read (hx : x ∈ railRows N) :
    x ∈ fullRows N ↔ slopeHit (railShift x) x := by
  refine ⟨full_slope,fun he => ?_⟩
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  obtain ⟨u,v,h0,ha,hb,hd,hs⟩ := slope_grid he hl (by nlinarith)
  have go (a b : ℕ) (hw : railCell x a b)
      (ht : ∀ p : ℕ, p ∣ a → p ∣ b → p ∣ u.natAbs ∧ p ∣ v.natAbs)
      (hy : u^2+railShift x*v^2 = x ∨ u^2+railShift x*v^2 = (x:ℤ)*3 ∨
        u^2+railShift x*v^2 = -(x:ℤ)) : x ∈ fullRows N :=
    mem_filter.mpr ⟨hx,(a,b),(mem_rail_cells hi _).mpr hw,
      slope_unit (Nat.zero_lt_of_lt hl) (rail_six_unit hr) hw hs ht hy⟩
  by_cases ht : x%12 = 11
  · have h1 : u^2+railShift x*v^2 = -(3*v^2-u^2) := by rw [railShift,ite_eq_left ht]; ring
    rw [h1,dvd_neg] at hd
    have h2 := inert_norm_exact ht h0 ha hb hd
    obtain ⟨c,d,h3,h4⟩ := normalize_reflected ht ha h2
    apply go c d (by rwa [railCell,ite_eq_left ht]) h4
    apply Or.inr
    apply Or.inr
    have hi' : (u.natAbs:ℤ)^2+x=3*(v.natAbs:ℤ)^2 := by exact_mod_cast h2
    rw [Int.natAbs_sq,Int.natAbs_sq] at hi'
    rw [h1]
    linarith
  let k : ℕ := if x%12=7 then 3 else 1
  have hk : railShift x = (k:ℤ) := by
    rw [railShift,ite_eq_right ht]
    unfold k
    split <;> norm_num
  have hj : roundRoute k x := by
    by_cases h7 : x%12=7
    · exact Or.inr ⟨ite_eq_left h7,h7⟩
    refine Or.inl ⟨ite_eq_right h7,?_⟩
    simp only [mod12UnitRailsFinset,mem_insert,mem_singleton,h7,ht,or_false] at hr
    rw [←Nat.mod_mod_of_dvd x (by norm_num : 4 ∣ 12)]
    rcases hr with hr|hr <;> rw [hr]
  have hz : 0 < u.natAbs+v.natAbs := Nat.pos_of_ne_zero fun h =>
    h0 (Prod.ext (Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h).1)
      (Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h).2))
  have hi' : u^2+railShift x*v^2 = ((u.natAbs^2+k*v.natAbs^2:ℕ):ℤ) := by
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Int.natAbs_sq,Int.natAbs_sq]
  rw [hi',Int.natCast_dvd_natCast] at hd
  obtain ⟨hv,c,d,h3,h4⟩ := normalize_positive hj (shell_bounds hi).2 hz ha hb hd
  apply go c d (by rw [railCell,ite_eq_right ht]; exact h3) h4
  rw [hi']
  rcases hv with h|h
  · exact Or.inl (by rw [h])
  exact Or.inr (Or.inl (by rw [h]; push_cast; rfl))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
