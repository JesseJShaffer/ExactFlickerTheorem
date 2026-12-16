import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures CubicRSCTrapezoidGrammar
variable {N x g v : ℕ}

theorem parent_shell (hx : x ∈ shellSet N) (hg : 0 < g) (he : x = g^2*v) :
    v ∈ shellSet (N/g) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hh := Nat.mul_le_mul (Nat.div_mul_le_self N g) (Nat.div_mul_le_self N g)
  have hh' := Nat.mul_le_mul (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N/g)) hg)
    (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N/g)) hg)
  apply mem_Ioc.mpr
  constructor
  · apply (Nat.mul_lt_mul_left (pow_pos hg 2)).mp
    rw [←he,show g^2*(N/g*(N/g)) = N/g*g*(N/g*g) by ring]
    exact hh.trans_lt hl
  have h : v < (N/g+1)^2 := by
    apply (Nat.mul_lt_mul_left (pow_pos hg 2)).mp
    rw [←he,show g^2*(N/g+1)^2 = (N/g+1)*g*((N/g+1)*g) by ring]
    exact lt_of_lt_of_le (show x < (N+1)*(N+1) by nlinarith) hh'
  nlinarith only [h]

theorem parent_rail (hx : x ∈ railRows N) (hg : 0 < g) (he : x = g^2*v) :
    v ∈ railRows (N/g) ∧ 2 ≤ N/g := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  rw [rail_dilation hr he] at hr
  have h := parent_shell hi hg he
  refine ⟨mem_filter.mpr ⟨h,hr⟩,?_⟩
  have hv := (shell_bounds h).1
  have h5 : 5 ≤ v := by
    by_contra! hh
    have hm := Nat.mod_eq_of_lt (by linarith : v < 12)
    rw [hm] at hr
    simp only [mod12UnitRailsFinset,mem_insert,mem_singleton] at hr
    rcases hr with h|h|h|h <;> linarith
  by_contra! hc
  have ht : N/g ≤ 1 := Nat.le_of_lt_succ hc
  exact (by norm_num : ¬ (5:ℕ) ≤ 1*1+2*1)
    (h5.trans ((mem_Ioc.mp h).2.trans (Nat.add_le_add (Nat.mul_le_mul ht ht)
       (Nat.mul_le_mul_left 2 ht))))

theorem parent_phase (hx : x ∈ shellSet N) (hg : 0 < g) (he : x = g^2*v) :
    N/g = v.sqrt ∧
      N%g*(2*g*(N/g)+N%g)+(x-N*N) = g^2*(v-N/g*(N/g)) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (parent_shell hx hg he)
  constructor
  · exact Nat.eq_sqrt'.mpr ⟨by nlinarith,by nlinarith⟩
  have hs : g^2*(N/g*(N/g)) + N%g*(2*g*(N/g)+N%g) = N*N := by
    calc
      _ = (g*(N/g)+N%g)*(g*(N/g)+N%g) := by ring
      _ = _ := by rw [Nat.div_add_mod]
  rw [Nat.mul_sub]
  have h := Nat.sub_add_cancel (mem_Ioc.mp hx).1.le
  have ht := Nat.mul_le_mul_left (g^2) hl.le
  linarith only [h,hs,he,Nat.sub_add_cancel ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
