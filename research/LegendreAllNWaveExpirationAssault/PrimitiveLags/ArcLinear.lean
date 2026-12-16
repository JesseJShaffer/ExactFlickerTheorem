import ArcActive
import ArcColumns
import ArcBudget
import ArcRuler
import ActiveScale
import ArcGrid
import ArcProjection
import ArcDenominator
import ArcMultiplicity
import CrossoverFloor
import PairReceiver
import RailContent
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N H K : ℕ}

theorem arc_live_budget (hh : H ≤ N) (hk : K ≤ H) :
    H*K ≤ 2*(arcSheet N H K).card + 2*∑ t ∈ range H, (arcActive N t K).card := by
  have h := sum_le_sum (s:=range H) fun t ht =>
    active_row_cost ((mem_range.mp ht).trans_le hh) K
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,←arc_sheet_card] at h
  linarith only [h,arc_joint_cost hh hk]

theorem arc_fixed_supply (hn : 2^94 ≤ N) :
    N ≤ 32768*(arcSheet N (N/2^21) 512).card := by
  let H := N/2^21
  have h1 : 2^72 ≤ H := (Nat.le_div_iff_mul_le (by norm_num : 0 < (2:ℕ)^21)).mpr
    (le_trans (by norm_num : (2:ℕ)^72*2^21 ≤ 2^94) hn)
  have h2 : 512 ≤ H := (by norm_num : 512 ≤ (2:ℕ)^72).trans h1
  have h3 : H ≤ N := Nat.div_le_self ..
  have hg : 8*512^2*H ≤ N := by
    rw [show 8*512^2=(2:ℕ)^21 by norm_num]
    exact Nat.mul_div_le ..
  have hb : N ≤ 2^22*H := by
    have hi := Nat.lt_mul_div_succ N (by norm_num : 0 < (2:ℕ)^21)
    change N<2^21*(H+1) at hi
    linarith only [hi,h2]
  have hl := active_lower h3 512 72
  have hm := active_middle_total h3 hg (by norm_num : 2 ≤ (2:ℕ)^24)
  have ha := active_bands h3 512 (2^24)
  rw [←pow_mul,show 24*3=72 by rfl] at ha
  change N ≤ 32768*(arcSheet N H 512).card
  linarith only [h1,hb,hl,hm,ha,arc_live_budget h3 h2]

theorem conic_initial_screen (N : ℕ) : conicScreen N 3 = railRows N := by
  apply filter_eq_self.mpr
  intro x hx p hp hd
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have hm := mem_Icc.mp hi
  have hc := (rail_six_unit (mem_filter.mp hx).2).of_dvd_left hd
  apply hp.coprime_iff_not_dvd.mp hc
  obtain ⟨hl,hu⟩ := hm
  interval_cases p <;> norm_num

/-- No prime existence hypothesis. This counts primitive cells with multiplicity.
Only the first chart with its original orientation is needed for the lower bound. -/
theorem initial_cell_linear (hn : 2^94 ≤ N) :
    N ≤ 32768 * conicFirst N 3 := by
  let H := N/2^21
  have hh : H ≤ N := Nat.div_le_self ..
  have hg : 8*512^2*H ≤ N := by
    rw [show 8*512^2=(2:ℕ)^21 by norm_num]
    exact Nat.mul_div_le ..
  rw [conicFirst,conic_initial_screen]
  have hs : arcRows N H 512 ⊆ railRows N :=
    (arc_full hg).trans (filter_subset ..)
  exact (arc_fixed_supply hn).trans (Nat.mul_le_mul_left _
    ((arc_cell_balance hh hg).trans (sum_le_sum_of_subset hs)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
