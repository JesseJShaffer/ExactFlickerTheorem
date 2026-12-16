import Goldbach.Research.LegendreConicPairs.TowerChoice
import Goldbach.Research.LegendreConicPairs.PairDenominator
import Goldbach.Research.LegendreConicPairs.PairScale
import Goldbach.Research.LegendreConicPairs.PairLock
import Goldbach.Research.LegendreConicPairs.SplitReturn
import Goldbach.Research.LegendreConicPairs.ShearChoice
import Goldbach.Research.LegendreConicPairs.ArcMirror
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaSigns.RailContent

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N x a b m n : ℕ}

theorem tower_path_full (hx : x ∈ railRows N) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) (hf : x=m*n) (ht : m.Coprime n) :
    ∃ v ∈ (univ : Finset Bool) ×ˢ fullCells N x, pathRuler x a b v = m := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  obtain ⟨c,d,hc,h⟩ := split_returns_cell hx ha hu hf
  have hcd : c.Coprime d := by
    change c.gcd d = 1
    rcases h with h|h
    · exact (opposite_content hp ha hu hf hc h).symm.trans ht.gcd_eq_one
    exact (opposite_content hp ha hu (hf.trans (mul_comm ..)) hc h).symm.trans ht.symm.gcd_eq_one
  have hw : (c,d) ∈ fullCells N x := mem_filter.mpr
    ⟨(mem_rail_cells hi _).mpr hc,rail_primitive hc (rail_six_unit hr) hcd⟩
  rcases h with h|h
  · exact ⟨(false,c,d),mem_product.mpr ⟨mem_univ _,hw⟩,conic_mark hp ha hu hf
      (path_norm hc false) (by simpa [railOrient] using h)⟩
  exact ⟨(true,c,d),mem_product.mpr ⟨mem_univ _,hw⟩,conic_mark hp ha hu hf
    (path_norm hc true) (by simpa [railOrient] using across_flip h)⟩

theorem full_inventory (hx : x ∈ fullRows N) :
    2*(fullCells N x).card = 2^x.primeFactors.card := by
  have hb := rail_source_capacity hx
  obtain ⟨hr,⟨a,b⟩,hw,hu⟩ := mem_filter.mp hx
  have hi := (mem_filter.mp hr).1
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  rw [eft_tower_support hp] at hb
  apply le_antisymm hb
  have ha := (mem_rail_cells hi (a,b)).mp hw
  have h : x.primeFactors.powerset.card ≤ ((univ : Finset Bool) ×ˢ fullCells N x).card := by
    apply card_le_card_of_surjOn (fun v => (pathRuler x a b v).primeFactors)
    intro s hs
    obtain ⟨m,n,hf,ht,he⟩ := split_whole_towers hp (mem_powerset.mp hs)
    obtain ⟨v,hv,h⟩ := tower_path_full hr ha hu hf ht
    exact ⟨v,hv,(congrArg Nat.primeFactors h).trans he⟩
  simpa only [card_product,card_univ,Fintype.card_bool,card_powerset] using h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
