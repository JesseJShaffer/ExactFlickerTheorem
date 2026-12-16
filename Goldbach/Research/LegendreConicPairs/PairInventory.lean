import Goldbach.Research.LegendreConicPairs.PairDenominator
import Goldbach.Research.LegendreConicPairs.PairLock
import Goldbach.Research.LegendreConicPairs.ShearChoice
import Goldbach.Research.LegendreConicPairs.SplitReturn
import Goldbach.Research.LegendreConicPairs.ArcMirror
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x a b : ℕ}

theorem path_cover (hx : x ∈ railRows N) (ha : railCell x a b)
    (hu : x.Coprime (2*a*b)) :
    (pathCells N x).image (pathRuler x a b) = x.divisors := by
  have hi := (mem_filter.mp hx).1
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  ext m
  rw [mem_image,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨i,c,d⟩,hv,rfl⟩
    have hc := (mem_rail_cells hi (c,d)).mp (mem_product.mp hv).2
    exact ⟨⟨_,(path_decomposition hp ha hu hc i).1⟩,hp.ne'⟩
  rintro ⟨⟨n,he⟩,_⟩
  obtain ⟨c,d,hc,h⟩ := split_returns_cell hx ha hu he
  have go (i : Bool) : (i,c,d) ∈ pathCells N x :=
    mem_product.mpr ⟨mem_univ i,(mem_rail_cells hi _).mpr hc⟩
  rcases h with h|h
  · exact ⟨_,go false,conic_mark hp ha hu he (path_norm hc false)
      (by simpa only [railOrient,Bool.false_eq_true,ite_false,one_mul] using h)⟩
  exact ⟨_,go true,conic_mark hp ha hu he (path_norm hc true)
    (by simpa only [railOrient,ite_true,neg_mul,one_mul] using across_flip h)⟩

/-- Each of the two orientations reads one member of a full divisor pair. -/
theorem rail_total_divisors (hx : x ∈ fullRows N) :
    2*(railCells N x).card = x.divisors.card := by
  obtain ⟨hr,⟨a,b⟩,hw,hu⟩ := mem_filter.mp hx
  have hi := (mem_filter.mp hr).1
  have ha := (mem_rail_cells hi (a,b)).mp hw
  rw [←path_cover hr ha hu,card_image_of_injOn (path_injective hi ha hu)]
  simp only [pathCells,card_product,card_univ,Fintype.card_bool]

theorem rail_total_hits (hx : x ∈ fullRows N) :
    (railCells N x).card = trapezoid_hitCount 6 N x + 1 := by
  obtain ⟨hi,hr⟩ := mem_filter.mp (mem_filter.mp hx).1
  have h6 : x ∈ unitShell 6 N := mem_filter.mpr ⟨hi,rail_six_unit hr⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two
    ((rail_total_divisors hx).trans (hit_read (by norm_num) h6).symm)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
