import Goldbach.Research.LegendreConicPairs.ArcMirror
import Goldbach.Research.LegendreConicPairs.ArcPhase
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaCrossing.RailCells
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.FLogCurves.StageRulers
import Goldbach.Research.FLogCurves.RulerCuts
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
import LimitsAndBounds.GPFownershipRules
import ExactSpecies.PrimeEX.DehydratingPrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ExactSpecies.PrimeEX.DehydratingPrimeEx FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open LimitsAndBounds.GPFownershipRules
variable {N x : ℕ}

def fullCells (N x : ℕ) :=
  (railCells N x).filter fun c => x.Coprime (2*c.1*c.2)

def signedTag (x : ℕ) (t : ℤ) (v : Bool × (ℕ × ℕ)) :=
  railSigns x (railOrient v.1*t) v.2.1 v.2.2

theorem signedTag_injection (hx : x ∈ fullRows N) {t : ℤ}
    (ht : (x:ℤ) ∣ t^2+railShift x) :
    Set.InjOn (signedTag x t) ↑((univ : Finset Bool) ×ˢ fullCells N x) := by
  have hi := (mem_filter.mp (mem_filter.mp hx).1).1
  have h0 := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  rintro ⟨i,v⟩ hv ⟨j,w⟩ hw he
  obtain ⟨ha,hu⟩ := mem_filter.mp (mem_product.mp hv).2
  obtain ⟨hb,hv⟩ := mem_filter.mp (mem_product.mp hw).2
  obtain ⟨hs,h1,h2⟩ := rail_two_path_lock (i := i) (j := j) h0 ht
    ((mem_rail_cells hi v).mp ha) ((mem_rail_cells hi w).mp hb) hu hv he
  exact Prod.ext hs (Prod.ext h1 h2)

theorem rail_source_capacity (hx : x ∈ fullRows N) :
    2*(fullCells N x).card ≤ 2^(primeSupportFinset x).card := by
  obtain ⟨t,ht⟩ := full_slope hx
  have h : ((univ : Finset Bool) ×ˢ fullCells N x).card ≤
      (primeSupportFinset x).powerset.card := by
    exact card_le_card_of_injOn (signedTag x t)
      (fun _ _ => mem_powerset.mpr (filter_subset ..)) (signedTag_injection hx ht)
  simpa only [card_product,card_univ,Fintype.card_bool,card_powerset] using h

theorem rail_ruler_capacity (hx : x ∈ fullRows N) :
    2*(fullCells N x).card ≤ 2^plog (N*N+2*N) := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
  apply le_trans (rail_source_capacity hx)
  apply Nat.pow_le_pow_right (by norm_num)
  rw [←smallOmega_eq_card]
  exact (distinct_source_ceiling (Nat.zero_lt_of_lt hl)).trans (plog_mono hr)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
