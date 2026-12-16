import AxisCases
import AxisDepth
import BundleDepth
import ReciprocalSignal
import SignedAxisLaw
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N b x : ℕ}

/-- The only penalty for dropping the divisor's signal is a short lower pair
    whose opposite axis has height zero. -/
def exteriorPairPrice (N x : ℕ) : ℕ :=
  if axisDepth N x = 2 then 2*(bankProductsAt N N x).card else 0

def cofactorRow (N x : ℕ) : ℤ :=
  axisSign N x - ∑ d ∈ placedDigits N x (gridRoot N) N, axisSign N (x/d)

theorem fifth_axis_cap (hw : N*N+2*N < (b+1)^5) (hx : x ∈ headRows N b) :
    axisDepth N x < 5 := by
  obtain ⟨hm,_⟩ := mem_filter.mp hx
  have hd := Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) (bank_dvd (gridRoot N)
    (Nat.one_le_of_lt (mem_Ioc.mp hm).1))
  exact lt_of_not_ge fun h => (lt_irrefl _)
    (((axis_large_bank hx h).trans hd).trans_lt ((mem_Ioc.mp hm).2.trans_lt hw))

theorem cofactor_row_exact (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hw : N*N+2*N < (b+1)^5) (hx : x ∈ headRows N b) :
    cofactorRow N x + (exteriorPairPrice N x : ℤ) + (axisLoss N x : ℤ) =
      if x.Prime then 1 else 0 := by
  have hm := (mem_filter.mp hx).1
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have ht := fifth_axis_cap hw hx
  have he := signal_row hb hz hx
  rw [←signed_axis_law hb hz hx,←he]
  congr 1
  obtain ⟨hu,hd⟩ := signal_partition hb hx
  have h1 (d : ℕ) (h : d ∈ bankProductsAt N N x) :
      axisSign N (x/d) - signalCell N d (x/d) =
        (if axisDepth N x = 2 then 2 else 0 : ℤ) := by
    obtain ⟨hk,hv,hx',_⟩ := bank_product_depth hb hz hx h
    have hh : axisDepth N d = 2 := by rw [axisDepth,hv,hk]
    have ha := cell_depth N h0 hx'
    rw [hh] at ha
    have hu' : axisDepth N (x/d) ≤ 2 := by linarith only [ha,ht]
    interval_cases ax : axisDepth N (x/d) <;>
      norm_num [axisSign,signalCell,ha,hh,ax]
  have h2 (d : ℕ) (h : d ∈ clippedOuter N N x) :
      axisSign N (x/d) - signalCell N d (x/d) = 0 := by
    obtain ⟨hl,_,hp,_⟩ := (clipped_outer_mem hm le_rfl).mp h
    simp [signalCell,axisSign,upper_axis_zero hp hl]
  have hs : (∑ d ∈ placedDigits N x (gridRoot N) N,
      (axisSign N (x/d) - signalCell N d (x/d))) = (exteriorPairPrice N x : ℤ) := by
    rw [hu,sum_union hd,sum_congr rfl h1,sum_eq_zero h2,add_zero,sum_const,nsmul_eq_mul]
    unfold exteriorPairPrice
    split <;> push_cast <;> ring
  rw [sum_sub_distrib] at hs
  unfold cofactorRow
  linarith only [hs]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
