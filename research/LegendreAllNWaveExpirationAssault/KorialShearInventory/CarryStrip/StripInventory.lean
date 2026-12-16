import StripCore
import StripLag
import StripOrbit
import MixedShearCells
import ReciprocalCarry
import QuotaColumns
import PairExposure
import KorialInventory
import LiftedSupply
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N M b p : ℕ}

/-- A single unadjusted division on the composite shear. -/
def stripCells (N b p : ℕ) :=
  (gapPrimes (gridRoot N) N).filter fun q =>
    p*q*((N*N+2*N)/(p*q)) ∈ headRows N b

theorem strip_cells_exact (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hm : 2 ≤ M)
    (hp : p ∈ stripKeys b (gridRoot N) M) :
    stripCells N b p = shearRow N b p := by
  ext q
  rw [stripCells,mem_filter]
  constructor
  · rintro ⟨hq,hx⟩
    have ho := (shear_clip h2 hx).2.1.of_dvd_nat (dvd_mul_left ..)
    exact mem_filter.mpr ⟨hq,by rw [mate_address,shearMate,oddClip,ite_eq_left ho]; exact hx⟩
  intro hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  rw [(strip_mate h2 hb hm hp hq).2.1,←mate_address]
  exact (mem_filter.mp hq).2

theorem strip_cells_readout (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hm : 2 ≤ M)
    (hp : p ∈ stripKeys b (gridRoot N) M) :
    (stripCells N b p).card =
      smallOmega (Nat.gcd (upperKorial N) (∏ u ∈ shearCofactors N b p, u)) := by
  rw [strip_cells_exact hb h2 hm hp,smallOmega,
    upper_product_support h2 hb (strip_subset (le_trans (by norm_num) hm) _ _ hp)]

def stripInventory (N b M : ℕ) :=
  ∑ p ∈ stripKeys b (gridRoot N) M,
    p * ((shearCofactors N b p).card - (stripCells N b p).card - M)^2

theorem strip_inventory_eq (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hm : 2 ≤ M) :
    clippedSquare (headRows N b) (stripKeys b (gridRoot N) M) (upperSign N) M =
      stripInventory N b M := by
  apply sum_congr rfl
  intro p hp
  have ht := strip_subset (le_trans (by norm_num) hm) _ _ hp
  simp only [netSlots,upper_inventory_charge h2 hb ht,Int.toNat_sub,strip_cells_readout hb h2 hm hp]

theorem strip_cost_reduction (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hs : b ≤ gridRoot N) (hm : 2 ≤ M) :
    stripCost N b M ≤ 3*stripLags N b M + 5*stripInventory N b M := by
  rw [stripCost,strip_inventory_eq hb h2 hm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (strip_upper_le hb h2 hs (le_trans (by norm_num) hm))) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
