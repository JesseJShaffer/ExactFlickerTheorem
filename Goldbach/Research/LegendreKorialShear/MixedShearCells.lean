import Goldbach.Research.LegendreKorialShear.PairBandRead
import Goldbach.Research.LegendreKorialShear.PhaseSupply
import Goldbach.Research.LegendreKorialShear.LiftedSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
variable {N b p q x : ℕ}

/-- The two quotient digits determine the unique candidate at the composite modulus. -/
def shearRow (N b p : ℕ) := (gapPrimes (gridRoot N) N).filter fun q =>
  mixedAddress N p q ∈ headRows N b

theorem shear_cell_iff (hp : 0 < p) (hq : q ∈ gapPrimes (gridRoot N) N) :
    let U := N*N+2*N
    q ∈ shearRow N b p ↔
      U%q + q*(U/q%p) + (if Odd (U/q/p) ∨ U/q/p = 0 then 0 else p*q) < 2*N ∧
      isZRough b (mixedAddress N p q) := by
  intro U
  have ht := mixed_endpoint_carry (N:=N) hp (mem_filter.mp hq).2.pos
  dsimp only at ht
  simp only [shearRow,mem_filter,hq,true_and,headRows,shellSet,mem_Ioc]
  dsimp only [U]
  exact and_congr_left' ⟨fun h => by linarith only [h.1,ht],
    fun h => ⟨by linarith only [h,ht], by rw [add_assoc] at ht; exact Nat.le.intro ht⟩⟩

theorem shear_clip (h2 : 2 ≤ b) (hx : x ∈ headRows N b) :
    x ∈ shellSet N ∧ Odd x ∧ isZRough b x := by
  obtain ⟨h,hr⟩ := mem_filter.mp hx
  exact ⟨h,Nat.not_even_iff_odd.mp fun he =>
    (above_bank_iff.mp hr 2 Nat.prime_two (even_iff_two_dvd.mp he)).not_ge h2,hr⟩

theorem shear_cross (hp : p ∈ gapPrimes b (gridRoot N))
    (hx : x ∈ strikeOn (headRows N b) p) (hq : q ∈ outerBand N x) :
    (p,q) ∈ crossedAt (gridRoot N) x := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  exact mem_product.mpr ⟨(gap_hits ha (grid_root_le N)) ▸ mem_filter.mpr ⟨hp,hd⟩,hq⟩

theorem shear_row_union (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    shearRow N b p = (strikeOn (headRows N b) p).biUnion (outerBand N) := by
  ext q
  rw [shearRow,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨hq,ha⟩
    refine ⟨mixedAddress N p q,mem_filter.mpr ⟨ha,?_⟩,?_⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_right p q) _
    rw [←read_upper_band ha]
    exact mem_filter.mpr ⟨hq,dvd_mul_of_dvd_left (dvd_mul_left q p) _⟩
  rintro ⟨x,hx,hq⟩
  have ha := (mem_filter.mp hx).1
  obtain ⟨hs,ho,hr⟩ := shear_clip h2 ha
  have e := mixed_address_exact hs ho hr (paired_cube_cut hb) (shear_cross hp hx hq)
  rw [←read_upper_band ha] at hq
  exact ⟨(mem_filter.mp hq).1,e.2.symm ▸ ha⟩

theorem shear_disjoint (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    (↑(strikeOn (headRows N b) p) : Set ℕ).PairwiseDisjoint (outerBand N) := by
  have hh := crossed_unique_on_clip (A:=headRows N b) (fun _ h => shear_clip h2 h)
    (paired_cube_cut hb)
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro q hq hq'
  exact disjoint_left.mp (hh (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne)
    (shear_cross hp hx hq) (shear_cross hp hy hq')

theorem shear_strike_charge (h2 : 2 ≤ b) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b (gridRoot N)) :
    strikeMass (upperSign N) (headRows N b) p =
      ((strikeOn (headRows N b) p).card : ℤ) - (shearRow N b p).card := by
  rw [strikeMass,shear_row_union h2 hb hp,card_biUnion (shear_disjoint h2 hb hp)]
  simp only [upperSign,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_sum]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
