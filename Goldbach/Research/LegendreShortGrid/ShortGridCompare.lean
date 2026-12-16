import Goldbach.Research.LegendreShortGrid.ShortBankBalance
import Goldbach.Research.LegendreShortGrid.ShortBankRead
import Goldbach.Research.LegendreShortGrid.ShortBankEdges
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortOwnerCrossing
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
variable {N b x : ℕ}

theorem thin_bank_credit (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (h : 1 < shellBank N x ∧ shellBank N x ≤ gridRoot N) :
    clippedCredit N b x = 0 := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have hv := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have pp := small_bank_prime hm hr hb h.1 h.2
  have hd : shellBank N x ∣ x := bank_dvd _ hv
  have hu (p : ℕ) (hp : p.Prime) (hp' : p ∣ x) (hs : p ≤ gridRoot N) :
      p = shellBank N x :=
    (Nat.prime_dvd_prime_iff_eq hp pp).mp
      ((bank_support (z:=gridRoot N) hv hp).mpr ⟨hp',hs⟩)
  have hd' : digitSet (gridRoot N) b x = {shellBank N x} := by
    ext p
    rw [mem_singleton]
    constructor
    · intro ht
      obtain ⟨h1,_,h2,h3,_⟩ := digit_read ht
      exact hu _ h1 h3 h2
    rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hr _ pp hd,h.2⟩,pp⟩,hd⟩
  have he : bankEdges N b x = ∅ := by
    ext ⟨p,q⟩
    simp only [bankEdges,hd',mem_filter,mem_product,mem_singleton,notMem_empty,iff_false]
    exact fun ht => ht.2.1.ne (ht.1.1.trans ht.1.2.symm)
  have hnc : ¬bankCross N x := by
    intro ht
    have ht' := (bank_cross_exact hx).mp ht
    obtain ⟨hf,pa,pq,_⟩ := owner_cross_shape hx ht'
    obtain ⟨hst,haq,_⟩ := ht'
    have hpa := hu _ pa ((dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans (dvd_of_eq hf))
      (haq.le.trans hst)
    have hpq := hu _ pq ((dvd_mul_of_dvd_left (dvd_mul_left ..) _).trans (dvd_of_eq hf)) hst
    exact haq.ne (hpa.trans hpq.symm)
  simp [clippedCredit,hd',bankKept,he,hnc]

theorem outer_digit_set (hx : x ∈ shellSet N) :
    digitSet N (gridRoot N) x = clippedOuter N N x := by
  ext p
  rw [clipped_outer_mem hx le_rfl]
  simp only [digitSet,gapPrimes,mem_filter,mem_Ioc]
  tauto

/-- The promoted bilateral allowance recovers every clipped credit.
    A singleton column can only be paid by a separate mirror read. -/
theorem short_grid_dominance (hb : N < (b+1)^3) (hc : b ≤ gridRoot N)
    (hx : x ∈ headRows N b) :
    clippedCredit N b x + (bankProductsAt N N x).card ≤ bankAllowance N N x := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  by_cases ht : 1 < shellBank N x ∧ shellBank N x ≤ gridRoot N
  · rw [thin_bank_credit hb hx ht,zero_add,bankAllowance]
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have h := bilateral_row_balance hm hr hb (grid_root_le N) le_rfl
  rw [upper_digit_partition hm hr hb le_rfl,singletonCost,ite_eq_right ht,add_zero] at h
  have h1 := clipped_credit_upper hb hc hx
  rw [outer_digit_set hm] at h1
  rw [h]
  by_cases hp : x.Prime
  · rw [ite_eq_left (prime_clears_cut hm hp le_rfl)]
    rw [ite_eq_left hp] at h1
    linarith only [h1]
  rw [ite_eq_right hp] at h1
  exact (by linarith only [h1] : _ ≤ (bankProductsAt N N x).card +
    (clippedOuter N N x).card).trans (Nat.le_add_right ..)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
