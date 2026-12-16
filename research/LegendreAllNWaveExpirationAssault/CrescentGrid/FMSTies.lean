import FMSEnergy
import FMSBands
import FMSContrast
import SquareBitmapCost
import ReciprocalSignal
import FifthPressure
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b x : ℕ}

theorem lone_low_or_repeat (h2 : 2 ≤ b) (hc : N < (b+1)^3)
    (hx : x ∈ headRows N b) (hl : lowRead N b x = 1)
    (ho : x ∉ squareShadow N b (gridRoot N)) :
    1 < shellBank N x ∧ shellBank N x ≤ gridRoot N := by
  have hm := (mem_filter.mp hx).1
  have hr := (mem_filter.mp hx).2
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (placedDigits N x b (gridRoot N)).card = 1 from hl)
  have hi : (primeDivisorSupport x).filter (· ≤ gridRoot N) = {p} := by
    rw [←hp,fms_low_support h2 hc hx]
    have hd : 1 ≤ shellBank N x := Nat.pos_of_dvd_of_pos (bank_dvd (gridRoot N) h0) h0
    ext q
    rw [mem_filter,mem_primeDivisorSupport_iff h0,mem_primeDivisorSupport_iff hd]
    exact ⟨fun ⟨⟨pp,dv⟩,hz⟩ => ⟨pp,(bank_support h0 pp).mpr ⟨dv,hz⟩⟩,
      fun ⟨pp,dv⟩ => by
        obtain ⟨dd,hz⟩ := (bank_support h0 pp).mp dv
        exact ⟨⟨pp,dd⟩,hz⟩⟩
  obtain ⟨hs,hz⟩ := mem_filter.mp (show p ∈ (primeDivisorSupport x).filter (· ≤ gridRoot N)
    from hi.symm ▸ mem_singleton_self p)
  obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff h0).mp hs
  have hg : p ∈ gapPrimes b (gridRoot N) := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hr _ pp dp,hz⟩,pp⟩
  have he : eDepthExec x p = 1 := le_antisymm
    (le_of_not_gt fun h => ho (visible_square_row hm hg ((depth_gate (k:=2) pp h0).mp h)))
    ((depth_gate pp h0).mpr (by rwa [pow_one]))
  change 1 < bankPart (gridRoot N) x ∧ bankPart (gridRoot N) x ≤ gridRoot N
  rw [bankPart,hi,prod_singleton,he,pow_one]
  exact ⟨pp.one_lt,hz⟩

theorem double_zero_cover (h2 : 2 ≤ b) (hc : N < (b+1)^3) :
    doubleZeroRows N b ⊆ squareShadow N b (gridRoot N) ∪ foldedSingles N b := by
  intro x hx
  obtain ⟨hr,hs,hh⟩ := mem_filter.mp hx
  refine mem_union.mpr (or_iff_not_imp_left.mpr fun ho => mem_filter.mpr ⟨hr,?_⟩)
  have ht := lone_low_or_repeat h2 hc hr hs ho
  have he : bankProductsAt N N x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
    obtain ⟨hi,hv⟩ := mem_filter.mp hd
    exact (mem_Ioc.mp hi).1.not_ge ((Nat.le_of_dvd (Nat.zero_lt_of_lt ht.1) hv).trans ht.2)
  rw [singletonCost,ite_eq_left ht]
  rwa [highRead,(signal_partition hc hr).1,he,empty_union] at hh

theorem double_zero_bound (hn : 30 ≤ N) :
    let b := fifthMark N
    let z := gridRoot N
    (doubleZeroRows N b).card + 2*N/z ≤ 2*N/b + 2*(gapPrimes b z).card := by
  obtain ⟨h2,hz,hc,_⟩ := fifth_scales hn
  have hl := (card_le_card (double_zero_cover h2 hc)).trans (card_union_le ..)
  have he := square_shadow_bound (N:=N) (by linarith : 1 ≤ fifthMark N) hz
  linarith only [hl,he,folded_single_bound hc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
