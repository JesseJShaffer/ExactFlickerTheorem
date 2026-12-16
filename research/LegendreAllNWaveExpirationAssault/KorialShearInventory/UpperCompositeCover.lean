import MixedShearCells
import TransposedPairDebt
import PhaseSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge

variable {N b q x : ℕ}

/-- Maximum first owner before reading either digit in the upper column. -/
def shearWall (N q : ℕ) := min (q-1) (Nat.sqrt ((N*N+2*N)/q))

def exteriorHits (N b q : ℕ) :=
  (strikeOn (headRows N b) q).filter fun x => (x/q).Prime

theorem upper_root_le (hq : q ∈ gapPrimes (gridRoot N) N) :
    Nat.sqrt ((N*N+2*N)/q) ≤ gridRoot N := by
  have hl := (mem_Ioc.mp (mem_filter.mp hq).1).1
  by_contra! h
  have ht := Nat.le_sqrt.mp h
  have ha := (Nat.le_div_iff_mul_le (mem_filter.mp hq).2.pos).mp ht
  have he := (Nat.mul_le_mul_left ((gridRoot N+1)*(gridRoot N+1)) hl).trans ha
  rw [←sq,←pow_succ] at he
  exact (icbrtNat_spec (N*N+2*N)).2.not_ge he

theorem shear_wall_le (hq : q ∈ gapPrimes (gridRoot N) N) :
    shearWall N q ≤ gridRoot N := (min_le_right ..).trans (upper_root_le hq)

theorem composite_upper_predecessor (hq : q ∈ gapPrimes (gridRoot N) N)
    (hx : x ∈ strikeOn (headRows N b) q) :
    ¬(x/q).Prime ↔ ∃ p ∈ gapPrimes b (shearWall N q), p ∣ x := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  have he := Nat.mul_div_cancel' hd
  obtain ⟨hs,hc⟩ := mem_filter.mp ha
  obtain ⟨h,pr⟩ := mem_filter.mp hq
  have hN := (mem_Ioc.mp h).2
  have hU := (mem_Ioc.mp hs).2
  have hu : N < x/q := (reciprocal_shell_cut (d:=q) (u:=x/q) (by rwa [he])).mp hN
  have hi := pr.one_lt.trans (hN.trans_lt hu)
  have hr := cofactor_square_horizon_first_owner_iff pr (hN.trans hu.le)
    (show q*(x/q) ≤ N*N+2*N by rwa [he])
  rw [he] at hr
  constructor
  · intro hn
    have ht := Nat.le_sqrt.mpr (by rw [←sq]; exact (Nat.minFac_sq_le_self
      (Nat.zero_lt_of_lt hi) hn).trans (Nat.div_le_div_right hU) :
      (x/q).minFac*(x/q).minFac ≤ (N*N+2*N)/q)
    have hm := Nat.minFac_prime hi.ne'
    have hl := (ht.trans (upper_root_le hq)).trans_lt (mem_Ioc.mp h).1
    obtain ⟨p,pp,hw,hdv⟩ := hr.mp ⟨_,hm,hl,(Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd)⟩
    have dp := hdv.trans (Nat.div_dvd_of_dvd hd)
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hc p pp dp,hw⟩,pp⟩,dp⟩
  rintro ⟨p,hp,hpx⟩ hpr
  have hl := (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (shear_wall_le hq)
  obtain ⟨a,pa,he',hd'⟩ := hr.mp ⟨p,(mem_filter.mp hp).2,hl.trans_lt (mem_Ioc.mp h).1,hpx⟩
  have hh := (Nat.prime_dvd_prime_iff_eq pa hpr).mp hd'
  exact hu.not_ge (hh ▸ (he'.trans (shear_wall_le hq)).trans (grid_root_le N))

theorem upper_composite_cover (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hq : q ∈ gapPrimes (gridRoot N) N) :
    ((strikeOn (headRows N b) q).filter fun x => ¬(x/q).Prime) =
    (shearColumn N b (gapPrimes b (shearWall N q)) q).image (fun p => mixedAddress N p q) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,hc⟩
    obtain ⟨p,hp,hdp⟩ := (composite_upper_predecessor hq hx).mp hc
    obtain ⟨ha,hdq⟩ := mem_filter.mp hx
    obtain ⟨hl,hz⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hp' : p ∈ gapPrimes b (gridRoot N) := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hl,hz.trans (shear_wall_le hq)⟩,(mem_filter.mp hp).2⟩
    obtain ⟨hs,ho,hr⟩ := shear_clip h2 ha
    have eq := (mixed_address_exact hs ho hr (paired_cube_cut hb) (shear_cross (q:=q) hp'
      (x:=x) (mem_filter.mpr ⟨ha,hdp⟩)
      (by rw [←read_upper_band ha]; exact mem_filter.mpr ⟨hq,hdq⟩))).2
    exact ⟨p,mem_filter.mpr ⟨hp,mem_filter.mpr ⟨hq,eq.symm ▸ ha⟩⟩,eq⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hx : mixedAddress N p q ∈ strikeOn (headRows N b) q :=
    mem_filter.mpr ⟨(mem_filter.mp he).2,dvd_mul_of_dvd_left (dvd_mul_left q p) _⟩
  exact ⟨hx,(composite_upper_predecessor hq hx).mpr
    ⟨p,hp,dvd_mul_of_dvd_left (dvd_mul_right p q) _⟩⟩


theorem upper_composite_count (hb : N < (b+1)^3) (h2 : 2 ≤ b)
    (hq : q ∈ gapPrimes (gridRoot N) N) :
    (strikeOn (headRows N b) q).card ≤ (exteriorHits N b q).card +
      (shearColumn N b (gapPrimes b (gridRoot N)) q).card := by
  have h := card_filter_add_card_filter_not (s:=strikeOn (headRows N b) q) (fun x => (x/q).Prime)
  rw [upper_composite_cover hb h2 hq] at h
  refine h.ge.trans (Nat.add_le_add_left (card_image_le.trans (card_le_card ?_)) _)
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hl,ht⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hl,ht.trans (shear_wall_le hq)⟩,(mem_filter.mp hp).2⟩,he⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
