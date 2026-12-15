import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

def gridRoot (N : ℕ) := icbrtNat (N*N+2*N)

def bankProductsAt (N c x : ℕ) :=
  (Ioc (gridRoot N) c).filter fun d => d ∣ shellBank N x

def clippedOuter (N c x : ℕ) := (outerBand N x).filter (· ≤ c)

theorem grid_root_le (N : ℕ) : gridRoot N ≤ N := by
  exact le_of_not_gt fun h =>
    (show N*N+2*N < (N+1)^3 by nlinarith).not_ge
      ((Nat.pow_le_pow_left h 3).trans (icbrtNat_spec _).1)

theorem clipped_outer_mem (hx : x ∈ shellSet N) (hc : c ≤ N) :
    p ∈ clippedOuter N c x ↔ gridRoot N < p ∧ p ≤ c ∧ p.Prime ∧ p ∣ x := by
  rw [clippedOuter,mem_filter,outerBand,upperBand,mem_filter,proper_read_on_shell hx]
  exact ⟨fun h => ⟨h.1.2,h.2,h.1.1.1,h.1.1.2.2⟩,
    fun h => ⟨⟨⟨h.2.2.1,h.2.1.trans hc,h.2.2.2⟩,h.1⟩,h.2.1⟩⟩

/-- A composite short divisor is absorbed with its entire multiplicity.
    Any factor left outside the bank would make the product too large. -/
theorem short_composite_absorbed (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hd : d ∣ x) (hc : d ≤ N) (hn : ¬ d.Prime) :
    d ∣ shellBank N x := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he : d.Coprime (x / shellBank N x) := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpu
    have hz := above_bank_iff.mp (bank_residual_clear (gridRoot N) h0) _ hp hpu
    obtain ⟨v,rfl⟩ := hpd
    have hv : 0 < v := Nat.pos_of_dvd_of_pos ((dvd_mul_left v p).trans hd) h0
    have hv1 : 1 < v := lt_of_le_of_ne hv fun h => hn (by rwa [←h,mul_one])
    have hvb := above_head hv1
      ((bilateral_read.mp (show isZRough b (p*v) from fun a ha h => hr a ha (h.trans hd))).2)
    have ht := hvb.trans_le (Nat.minFac_le hv)
    exact (paired_cube_cut hb).not_ge ((Nat.mul_le_mul ht hz).trans (by rwa [mul_comm]))
  exact he.dvd_of_dvd_mul_right (by
    rw [Nat.mul_div_cancel' (show shellBank N x ∣ x from bank_dvd _ h0)]
    exact hd)

theorem upper_digit_partition (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hc : c ≤ N) :
    (placedDigits N x (gridRoot N) c).card =
      (bankProductsAt N c x).card + (clippedOuter N c x).card := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he : Disjoint (bankProductsAt N c x) (clippedOuter N c x) := by
    refine disjoint_left.mpr fun p hp ht => ?_
    obtain ⟨hl,_,pp,_⟩ := (clipped_outer_mem hx hc).mp ht
    exact hl.not_ge ((bank_support (z:=gridRoot N) h0 pp).mp (mem_filter.mp hp).2).2
  rw [← card_union_of_disjoint he]
  congr 1
  ext d
  rw [placed_digit_iff hx,mem_union,bankProductsAt,mem_filter,mem_Ioc,clipped_outer_mem hx hc]
  constructor
  · rintro ⟨hl,ht,hd⟩
    by_cases hp : d.Prime
    · exact Or.inr ⟨hl,ht,hp,hd⟩
    exact Or.inl ⟨⟨hl,ht⟩,short_composite_absorbed hx hr hb hd (ht.trans hc) hp⟩
  rintro (⟨⟨hl,ht⟩,hd⟩|⟨hl,ht,_,hd⟩)
  · exact ⟨hl,ht,hd.trans (bank_dvd _ h0)⟩
  exact ⟨hl,ht,hd⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
