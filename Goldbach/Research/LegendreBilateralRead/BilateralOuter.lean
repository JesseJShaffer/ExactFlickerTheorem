import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

theorem unit_bank_rough (hx : x ∈ shellSet N) :
    shellBank N x = 1 ↔ isZRough (gridRoot N) x := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  constructor
  · intro h
    have hr := bank_residual_clear (gridRoot N) h0
    change isZRough _ (x / shellBank N x) at hr
    rwa [h,Nat.div_one] at hr
  intro h
  by_contra hn
  have hp := Nat.minFac_prime hn
  obtain ⟨hd,hl⟩ := (bank_support (z:=gridRoot N) h0 hp).mp (Nat.minFac_dvd _)
  exact hl.not_gt (above_bank_iff.mp h _ hp hd)

theorem unit_cut_balance (hx : x ∈ shellSet N) (hc : c ≤ N)
    (ho : shellBank N x = 1) :
    (clippedOuter N c x).card + (if isZRough c x then 1 else 0) = 1 := by
  have hr := above_bank_iff.mp ((unit_bank_rough hx).mp ho)
  have hle : (outerBand N x).card ≤ 1 := by
    apply le_of_not_gt
    intro h
    obtain ⟨p,hp⟩ := card_pos.mp (upper_pair_forces_lower hx
      ((mem_Ioc.mp hx).2.trans_lt (icbrtNat_spec _).2) h)
    obtain ⟨hs,hl⟩ := mem_filter.mp hp
    obtain ⟨pp,_,hd⟩ := (proper_read_on_shell hx).mp hs
    exact hl.not_gt (hr p pp hd)
  have he : isZRough c x ↔ (clippedOuter N c x).card = 0 := by
    rw [above_bank_iff,card_eq_zero,eq_empty_iff_forall_notMem]
    constructor
    · intro h p hp
      obtain ⟨_,hl,pp,hd⟩ := (clipped_outer_mem hx hc).mp hp
      exact hl.not_gt (h p pp hd)
    exact fun h p pp hd => lt_of_not_ge fun hl =>
      h p ((clipped_outer_mem hx hc).mpr ⟨hr p pp hd,hl,pp,hd⟩)
  split
  · rename_i h
    simp [he.mp h]
  rename_i hn
  exact le_antisymm ((card_filter_le ..).trans hle) (Nat.pos_of_ne_zero (mt he.mpr hn))

def residualInClip (N c x : ℕ) : ℕ :=
  if N < shellBank N x ∧ shellBank N x ≠ x ∧ x / shellBank N x ≤ c then 1 else 0

theorem large_bank_clip (hx : x ∈ shellSet N)
    (hh : gridRoot N < shellBank N x) :
    (clippedOuter N c x).card = residualInClip N c x := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hu : x < bankPart (gridRoot N) x * (gridRoot N+1)^2 := by
    refine ((mem_Ioc.mp hx).2.trans_lt (icbrtNat_spec _).2).trans_le ?_
    change (gridRoot N+1)^3 ≤ _
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hh
  have hm (p : ℕ) (hp : p ∈ outerBand N x) : p = x / shellBank N x := by
    have hd := outer_dvd_residue hx hp
    have pp := ((proper_read_on_shell hx).mp (mem_filter.mp hp).1).1
    exact (Nat.prime_dvd_prime_iff_eq pp ((bank_residual_prime h0 hu).resolve_left
      fun h => pp.not_dvd_one (h ▸ hd))).mp hd
  have he : (outerBand N x).card = 0 ↔ shellBank N x ≤ N ∨ shellBank N x = x :=
    upper_band_from_bank hx hu
  unfold residualInClip
  split
  · rename_i h
    have hl : 0 < (outerBand N x).card := Nat.pos_of_ne_zero fun hn =>
      (he.mp hn).elim h.1.not_ge h.2.1
    obtain ⟨p,hp⟩ := card_pos.mp hl
    exact le_antisymm ((card_filter_le ..).trans (outer_column_unique hx hu))
      (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,(hm _ hp).trans_le h.2.2⟩⟩)
  rename_i h
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  have hn := mt he.mpr (card_pos.mpr ⟨p,hp⟩).ne'
  exact h ⟨lt_of_not_ge (fun hn' => hn (.inl hn')),fun hv => hn (.inr hv),
    (hm _ hp).symm.trans_le hl⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
