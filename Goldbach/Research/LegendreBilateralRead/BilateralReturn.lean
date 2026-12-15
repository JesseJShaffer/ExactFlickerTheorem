import Goldbach.Research.LegendreBilateralRead.BilateralMirror
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

variable {a : ℕ}

def earlyReturn (N c a x : ℕ) :=
  if 1 < shellBank N x ∧ shellBank N x ≤ gridRoot N then
    mirrorCount (gridRoot N) c a (x / shellBank N x) else 0

def returnTotal (N b c a : ℕ) :=
  ∑ x ∈ (shellSet N).filter (isZRough b), earlyReturn N c a x

theorem mirror_bound (hx : x ∈ shellSet N) (hr : isZRough b x) (hb : N < (b+1)^3)
    (hc : c ≤ N) (a : ℕ) : earlyReturn N c a x ≤ singletonCost N c x := by
  unfold earlyReturn singletonCost
  split
  · rename_i h
    have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
    have hv : 0 < x / shellBank N x :=
      Nat.div_pos (Nat.le_of_dvd h0 (bank_dvd _ h0)) (Nat.zero_lt_of_lt h.1)
    rw [mirror_count_read hv,single_cells hx hr hb hc h.2]
    exact card_le_card fun p hp => mem_filter.mpr
      ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  exact le_rfl

/-- The only missing cells have both factors above a. A repeated upper
    factor on the diagonal contributes one cell. -/
theorem mirror_complete (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hc : c ≤ N)
    (ha : x < shellBank N x * (a+1)^2) : earlyReturn N c a x = singletonCost N c x := by
  unfold earlyReturn singletonCost
  split
  · rename_i h
    let q := shellBank N x
    let v := x/q
    have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
    have he : q*v = x := Nat.mul_div_cancel' (bank_dvd _ h0)
    have hv : N < v := (reciprocal_shell_cut (show q*v ∈ shellSet N by rwa [he])).mp
      (h.2.trans (grid_root_le N))
    have hu : v < (a+1)^2 := Nat.lt_of_mul_lt_mul_left (he.trans_lt ha)
    rw [mirror_count_read (Nat.zero_lt_of_lt hv),single_cells hx hr hb hc h.2]
    congr 1
    ext p
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hp => ⟨fun h' => h'.1,fun hd => ⟨hd,?_,?_⟩⟩
    · have hw : 1 < v/p := by
        apply lt_of_not_ge
        intro hl
        exact hv.not_ge ((Nat.mul_div_cancel' hd).symm.trans_le
          ((Nat.mul_le_mul ((mem_Ioc.mp hp).2.trans hc) hl).trans (by simp)))
      have hr' : isZRough (gridRoot N) v := bank_residual_clear _ h0
      have ht : isZRough (gridRoot N) (v/p) :=
        fun r hr he' => hr' _ hr (he'.trans (Nat.div_dvd_of_dvd hd))
      exact (above_head hw ht).trans_le (Nat.minFac_le (Nat.zero_lt_of_lt hw))
    apply le_of_not_gt
    intro hlt
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hlt
    rw [sq] at hu
    exact hu.not_ge ((Nat.mul_le_mul h1 h2).trans_eq (Nat.mul_div_cancel' hd))
  rfl

theorem mirror_gap_local (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hc : c ≤ N)
    (hg : earlyReturn N c a x < singletonCost N c x) :
    (shellBank N x).Prime ∧ b < shellBank N x ∧
    shellBank N x ≤ (N*N+2*N)/((a+1)^2) := by
  have hh : 1 < shellBank N x ∧ shellBank N x ≤ gridRoot N := by
    by_contra h
    simp [earlyReturn,singletonCost,h] at hg
  have hp := small_bank_prime hx hr hb hh.1 hh.2
  have hd : shellBank N x ∣ x := bank_dvd _ (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
  refine ⟨hp,above_bank_iff.mp hr _ hp hd,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
  exact le_trans (le_of_not_gt fun ha => hg.ne (mirror_complete hx hr hb hc ha)) (mem_Ioc.mp hx).2

theorem mirror_stop (hb : N < (b+1)^3) (hc : c ≤ N) :
    returnTotal N b c (ownerStop N b) = singletonTotal N b c := by
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hr⟩ := mem_filter.mp hx
  apply le_antisymm (mirror_bound hx hr hb hc _)
  refine le_of_not_gt fun h => ?_
  obtain ⟨_,hl,ht⟩ := mirror_gap_local hx hr hb hc h
  exact (owner_stop_spec N b).2.not_ge
    ((Nat.le_div_iff_mul_le (by positivity)).mp (hl.trans_le ht))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
