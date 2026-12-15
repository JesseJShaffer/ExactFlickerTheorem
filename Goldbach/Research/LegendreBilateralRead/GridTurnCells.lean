import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralOuter
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralReadout
import Goldbach.Research.LegendreBilateralRead.BilateralSuffix
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

def headRows (N b : ℕ) := (shellSet N).filter (isZRough b)
def gridLoad (N c x : ℕ) : ℤ := (placedDigits N x (gridRoot N) c).card

theorem head_rows_zero (N : ℕ) : headRows N 0 = shellSet N := by
  ext x
  simp only [headRows,mem_filter,and_iff_left_iff_imp]
  exact fun _ => above_bank_iff.mpr fun _ hp _ => hp.pos

theorem head_rows_step (N p : ℕ) :
    headRows N (p+1) = if (p+1).Prime then afterStrike (headRows N p) (p+1)
      else headRows N p := by
  have hs (x : ℕ) : isZRough (p+1) x ↔
      isZRough p x ∧ ((p+1).Prime → ¬(p+1) ∣ x) := by
    rw [above_bank_iff,above_bank_iff]
    refine ⟨fun h => ⟨fun q hq hd => (Nat.lt_succ_self p).trans (h q hq hd),
      fun hp hd => (h _ hp hd).false⟩,fun h q hq hd => ?_⟩
    exact lt_of_le_of_ne (h.1 _ hq hd) fun he => h.2 (he.symm ▸ hq) (he.symm ▸ hd)
  ext x
  split <;> rename_i h <;> simp [headRows,afterStrike,hs,h,and_assoc]

theorem grid_load_read (N c b : ℕ) :
    ∑ x ∈ headRows N b, gridLoad N c x = (bilateralGrid N b c:ℤ) := by
  rw [←bilateral_transpose]
  simp only [gridLoad,headRows,Nat.cast_sum]

theorem terminal_clip (hc : c ≤ N) (hz : gridRoot N ≤ c) :
    (headRows N (gridRoot N)).card =
      bilateralGrid N (gridRoot N) c + (headRows N c).card := by
  let z := gridRoot N
  have hb : N < (z+1)^3 :=
    ((Nat.le_mul_self N).trans (Nat.le_add_right _ _)).trans_lt (icbrtNat_spec _).2
  have hr (x : ℕ) (hx : x ∈ headRows N z) :
      (placedDigits N x z c).card + (if isZRough c x then 1 else 0) = 1 := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have h1 := (unit_bank_rough hx).mpr he
    have hs : bankProductsAt N c x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hi,hd⟩ := mem_filter.mp hp
      have hu := Nat.eq_one_of_dvd_one (h1 ▸ hd)
      have hn : 0 < N := Nat.pos_of_ne_zero fun h => by
        have ha := mem_Ioc.mp hx
        simp [h] at ha
        exact ha.1.not_ge ha.2.le
      have hpos : 1 ≤ gridRoot N := by
        apply le_icbrtNat_of_cube_le
        rw [one_pow]
        exact (show 1 ≤ N from hn).trans ((Nat.le_mul_self N).trans (Nat.le_add_right ..))
      exact ((mem_Ioc.mp hi).1.trans_eq hu).not_ge hpos
    rw [upper_digit_partition hx he hb hc,hs,card_empty,zero_add]
    exact unit_cut_balance hx hc h1
  have h := sum_congr (s₁:=headRows N z) rfl hr
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  unfold headRows at h ⊢
  rw [total_clear_read N hz,bilateral_transpose] at h
  exact h.symm

theorem terminal_grid (N : ℕ) :
    (headRows N (gridRoot N)).card =
      bilateralGrid N (gridRoot N) N + ((shellSet N).filter Nat.Prime).card := by
  rw [terminal_clip le_rfl (grid_root_le N)]
  congr 1
  have he : headRows N N = (shellSet N).filter Nat.Prime := by
    apply filter_congr
    intro x hx
    refine ⟨fun hr => ?_,fun hp => prime_clears_cut hx hp le_rfl⟩
    have hl := cutoff_cover_row hx (grid_root_le N)
    by_contra h
    simp [hr,h] at hl
  rw [he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
