import Goldbach.Research.LegendreCubicShear.FixedColumnCompensation
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N d s : ℕ}

/-- The only possible short proper source on a screened upper square is the
    first integer above the screen, with N+1 itself a square. -/
theorem endpoint_exception (hr : isZRough N.sqrt ((N+1)*(N+1)))
    (hd : 1 < d) (hl : d ≤ N) (he : d ∣ (N+1)*(N+1)) :
    N+1 = (N.sqrt+1)*(N.sqrt+1) ∧ d = N.sqrt+1 := by
  have hp : d.Prime := by
    by_contra hn
    have hr' : isZRough N.sqrt d := fun q hq hdv => hr q hq (hdv.trans he)
    apply (above_head hd hr').not_ge
    exact Nat.le_sqrt.mpr (by simpa only [sq] using
      (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hd) hn).trans hl)
  have hpd := above_bank_iff.mp hr _ hp he
  obtain ⟨u,hu⟩ : d ∣ N+1 := (hp.dvd_mul.mp he).elim id id
  have h1 : 1 < u := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h
    linarith
  have hru := (bilateral_read.mp hr).1
  rw [hu] at hru
  have hs : N.sqrt+1 ≤ u := (above_head h1 (bilateral_read.mp hru).2).trans_le
    (Nat.minFac_le (by linarith))
  have hN : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
  refine ⟨le_antisymm hN (hu.symm ▸ Nat.mul_le_mul hpd hs), le_antisymm ?_ hpd⟩
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left d hs).trans
    (hu ▸ hN)) (Nat.succ_pos _)

theorem screened_endpoint_absent (hz : gridRoot N < d) (hd : d ≤ N) :
    ¬(isZRough N.sqrt ((N+1)*(N+1)) ∧ d ∣ (N+1)*(N+1)) := by
  rintro ⟨hr,he⟩
  have h : N*N+2*N < d^3 :=
    (icbrtNat_spec _).2.trans_le (Nat.pow_le_pow_left hz 3)
  have h1 : 1 < d := by
    by_contra! h1
    have hp := Nat.pow_le_pow_left h1 3
    nlinarith [Nat.zero_lt_of_lt hz]
  obtain ⟨hN,heq⟩ := endpoint_exception hr h1 hd he
  have ht : N+1 = d*d := by rwa [heq]
  have h' : d^3 < (d*d)*(d*d) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_left h1 (show 0 < d^3 by positivity)]
  rw [←ht] at h'
  nlinarith

def screenPrefix (s d T : ℕ) :=
  (Ioc 0 T).filter fun x => isZRough s x ∧ d ∣ x

theorem screened_square_step (hz : gridRoot N < d) (hd : d ≤ N) :
    (screenPrefix N.sqrt d (N*N)).card + (screenedColumn N d).card =
      (screenPrefix N.sqrt d ((N+1)*(N+1))).card := by
  let f := fun x : ℕ => if isZRough N.sqrt x ∧ d ∣ x then 1 else 0
  have h := sum_Ioc_consecutive f (Nat.zero_le (N*N)) (Nat.le_add_right (N*N) (2*N))
  have he : f (N*N+2*N+1) = 0 := by
    rw [show N*N+2*N+1 = (N+1)*(N+1) by ring]
    simp [f,screened_endpoint_absent hz hd]
  rw [screenedColumn,headRows,shellSet,filter_filter,screenPrefix,screenPrefix,
    card_filter,card_filter,card_filter,show (N+1)*(N+1) = N*N+2*N+1 by ring,
    sum_Ioc_succ_top (Nat.zero_le _)]
  change _ = _ + f _
  rw [he, add_zero]
  exact h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
