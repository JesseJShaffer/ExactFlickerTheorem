import AnalyticEarlyReserve
import AnalyticTerminalReserve
import AnalyticTerminalPower
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticClipTransfer
import ReciprocalBandBalance
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

noncomputable section

variable {N r b : ℕ}

/-- Remove the initial common bank before estimating the signed change. -/
theorem between_head_change (hrb : r ≤ b) (N : ℕ) (f : ℕ → ℝ) :
    headGain r * screenSum N r f = headGain b * screenSum N b f +
      ∑ p ∈ priceBand r b, signedChange N p f := by
  have hs : pulseBank r ⊆ pulseBank b := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨h2,hr⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,hr.trans hrb⟩,hp⟩
  have h : pulseBank b \ pulseBank r = priceBand r b := by
    ext p
    simp only [mem_sdiff,pulseBank,priceBand,mem_filter,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h2,hb⟩,hp⟩,hh⟩
      exact ⟨⟨lt_of_not_ge (fun he => hh ⟨⟨h2,he⟩,hp⟩),hb⟩,hp⟩
    rintro ⟨⟨hr,hb⟩,hp⟩
    exact ⟨⟨⟨hp.two_le,hb⟩,hp⟩,fun he => hr.not_ge he.1.2⟩
  have ht := sum_sdiff (f := fun p => signedChange N p f) hs
  rw [h] at ht
  linarith only [ht,total_head_change N b f,total_head_change N r f]

/-- The first and last ranges are paid uniformly on the physical shell.
    Only the intervals between the two cuts occur on the right. -/
theorem middle_signed_reserve (hr : 32 ≤ r) (hl : 30 ≤ Real.log r)
    (hw : 32000*(Real.log r)^2 ≤ Real.log N) (hrb : r ≤ b)
    (hlb : 2000 ≤ Real.log b) (hy : b ≤ N.sqrt) (he : N.sqrt^49 ≤ (b+1)^50) :
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(7/200) + headGain r * screenSum N r (mixCredit y z) +
      headGain b * screenSum N b (middleReturn b y z) ≤
      headGain b * (((shellSet N).filter Nat.Prime).card:ℝ) +
      ∑ p ∈ priceBand r b, signedChange N p (bandValue y z) := by
  let y := N.sqrt
  let z := icbrtNat (N*N+2*N)
  have hb := hr.trans hrb
  have h2 : 2 ≤ y := le_trans (by linarith : 2 ≤ b) hy
  have h1 : 1 ≤ y.sqrt := Nat.sqrt_pos.mpr (by linarith)
  have h3 := terminal_depth_fits hb he
  have hh : 2000 ≤ Real.log y :=
    hlb.trans (Real.log_le_log (by exact_mod_cast (show 0 < b by linarith)) (by exact_mod_cast hy))
  have hn : N ≤ (y+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt N).le
  have hz : y ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have hh' := early_signed_reserve hr hl hw (hrb.trans hy) hz hh (Nat.sqrt_le_self N) hn
  rw [between_head_change hrb N (bandValue y z)] at hh'
  have ht := signed_head_prime_floor hy (shell_cross_cut N) (icbrtNat_spec _).2
    (fun _ => y.sqrt) (fun _ _ => ⟨h1,h3⟩)
  have hbill := terminal_power_interval hb hlb hy he (Nat.sqrt_le N)
  have hnn : 0 ≤ screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hnn).trans ht)
    (gain_pos b).le
  dsimp only [y,z] at hh' hf hbill ⊢
  linarith only [hh',hf,hbill]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
