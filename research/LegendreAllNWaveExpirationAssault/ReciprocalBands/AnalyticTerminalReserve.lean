import AnalyticTerminalPower
import AnalyticSignedHead
import AnalyticBandReserve
import AnalyticClipTransfer
import AnalyticBandPressure
import ReciprocalBandBalance
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

noncomputable section

variable {b y z N : ℕ}

theorem terminal_depth_fits (hb : 32 ≤ b) (he : y^49 ≤ (b+1)^50) : y.sqrt ≤ b := by
  by_contra! ht
  have hm : (b+1)^2 ≤ y := by rw [sq]; exact Nat.le_sqrt.mp ht
  have hh := (Nat.pow_le_pow_left hm 49).trans he
  rw [←pow_mul] at hh
  exact (Nat.pow_lt_pow_right (by linarith : 1 < b+1) (by norm_num : 50 < 2*49)).not_ge hh

theorem square_raw_reserve (hy : 2 ≤ y) (hl : 2000 ≤ Real.log y)
    (hz : y ≤ z) (hn : y ≤ N) (he : N ≤ (y+1)^2) :
    2*(N:ℝ)*(3/10) + (∑ x ∈ shellSet N, mixCredit y z x) ≤
      ∑ x ∈ shellSet N, bandValue y z x := by
  have hr := band_ratio_room (by norm_num : 0 < 1) (by norm_num : 0 < 2) hy hn
    (show N^1 ≤ (y+1)^2 by rwa [pow_one])
  norm_num at hr
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    (full_shell_band_reserve hy hz hn)
  have ht : 5/Real.log y ≤ 1/400 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log y)]
    linarith
  linarith only [hr, ht,log_two_atanh_threeTerm_sandwich.2]

/-- Screen through the smaller power only. The mixed credit on the raw
    shell and the middle return on the screened shell are distinct terms. -/
theorem terminal_signed_reserve (hb : 32 ≤ b) (hl : 2000 ≤ Real.log b)
    (hy : b ≤ N.sqrt) (he : N.sqrt^49 ≤ (b+1)^50) :
    let y := N.sqrt
    let z := icbrtNat (N*N+2*N)
    2*(N:ℝ)*(3/50) + (∑ x ∈ shellSet N, mixCredit y z x) +
      headGain b * screenSum N b (middleReturn b y z) ≤
      headGain b * (((shellSet N).filter Nat.Prime).card:ℝ) +
      ∑ p ∈ pulseBank b, signedChange N p (bandValue y z) := by
  let y := N.sqrt
  let z := icbrtNat (N*N+2*N)
  have h2 : 2 ≤ y := le_trans (by linarith : 2 ≤ b) hy
  have h1 : 1 ≤ y.sqrt := Nat.sqrt_pos.mpr (by linarith)
  have h3 := terminal_depth_fits hb he
  have hh : 2000 ≤ Real.log y :=
    hl.trans (Real.log_le_log (by exact_mod_cast (show 0 < b by linarith)) (by exact_mod_cast hy))
  have hn : N ≤ (y+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt N).le
  have hz : y ≤ z := by
    apply le_icbrtNat_of_cube_le
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le_self N)).trans (Nat.le_add_right _ _)
  have hr := square_raw_reserve h2 hh hz (Nat.sqrt_le_self N) hn
  rw [total_head_change N b (bandValue y z)] at hr
  have ht := signed_head_prime_floor hy (shell_cross_cut N) (icbrtNat_spec _).2
    (fun _ => y.sqrt) (fun _ _ => ⟨h1,h3⟩)
  have hbill := terminal_power_interval hb hl hy he (Nat.sqrt_le N)
  have hnn : 0 ≤ screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hnn).trans ht)
    (gain_pos b).le
  dsimp only [y,z] at hr hf hbill ⊢
  linarith only [hr,hf,hbill]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
