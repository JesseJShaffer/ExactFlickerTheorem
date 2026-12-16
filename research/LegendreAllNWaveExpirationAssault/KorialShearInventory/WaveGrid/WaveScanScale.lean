import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FirstWave LegendreCubeLPFGeode Park01Legendre942
open LegendreHeadCapAndAdaptiveGeode
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {n t x : ℕ}

theorem wave_next_sq (hn : 3 ≤ n) : genPrimeAt (n+1)^2 ≤ genPrimorial n := by
  induction hn with
  | refl => exact Nat.le_of_ble_eq_true rfl
  | @step m h ih =>
    have h4 : 4 ≤ genPrimeAt (m+1) := le_trans (show 4 ≤ genPrimeAt 4 from
      Nat.le_of_ble_eq_true rfl) (genPrimeAt_strictMono.monotone (Nat.succ_le_succ h))
    rw [genPrimorial_succ]
    calc
      _ ≤ (2*genPrimeAt (m+1))^2 := Nat.pow_le_pow_left (genPrimeAt_lt_two_mul _).le _
      _ = 4*genPrimeAt (m+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul h4 ih

theorem wave_cut_bracket (n : ℕ) :
    scanCut n 2 ^ 3 ≤ scanTop n 2 ∧ scanTop n 2 < (scanCut n 2 + 1)^3 :=
  icbrtNat_spec _

theorem wave_next_cut (hn : 3 ≤ n) : genPrimeAt (n+1)^2 ≤ scanCut n 2 := by
  let q := genPrimeAt (n+1)
  let W := genPrimorial n
  have hw : 2 ≤ W := genPrimorial_two_le n
  have hs : q^2 * W ≤ scanEnd n 2 := by
    rw [scanEnd,Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    change q^2*W*4 ≤ (2+1)^2*q^2*W+3
    nlinarith only [Nat.zero_le (q^2*W)]
  apply le_icbrtNat_of_cube_le
  change (q^2)^3 ≤ (scanEnd n 2+2)*W-1
  have he := Nat.mul_le_mul_right W hs
  have h := Nat.mul_le_mul_left (q^2) (Nat.pow_le_pow_left (wave_next_sq hn) 2)
  change q^2*(q^2)^2 ≤ q^2*W^2 at h
  exact Nat.le_sub_one_of_lt (by nlinarith only [he,hw,h])

theorem wave_next_head (hn : 3 ≤ n) : genPrimeAt (n+1) ≤ scanY n 2 := by
  let z := scanCut n 2
  let q := genPrimeAt (n+1)
  have hq : 2 ≤ q := (genPrimeAt_prime _).two_le
  have hz : q^2 ≤ z := wave_next_cut hn
  apply le_icbrtNat_of_cube_le
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos z)).mpr
  calc
    q^3*(z+1) ≤ q^3*(q*z) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (q^2)^2*z := by ring
    _ ≤ z^2*z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hz 2)
    _ = z^3 := by ring
    _ ≤ scanTop n 2 := (wave_cut_bracket n).1

theorem wave_head_le_cut (n : ℕ) : scanY n 2 ≤ scanCut n 2 :=
  yCubeAll_le_iff.mpr ((wave_cut_bracket n).2.trans_le
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem wave_short_ceiling (hn : 3 ≤ n) : (scanTop n 2).sqrt < (scanY n 2+1)^3 := by
  let U := scanTop n 2
  let z := scanCut n 2
  have hz : 4 ≤ z := (show 2^2 ≤ genPrimeAt (n+1)^2 from
    Nat.pow_le_pow_left (genPrimeAt_prime _).two_le _).trans (wave_next_cut hn)
  have hle : z+1 ≤ U.sqrt := Nat.le_sqrt.mpr (le_trans (by
    nlinarith [Nat.mul_le_mul_right (z*z) hz] : (z+1)*(z+1) ≤ z^3) (wave_cut_bracket n).1)
  by_contra! h
  have hi : U < (z+1)*(scanY n 2+1)^3 := (yCubeAll_spec _ _).2
  exact hi.not_ge ((Nat.mul_le_mul hle h).trans (Nat.sqrt_le U))

theorem wave_cut_before (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2) (hl : t*genPrimorial n ≤ x) :
    scanCut n 2 < x := by
  have hw := genPrimorial_two_le n
  have ht' : genPrimorial n < t := by
    cases n with
    | zero => norm_num at hn
    | succ m => exact fresh_past_width (by norm_num) ht
  have hW : 3 ≤ genPrimorial n ^ 3 :=
    (show 3 ≤ 2^3 by norm_num).trans (Nat.pow_le_pow_left hw _)
  have hh : scanTop n 2 < (genPrimorial n ^ 2)^3 := calc
    _ < _ := scanTop_dual_lt n
    _ ≤ genPrimorial n^3 * genPrimorial n * genPrimorial n^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hW (wave_next_sq hn))
    _ = _ := by ring
  have hcut : scanCut n 2 < genPrimorial n ^ 2 := lt_of_not_ge fun h =>
    hh.not_ge ((Nat.pow_le_pow_left h 3).trans (wave_cut_bracket n).1)
  exact hcut.trans_le (by rw [pow_two]; exact (Nat.mul_le_mul_right _ ht'.le).trans hl)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
