import WavePowerThreshold
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
variable {n m : ℕ}

/-- The short divisors see all the primes through 251 in the quotient.
    The full support square contains the entire 30030 ruler. -/
theorem wave_clip_scales (hn : 256 ≤ n) :
    1000 * scanY n 2 * 32^67 ≤ genPrimorial n ∧
    3003000 * (scanY n 2)^2 ≤ genPrimorial n ∧ 256 ≤ (genPrimorial n).sqrt := by
  let s := (genPrimorial n).sqrt
  have hl : 1000*32^67 ≤ s := Nat.le_sqrt.mpr (calc
    _ ≤ (2:ℕ)^185 * 258^108 := by norm_num
    _ ≤ 2^185 * (n+2)^108 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith) _)
    _ ≤ _ := wave_threshold hn)
  have hb : 256 ≤ s := (show 256 ≤ 1000*32^67 by norm_num).trans hl
  have hs : 8192*(s*scanY n 2) ≤ genPrimorial n := by
    have h3 := Nat.pow_le_pow_left (hn.trans (Nat.le_add_right n 2)) 3
    have h4 : 8192 ≤ 2*(n+2)^3 := by linarith only [h3]
    exact (Nat.mul_le_mul_right _ h4).trans (wave_subcritical hn)
  have hu : genPrimorial n < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have hd := Nat.mul_le_mul (show s+1 ≤ 2*s by linarith) (show s+1 ≤ 2*s by linarith)
  have h : 2048*scanY n 2 ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*s by linarith)
    linarith only [hs,hu,hd]
  have he : s*s ≤ genPrimorial n := Nat.sqrt_le _
  refine ⟨?_,?_,hb⟩
  · rw [mul_right_comm]
    exact (Nat.mul_le_mul hl (show scanY n 2 ≤ s by linarith)).trans he
  · have h5 := Nat.mul_le_mul h h
    linarith only [he,h5,Nat.zero_le (scanY n 2 ^2)]

theorem wave_sqrt_ratio (t r : ℕ) (h : r ≤ t.sqrt) :
    r^2*t ≤ (r+1)^2*t.sqrt^2 := by
  have he : r*(t.sqrt+1) ≤ (r+1)*t.sqrt := by linarith
  have hh : t < (t.sqrt+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  exact (Nat.mul_le_mul_left _ hh.le).trans (by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left he _)

theorem wave_root_window (hn : 256 ≤ n) (hm : 256 ≤ m) :
    7*(genPrimorial n*m) ≤ 8*((genPrimorial n).sqrt*m.sqrt)^2 := by
  have hw := wave_sqrt_ratio _ _ (wave_clip_scales hn).2.2
  have hi := wave_sqrt_ratio m 16 (Nat.le_sqrt.mpr hm)
  rw [mul_pow]
  linarith only [Nat.mul_le_mul hw hi,Nat.zero_le ((genPrimorial n).sqrt^2*m.sqrt^2)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
