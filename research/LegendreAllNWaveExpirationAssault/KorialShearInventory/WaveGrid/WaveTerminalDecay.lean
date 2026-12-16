import WaveTailFloor
import WavePrefixRatio
import WaveHeadHarmonic
import WaveScanScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
open GoldbachO1GreedyDualOffDiag LegendreQuadMajorantAndSqfreeDepth
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {n : ℕ}

theorem wave_head_reciprocal (hn : 256 ≤ n) :
    0 < harmonicQ (scanY n 2) ∧
    0 < totalG (cap2SetSelbergSupport n (scanY n 2)) idQ ∧
    harmonicQ (scanY n 2)^2 ≤ 71 * totalG (cap2SetSelbergSupport n (scanY n 2)) idQ ^3 := by
  let H := harmonicQ (scanY n 2)
  let G := totalG (cap2SetSelbergSupport n (scanY n 2)) idQ
  let w : ℚ := genPrimorial n
  let f : ℚ := (genPrimorial n).totient
  have hw : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  have hf : 0 < f := Nat.cast_pos.mpr (Nat.totient_pos.mpr hw)
  have hy := (genPrimeAt_prime _).one_le.trans (wave_next_head (show 3 ≤ n by linarith))
  have hg : 0 < G := totalG_pos (cap2Set_quadSupport n _ hy)
  have hnq : (256:ℚ) ≤ n := by exact_mod_cast hn
  have hh : 3*(n:ℚ) ≤ 4*H := wave_harmonic_depth hn
  have hp : 0 < H := by linarith only [hh,hnq]
  refine ⟨hp,hg,?_⟩
  have hr : w^3 ≤ 53*(n:ℚ)*f^3 := by
    unfold w f
    exact_mod_cast (wave_prefix_ratio (show 2 ≤ n by linarith)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 53 (Nat.sub_le n 1)))
  have hi : (f*H)^3 ≤ (w*G)^3 :=
    pow_le_pow_left₀ (by positivity) (wave_total_scale n) 3
  rw [mul_pow,mul_pow] at hi
  have hu : H^3 ≤ 53*n*G^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < f^3 by positivity)
    exact (hi.trans (mul_le_mul_of_nonneg_right hr (pow_nonneg hg.le 3))).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ hp
  change H*H^2 ≤ H*(71*G^3)
  linarith only [hu,mul_le_mul_of_nonneg_right hh (pow_nonneg hg.le 3),
    show 0 < H*G^3 by positivity]

theorem wave_terminal_decay (hn : 256 ≤ n) :
    let H := harmonicQ (scanY n 2)
    let G := totalG (cap2SetSelbergSupport n (scanY n 2)) idQ
    let W : ℚ := genPrimorial n
    n*(H*(5*W/(2*G^2)))^3 ≤ (48*W)^3 := by
  intro H G W
  obtain ⟨hh,hg,h⟩ := wave_head_reciprocal hn
  have hp : 0 < H := hh
  have hq : 0 < G := hg
  have he : (H^2)^2 ≤ (71*G^3)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
  have hu : 3*(n:ℚ) ≤ 4*H := wave_harmonic_depth hn
  have hr : (n:ℚ)*H^3*125 ≤ 48^3*8*G^6 := by
    linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 3),he,show 0 < G^6 by positivity]
  have hw : 0 ≤ W := Nat.cast_nonneg _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hw 3)]


theorem wave_terminal_rung {a : ℕ} (ha : 1 ≤ a) (hn : (48*a)^3 ≤ n) :
    let H := harmonicQ (scanY n 2)
    let G := totalG (cap2SetSelbergSupport n (scanY n 2)) idQ
    let W : ℚ := genPrimorial n
    5*W/(2*G^2) ≤ W/(a*H) := by
  intro H G W
  have hn' : 256 ≤ n := le_trans (by norm_num : 256 ≤ (48*1)^3)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) 3).trans hn)
  have ha' : 0 < (a:ℚ) := Nat.cast_pos.mpr ha
  have hp : 0 < H := (wave_head_reciprocal hn').1
  have hv : (48*(a:ℚ))^3 ≤ n := by exact_mod_cast hn
  have hw : 0 ≤ W := Nat.cast_nonneg _
  let P := 5*W/(2*G^2)
  have hi : (48*(P*(a*H)))^3 ≤ (48*W)^3 := by
    rw [show 48*(P*(a*H)) = 48*a*(H*P) by ring,mul_pow]
    exact (mul_le_mul_of_nonneg_right hv (show 0 ≤ (H*P)^3 by unfold P; positivity)).trans
      (wave_terminal_decay hn')
  rw [le_div_iff₀ (by positivity)]
  apply le_of_not_gt
  intro he
  exact hi.not_gt (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left he (by norm_num))
    (by positivity) (by norm_num))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
