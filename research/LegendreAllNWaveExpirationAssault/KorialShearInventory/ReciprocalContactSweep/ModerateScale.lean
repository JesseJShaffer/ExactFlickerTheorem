import HarmonicWindow
import SupplyBracket
import WaveHeadHarmonic
import ContactRounding
import UnitProjectionRead
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n c : ℕ}

theorem harmonic_square_price (j : ℕ) :
    2*harmonicQ j ≤ (j:ℚ)+1 ∧ harmonicQ j ^ 2 ≤ 2*(j:ℚ) := by
  induction j with
  | zero => simp [harmonicQ]
  | succ j ih =>
    rw [rung_increment,Nat.cast_succ]
    have hx : (0:ℚ)<j+1 := by positivity
    have he : (1:ℚ)/(j+1) ≤ 1 := (div_le_iff₀ hx).mpr (by simp)
    constructor
    · rcases j.eq_zero_or_pos with rfl|hj
      · norm_num [harmonicQ]
      have h1 : (1:ℚ) ≤ j := by exact_mod_cast hj
      have h : (1:ℚ)/(j+1) ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith)
      linarith only [ih.1,h]
    · have h2 := (div_le_iff₀ hx).mpr (show 2*harmonicQ j ≤ 1*((j:ℚ)+1) by simpa using ih.1)
      have hh := pow_le_pow_left₀ (show (0:ℚ) ≤ 1/(j+1) by positivity) he 2
      rw [add_sq,← mul_div_assoc,mul_one]
      linarith only [ih.2,h2,hh]

theorem rung_price_cap (hn : 32768 ≤ n) (hc : c ≤ scanY n 2) :
    rungPrice n c ≤ 6*((n:ℚ)+2)^2 := by
  let W := genPrimorial n
  have hW : (0:ℚ)<W.totient := Nat.cast_pos.mpr
    (Nat.totient_pos.mpr (Nat.two_pos.trans_le (genPrimorial_two_le _)))
  have hz : (W:ℚ)/W.totient ≤ (n:ℚ)+2 := by
    rw [div_le_iff₀ hW,mul_comm]
    exact_mod_cast prefix_linear_loss hn
  have hH := (harmonic_square_price (n+1)).2
  rw [Nat.cast_succ] at hH
  have hl : harmonicQ c ≤ ((n:ℚ)+2)^2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hc) (fun _ _ _ => by positivity)
      : harmonicQ c ≤ harmonicQ (scanY n 2)).trans (wave_harmonic_height (by linarith))
  have hs : 2 ≤ (genPrimeAt (n+1)).sqrt := Nat.le_sqrt.mpr
    ((show 2*2 ≤ n+1 by linarith).trans (genPrimeAt_strictMono.id_le _))
  have hs' : (1:ℚ) ≤ ((genPrimeAt (n+1)).sqrt:ℚ)-1 := by
    linarith only [show (2:ℚ) ≤ (genPrimeAt (n+1)).sqrt by exact_mod_cast hs]
  have hi := one_div_le_one_div_of_le zero_lt_one hs'
  have he := mul_le_mul hz hH (sq_nonneg _) (by positivity)
  unfold rungPrice
  dsimp only
  refine le_trans (mul_le_mul (add_le_add hl he) (add_le_add le_rfl hi)
    (by have : (0:ℚ) < ((genPrimeAt (n+1)).sqrt:ℚ)-1 := zero_lt_one.trans_le hs'
        positivity) (by positivity)) ?_
  linarith only [Nat.cast_nonneg (α := ℚ) n]

theorem moderate_scale (hn : 32768 ≤ n) (hc : c ∈ Icc 1 (scanY n 2)) :
    3*(genPrimorial n:ℚ)/(2*((n:ℚ)+2)^3) ≤ uniformSupply n c / 6000 := by
  have hh := (supply_rung_sandwich (by linarith : 3 ≤ n) hc).2
  have hp : 0 ≤ uniformSupply n c := div_nonneg (by positivity)
    (totalG_pos (cap2Set_quadSupport n c (mem_Icc.mp hc).1)).le
  have hz := hh.trans (mul_le_mul_of_nonneg_left (rung_price_cap hn (mem_Icc.mp hc).2) hp)
  have hn' : (27000:ℚ) ≤ n+2 := by
    linarith only [show (32768:ℚ) ≤ n by exact_mod_cast hn]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hz,mul_le_mul_of_nonneg_left hn'
    (show (0:ℚ) ≤ uniformSupply n c * (n+2)^2 by positivity)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
