import HarmonicPromotion
import SupplyDivisors
import WaveUnitPromotion
import UnitProjectionRead
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag Park01Legendre942
variable {n c : ℕ}

/-- Cost per unit of main supply, including the harmonic loss at successive
    prefix promotions and the common divisor contribution. -/
def rungPrice (n c : ℕ) : ℚ :=
  let W := genPrimorial n
  (harmonicQ c + (W:ℚ)/W.totient*harmonicQ (n+1)^2) *
    (1+1/(((genPrimeAt (n+1)).sqrt:ℚ)-1))

theorem unit_rung_price (hn : 3 ≤ n) (hc : 1 ≤ c) :
    (genPrimorial n:ℚ)*totalG (cap2SetSelbergSupport n c) idQ ≤
      ((genPrimorial n).totient:ℚ)*rungPrice n c := by
  let W := genPrimorial n
  have ht : 0 < (W.totient:ℚ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (lt_of_lt_of_le Nat.two_pos (genPrimorial_two_le n)))
  have hk : 1 ≤ ((genPrimeAt (n+1)).sqrt:ℚ) :=
    by exact_mod_cast (Nat.sqrt_pos.mpr (genPrimeAt_prime _).pos : 1 ≤ _)
  have he : 0 ≤ 1+1/(((genPrimeAt (n+1)).sqrt:ℚ)-1) :=
    add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr hk))
  refine (mul_le_mul_of_nonneg_left (divisors_unit_upper hn hc) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (rung_prefix_bound n c) he).trans_eq ?_
  unfold rungPrice
  dsimp only
  rw [← mul_assoc,mul_add ((genPrimorial n).totient:ℚ),← mul_assoc ((genPrimorial n).totient:ℚ),
    mul_div_cancel₀ _ ht.ne']

theorem supply_rung_sandwich (hn : 3 ≤ n) (hc : c ∈ Icc 1 (scanY n 2)) :
    uniformSupply n c * harmonicQ c ≤ 2*(genPrimorial n:ℚ) ∧
    2*(genPrimorial n:ℚ) ≤ uniformSupply n c * rungPrice n c := by
  have hp := totalG_pos (cap2Set_quadSupport n c (mem_Icc.mp hc).1)
  have h := (waveH_generated_floor n c).trans (mul_le_mul_of_nonneg_left
    (selberg_totalG_ge_coprime_harmonic_sum n c (mem_Icc.mp hc).2)
      (Nat.cast_nonneg _))
  unfold uniformSupply
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,div_mul_eq_mul_div,le_div_iff₀ hp]
  constructor
  · linarith only [h]
  · linarith only [unit_rung_price hn (mem_Icc.mp hc).1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
