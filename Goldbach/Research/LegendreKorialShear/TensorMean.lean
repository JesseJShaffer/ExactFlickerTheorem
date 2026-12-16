import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreKorialShear.TensorCorners
import Goldbach.Research.LegendreKorialShear.TensorProjection
import Goldbach.Research.LegendreKorialShear.TensorContacts
import Goldbach.Research.LegendreShortGrid.ShortRotorCount
import Goldbach.Research.LegendreKorialShear.PhaseSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def tensorMean (A : Finset ℕ) (b z n : ℕ) : ℚ :=
  ∑ q ∈ gapPrimes z n, ∑ p ∈ gapPrimes b z, (clippedTensor A p q:ℚ) / (p*q:ℚ)

theorem mean_marginal (A : Finset ℕ) (u v : ℕ) :
    phaseReturn A u v (fun _ => 1) = gapRate u v * A.card - labelHits A u v := by
  rw [phaseReturn,gapRate,labelHits,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
  simp only [compensation,strikeMass,sum_const,nsmul_eq_mul,mul_one,Int.cast_sub,
    Int.cast_mul,Int.cast_natCast]
  field_simp

theorem mean_joint (A : Finset ℕ) (b z n : ℕ) :
    tensorMean A b z n =
      (∑ q ∈ gapPrimes z n, ∑ p ∈ gapPrimes b z, jointCount A p q) -
        gapRate z n * labelHits A b z - gapRate b z * labelHits A z n +
        gapRate z n * (gapRate b z * A.card) := by
  have e (q : ℕ) (hq : q ∈ gapPrimes z n) (p : ℕ) (hp : p ∈ gapPrimes b z) :
      (clippedTensor A p q:ℚ)/(p*q:ℚ) =
        jointCount A p q - 1/(q:ℚ)*(strikeOn A p).card -
        1/(p:ℚ)*(strikeOn A q).card + 1/(q:ℚ)*(1/(p:ℚ)*A.card) := by
    have hn := (lt_of_le_of_lt (mem_Ioc.mp (mem_filter.mp hp).1).2
      (mem_Ioc.mp (mem_filter.mp hq).1).1).ne
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hq).2.ne_zero
    rw [clipped_tensor_count A hn,jointCount]
    push_cast
    field_simp
  unfold tensorMean
  rw [sum_congr rfl fun q hq => sum_congr rfl (e q hq)]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,gapRate,labelHits]

theorem tensor_mean_account {N b : ℕ} (h2 : 2 ≤ b) (hb : N < (b+1)^3) :
    let A := headRows N b
    let z := gridRoot N
    let a := 1-gapRate b z
    let d := 1-gapRate z N
    ((A.filter Nat.Prime).card:ℚ) = (∑ x ∈ A, (missedLowerRepeats z x:ℚ)) +
      a*d*A.card + d * phaseReturn A b z (fun _ => 1) +
      a * phaseReturn A z N (fun _ => 1) + tensorMean A b z N := by
  dsimp only
  rw [tensor_prime_account h2 hb,mean_joint,mean_marginal,mean_marginal,tensorBase]
  simp only [labelHits]
  push_cast
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
