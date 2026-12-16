import DepthPairTensor
import DepthPairBudget
import TensorMean
import OuterRungRate
import PhaseSupply
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def rungReference (N b : ℕ) : ℚ :=
  1-gapRate b N + ∑ p ∈ gapPrimes b N, ∑ q ∈ gapPrimes b N,
    rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ))

def depthReturn (N b : ℕ) : ℚ :=
  let A := headRows N b
  (∑ p ∈ gapPrimes b N, ∑ q ∈ gapPrimes b N,
    rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ)) * (compensation (fun _ => 1) A (p*q):ℚ)) -
    phaseReturn A b N (fun _ => 1)

theorem depth_return_balance (N b : ℕ) :
    let A := headRows N b
    rungReference N b * A.card - depthReturn N b =
      (A.card:ℚ) - labelHits A b N + rungContacts N A (gapPrimes b N) := by
  let A := headRows N b
  let S := gapPrimes b N
  let w (p q : ℕ) := rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ))
  have h (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      w p q * (compensation (fun _ => 1) A (p*q):ℚ) =
        w p q * A.card - rungPair N p q * (strikeOn A (p*q)).card := by
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hq).2.ne_zero
    simp only [compensation,strikeMass,sum_const,nsmul_eq_mul,mul_one,w]
    push_cast
    field_simp
  have hs := sum_congr (s₁:=S) rfl fun p hp => sum_congr (s₁:=S) rfl (h p hp)
  simp only [sum_sub_distrib,←sum_mul,w,A,S] at hs
  dsimp only [rungReference,depthReturn]
  rw [hs,mean_marginal,rungContacts]
  ring

theorem depth_return_floor (N b : ℕ) :
    let A := headRows N b
    rungReference N b * A.card ≤ ((A.filter Nat.Prime).card:ℚ) + depthReturn N b := by
  dsimp only
  rw [←sub_le_iff_le_add,depth_return_balance]
  have h := depth_contact_floor N b
  dsimp only at h
  unfold labelHits
  linarith only [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
