import DepthShearReturn
import DepthPairTensor
import DepthPairBudget
import TensorCorners
import PhaseSupply
import FTDM_Orthogonal_WaveModulator.CosetTensorBridge
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open FTDM_Orthogonal_WaveModulator.CosetTensorBridge
variable {N b p q : ℕ}

def partnerLoad (N b p : ℕ) : ℚ :=
  ∑ q ∈ gapPrimes b N, (rungPair N p q + rungPair N q p) * (1/(q:ℚ))

def tiltedSingle (N b p : ℕ) : ℚ :=
  (1-partnerLoad N b p) * ((compensation (fun _ => 1) (headRows N b) p:ℚ)/p)

def panelTensor (N b : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes b N, ∑ q ∈ gapPrimes b N, rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ)) *
    ((∑ x ∈ headRows N b, multiStrandBurauTensor {p,q} (fun _ => 0) x : ℤ):ℚ)

theorem depth_cell_split (A : Finset ℕ) (hp : p ∈ gapPrimes b N) (hq : q ∈ gapPrimes b N) :
    let C (p : ℕ) : ℚ := compensation (fun _ => 1) A p
    rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ)) * C (p*q) =
      rungPair N p q * (1/(q:ℚ)) * (C p / p) +
      rungPair N p q * (1/(p:ℚ)) * (C q / q) -
      rungPair N p q * (1/(p:ℚ)) * (1/(q:ℚ)) * (clippedTensor A p q:ℚ) := by
  dsimp only
  by_cases h : p = q
  · simp [h,rungPair]
  rw [shear_depth_cell A hp hq h]
  simp only [compensation,strikeMass,sum_const,nsmul_eq_mul,mul_one]
  push_cast
  ring

/-- The two ordered orientations act on the same clipped tensor.
    Their one-label terms damp each margin by the sum of its two loads. -/
theorem depth_tensor_identity (N b : ℕ) :
    depthReturn N b + (∑ p ∈ gapPrimes b N, tiltedSingle N b p) + panelTensor N b = 0 := by
  let A := headRows N b
  let S := gapPrimes b N
  let f (p : ℕ) : ℚ := (compensation (fun _ => 1) A p:ℚ)/p
  have h := sum_congr (s₁:=S) rfl fun p hp =>
    sum_congr (s₁:=S) rfl fun q hq => depth_cell_split A hp hq
  dsimp only at h
  have u : (∑ p ∈ S, ∑ q ∈ S, rungPair N p q * (1/(p:ℚ)) * f q) =
      ∑ p ∈ S, ∑ q ∈ S, rungPair N q p * (1/(q:ℚ)) * f p := sum_comm
  dsimp only [depthReturn]
  rw [h]
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [u]
  simp only [tiltedSingle,partnerLoad,phaseReturn,panelTensor,clippedTensor,f,A,S,
    sub_mul,one_mul,sum_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
