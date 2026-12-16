import UpperPool
import UpperLagInventory
import TransposedPairDebt
import CenteredNetPairs
import PairBandRead
import PairBalance
import LiftedSupply
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b : ℕ}

theorem pooled_lag_split (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (L : ℤ) :
    let S := gapPrimes b (gridRoot N)
    (jointExposure N b (gridRoot N) : ℤ) ≤ upperPool N b L ∧
    upperPool N b L ≤ 3*(upperLagPrice N b:ℤ) +
    (shearBase N b S L + ∑ q ∈ gapPrimes (gridRoot N) N, max 0 (shearLoss N b S L q)) := by
  intro S
  refine ⟨pooled_upper_debit hb h2 L,?_⟩
  rw [←upper_lag_price hb h2 hs]
  exact pooled_le_split N b L

/-- The two upper bounds give a prime count test with no large onset.
The count input can be replaced by any certified lower bound. -/
theorem pooled_shell_floor (hb : N < (b+1)^3) (h2 : 2 ≤ b) (L : ℤ)
    {a : ℕ} (ha : a ≤ (headRows N b).card) :
    let A := headRows N b
    let z := gridRoot N
    let H := gapPrimes z N
    let D := gapPrimes b z
    let f := fun _ : ℕ => (1:ℤ)
    let g := upperSign N
    let P := repeatKeys A H f
    let Q := repeatKeys A D g
    let C := ∑ x ∈ A, missedLowerRepeats z x
    (max 0 (2*((a:ℚ) - (A.filter Nat.Prime).card + C) - firstHalves A H f - firstHalves A D g))^2 ≤
      ((∑ p ∈ P, (1:ℚ)/p)/3 + (∑ p ∈ Q, (1:ℚ)/p)/5) *
      (4*(upperPool N b L : ℚ) + 3*(∑ p ∈ P, (p:ℚ)) + 5*∑ p ∈ Q, (p:ℚ)) := by
  intro A z H D f g P Q C
  have h : (bandRead N b z:ℚ) + C = (A.filter Nat.Prime).card := by
    dsimp only [C,z,A]
    have he := band_read_terminal hb
    rw [←Nat.cast_sum] at he
    exact_mod_cast he
  have hu : (jointExposure N b z:ℚ) ≤ upperPool N b L := by
    exact_mod_cast pooled_upper_debit hb h2 L
  rw [show (a:ℚ) - (A.filter Nat.Prime).card + C = a - bandRead N b z by linarith only [h]]
  refine (centered_pair_bound b (grid_root_le N) ha).trans ?_
  have hn (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, (1:ℚ)/p := sum_nonneg fun _ _ => by positivity
  have hr := add_nonneg (div_nonneg (hn P) (by norm_num : (0:ℚ) ≤ 3))
    (div_nonneg (hn Q) (by norm_num : (0:ℚ) ≤ 5))
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℚ) ≤ 4)) le_rfl) le_rfl) hr

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
