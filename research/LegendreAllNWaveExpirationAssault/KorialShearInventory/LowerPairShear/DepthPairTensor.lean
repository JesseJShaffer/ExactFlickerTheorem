import DepthPairBudget
import TensorCorners
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b : ℕ}

def rungContacts (N : ℕ) (A S : Finset ℕ) : ℚ :=
  ∑ p ∈ S, ∑ q ∈ S, rungPair N p q * ((strikeOn A (p*q)).card:ℚ)

theorem rung_swap (A : Finset ℕ) :
    (∑ x ∈ A, ∑ p ∈ (gapPrimes b N).filter (· ∣ x),
      ∑ q ∈ (gapPrimes b N).filter (· ∣ x), rungPair N p q) =
      rungContacts N A (gapPrimes b N) := by
  let S := gapPrimes b N
  have h (x : ℕ) (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      (if p ∣ x then if q ∣ x then rungPair N p q else 0 else 0) =
      if p*q ∣ x then rungPair N p q else 0 := by
    by_cases hn : p = q
    · simp [hn,rungPair]
    have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hn
    have hd : p ∣ x ∧ q ∣ x ↔ p*q ∣ x :=
      ⟨fun hv => hc.mul_dvd_of_dvd_of_dvd hv.1 hv.2,
       fun hv => ⟨(dvd_mul_right p q).trans hv,(dvd_mul_left q p).trans hv⟩⟩
    simp only [←ite_and,hd]
  unfold rungContacts
  simp only [sum_filter,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_congr rfl fun x _ => h x p hp q hq,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- The same clipped cells as the two-strand EFT tensor, now including
    pairs lying in a common band. No diagonal pulse is counted. -/
theorem shear_depth_cell (A : Finset ℕ) {p q : ℕ}
    (hp : p ∈ gapPrimes b N) (hq : q ∈ gapPrimes b N) (hne : p ≠ q) :
    clippedTensor A p q = (p:ℤ)*q*(strikeOn A (p*q)).card -
      p*(strikeOn A p).card - q*(strikeOn A q).card + A.card := by
  rw [clipped_tensor_count A hne, strike_lift A
    ((Nat.coprime_primes (mem_filter.mp hq).2 (mem_filter.mp hp).2).mpr hne.symm),
    Nat.mul_comm q p]

theorem depth_contact_floor (N b : ℕ) :
    let A := headRows N b
    let S := gapPrimes b N
    (A.card:ℚ) + rungContacts N A S ≤
      ((A.filter Nat.Prime).card:ℚ) + ∑ p ∈ S, ((strikeOn A p).card:ℚ) := by
  have h := sum_le_sum (fun x (hx : x ∈ headRows N b) => rung_row_bound hx)
  have hcounts : (∑ x ∈ headRows N b, (((gapPrimes b N).filter (· ∣ x)).card:ℚ)) =
      ∑ p ∈ gapPrimes b N, ((strikeOn (headRows N b) p).card:ℚ) := by
    simp only [strikeOn,←sum_boole]
    rw [sum_comm]
  dsimp only at h ⊢
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    rung_swap,sum_boole,hcounts] at h
  exact h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
