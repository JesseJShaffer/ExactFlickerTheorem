import MURClosure.ProperCreditBudget

/-!
# Selecting the native stage at the final square horizon

The final source is the greatest prime whose square fits the lower physical
bank. Its next prime and complete preceding primorial construct an actual
native promotion stage. Stage existence is separate from the strict
supply-versus-capacity inequality used by the final receiver.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff
    exists_unique_nextPrimeAboveCutoff)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- The canonical last prime source for the inclusive endpoint horizon M-1. -/
def squareHorizonLastPrime (M : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (M - 1).sqrt

/-- Above the established initial range, the selected source is prime,
at least five, and maximal among all prime sources whose squares fit. -/
theorem squareHorizonLastPrime_spec (M : ℕ) (hM : 26 ≤ M) :
    (squareHorizonLastPrime M).Prime ∧ 5 ≤ squareHorizonLastPrime M ∧
      squareHorizonLastPrime M ≤ (M - 1).sqrt ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ M - 1 → p ≤ squareHorizonLastPrime M := by
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  have h5sqrt : 5 ≤ (M - 1).sqrt := Nat.le_sqrt.mpr (by norm_num; linarith)
  have h5prime : Nat.Prime 5 := by norm_num
  refine ⟨Nat.findGreatest_spec h5sqrt h5prime,
    Nat.le_findGreatest h5sqrt h5prime, Nat.findGreatest_le _, ?_⟩
  intro p hp hsq
  exact Nat.le_findGreatest (Nat.le_sqrt'.mpr hsq) hp

/-- The canonical final source and its native next prime form an actual
promotion stage, with the complete preceding primorial and exact square bounds. -/
theorem exists_square_horizon_stage (M : ℕ) (hM : 26 ≤ M) :
    ∃ s : PnPlusOneEvolutionStep,
      s.p_next = squareHorizonLastPrime M ∧
      s.W_n = primorialUpTo (s.p_next - 1) ∧
      5 ≤ s.p_next ∧ s.p_next ≤ (M - 1).sqrt ∧ (M - 1).sqrt < s.p_after ∧
      s.p_next ^ 2 ≤ M - 1 ∧ M - 1 < s.p_after ^ 2 := by
  obtain ⟨hqprime, hq5, hqroot, hmax⟩ := squareHorizonLastPrime_spec M hM
  let q := squareHorizonLastPrime M
  change q.Prime at hqprime
  change 5 ≤ q at hq5
  change q ≤ (M - 1).sqrt at hqroot
  obtain ⟨r, hr, _⟩ := exists_unique_nextPrimeAboveCutoff q
  have hrootr : (M - 1).sqrt < r := by
    by_contra h
    have hrq : r ≤ q := hmax r hr.1 (Nat.le_sqrt'.mp (le_of_not_gt h))
    exact hr.2.1.not_ge hrq
  have hqpred : q - 1 + 1 = q := Nat.sub_add_cancel (by linarith)
  have hWpositive : 0 < primorialUpTo (q - 1) := primorialUpTo_pos (q - 1)
  have hWtwo : 2 ≤ primorialUpTo (q - 1) := Nat.le_of_dvd hWpositive
    ((prime_dvd_primorialUpTo_iff Nat.prime_two).mpr (by linarith))
  have hnot : ¬ q ∣ primorialUpTo (q - 1) := by
    intro hd
    have hle := (prime_dvd_primorialUpTo_iff hqprime).mp hd
    linarith
  have hsmall : ∀ p : ℕ, p.Prime → p ∣ primorialUpTo (q - 1) → p < q := by
    intro p hp hd
    have hle := (prime_dvd_primorialUpTo_iff hp).mp hd
    linarith
  let s : PnPlusOneEvolutionStep :=
    { W_n := primorialUpTo (q - 1)
      p_next := q
      p_after := r
      hW_pos := hWtwo
      hp_next := hqprime
      hp_after := hr.1
      h_not_dvd := hnot
      h_primes_lt := hsmall
      h_lt := hr.2.1
      h_adj := hr.2.2 }
  exact ⟨s, rfl, rfl, hq5, hqroot, hrootr,
    Nat.le_sqrt'.mp hqroot, Nat.sqrt_lt'.mp hrootr⟩

/-- For every M at least 26, the native stage is selected internally.
Only the strict arithmetic budget at the canonical source remains an input. -/
theorem square_horizon_guarded_budget_winner (A M : ℕ) (hA : 0 < A)
    (hM : 26 ≤ M) (Q : Finset ℕ)
    (hmargin : promotionEarlierProperCreditFloorCap A M (squareHorizonLastPrime M)
      (by linarith) Q +
      (if squareHorizonLastPrime M ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / squareHorizonLastPrime M) -
          Nat.primeCounting (squareHorizonLastPrime M - 1)) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_square_horizon_stage M hM
  apply native_promotion_winner_of_properCreditFloor_and_guarded_last_capacity
    s A M hA (by linarith) hq5 hstop Q
  simpa only [hq] using hmargin

end FiveUP.MUR.ReciprocalCofactor
