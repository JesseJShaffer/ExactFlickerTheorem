import TurnHarmonic
import TurnRebound
import TurnMoments
import TurnPulse
import TurnHeadOnly
import TurnCompensation
import TurnSurvival
import TurnSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge

variable {N b W : ℕ}

def simultaneousCorrection (N W b : ℕ) : ℚ :=
  let A := pulse1Survivors W N b
  (∑ q ∈ gapPrimes b N.sqrt, (compensation (lateValue N) A q : ℚ) / q) +
    (∑ x ∈ A, (lowerRebate N b x : ℚ)) - (splitSlots N W b).card

theorem simultaneous_read (A S : Finset ℕ) (f : ℕ → ℤ) (hp : ∀ q ∈ S, 0 < q) :
    (∑ q ∈ S, (compensation f A q : ℚ) / q) =
      harmonicSumRat S * ((∑ x ∈ A, f x:ℤ):ℚ) - (strikeLinear f A S:ℚ) := by
  rw [harmonicSumRat, sum_mul, strikeLinear]
  conv_rhs => rhs; rw [Int.cast_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have h : (q:ℚ) ≠ 0 := (show (0:ℚ) < q by exact_mod_cast hp q hq).ne'
  rw [compensation, Int.cast_sub,Int.cast_mul, Int.cast_natCast]
  field_simp

/-- Every compensation here is read before any of the columns are
    removed. The last two terms of the correction use the lower bank. -/
theorem simultaneous_balance (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    (((unitShell W N).filter Nat.Prime).card:ℚ) =
      (1-harmonicSumRat (gapPrimes b N.sqrt)) *
        ((∑ x ∈ pulse1Survivors W N b, lateValue N x : ℤ):ℚ) +
      simultaneousCorrection N W b := by
  let A := pulse1Survivors W N b
  have he : (∑ x ∈ A, placedScore N b x) =
      (∑ x ∈ A, lateValue N x) - strikeLinear (lateValue N) A (gapPrimes b N.sqrt) := by
    rw [strike_linear_read,←sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hi,hr⟩ := mem_filter.mp hx
    exact placed_score_exact (mem_filter.mp hi).1 hr hb h1 hc
  have hr : ∑ x ∈ A, lowerRebate N b x = ∑ x ∈ A, headRebate N x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hi,hr⟩ := mem_filter.mp hx
    exact lower_rebate_exact (mem_filter.mp hi).1 hr hb h1 hc
  have h := floor_conservation hW hb h1 hc
  rw [placedFloor,he,←hr] at h
  have hp := congrArg (Int.cast : ℤ → ℚ) h
  dsimp only [simultaneousCorrection]
  rw [simultaneous_read _ _ _ (fun _ hq => (mem_filter.mp hq).2.pos),←Int.cast_sum]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,A] at hp
  linarith only [hp]

theorem simultaneous_survival (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt)
    (hj : 0 < ∑ x ∈ pulse1Survivors 2 N b, lateValue N x)
    (hd : 0 ≤ simultaneousCorrection N 2 b) : ShellPrime N := by
  have hu := turnover_reciprocal_lt_one (Subset.refl _) hb h1 hc
  have ht := mul_pos (sub_pos.mpr hu) (Int.cast_pos.mpr hj : (0:ℚ) < _)
  have he := simultaneous_balance (dvd_refl 2) hb h1 hc
  have hp := lt_of_lt_of_eq (add_pos_of_pos_of_nonneg ht hd) he.symm
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  obtain ⟨hs,pr⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hs).1
  exact ⟨x,pr,hl,by nlinarith⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
