import TurnReserve
import TurnSlides
import TurnHeadOnly
import TurnChoice
import TurnFloor
import TurnCompensation
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge

variable {N b W : ℕ} {A S : Finset ℕ}

/-- The complete reciprocal sum from the cube cut to the square cut
    is strictly below one. No hypothesis on the distribution of primes. -/
theorem turnover_reciprocal_lt_one (hs : S ⊆ gapPrimes b N.sqrt)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) :
    harmonicSumRat S < 1 := by
  obtain ⟨M,hM⟩ := Nat.even_mul_succ_self b
  have hm : 2*M = b*(b+1) := by linarith
  have hpos : 0 < M := by nlinarith
  have ht : ∑ q ∈ S, ((4*prefixSlides M q + q:ℤ):ℚ) < 4*(M:ℚ)^2 := by
    rw [← Int.cast_sum]
    exact_mod_cast pronic_room hs hb h1 hc hm
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(M:ℚ)^2 by positivity)
  rw [mul_one,harmonicSumRat,mul_sum]
  refine lt_of_le_of_lt (sum_le_sum fun q hq => ?_) ht
  have hp := (mem_filter.mp (hs hq)).2.pos
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (show (0:ℚ) < q by exact_mod_cast hp),mul_comm _ (q:ℚ)]
  exact_mod_cast slide_pincer hp M

theorem double_choice (hs : S ⊆ gapPrimes b N.sqrt)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt)
    (g : ℕ → ℤ) {R : ℤ} (hr : 0 < R) (hm : 2*R ≤ ∑ q ∈ S, g q) :
    ∃ q ∈ S, 2*R < (q:ℤ)*g q := by
  by_contra! hn
  have hp : 0 < 2*(R:ℚ) := by positivity
  have hh := mul_lt_mul_of_pos_left (turnover_reciprocal_lt_one hs hb h1 hc) hp
  rw [mul_one,harmonicSumRat,mul_sum] at hh
  have hl : 2*(R:ℚ) ≤ ∑ q ∈ S, (g q:ℚ) := by rw [← Int.cast_sum]; exact_mod_cast hm
  refine hh.not_ge (hl.trans (sum_le_sum fun q hq => ?_))
  have hq' := (mem_filter.mp (hs hq)).2.pos
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (show (0:ℚ) < q by exact_mod_cast hq'),mul_comm]
  exact_mod_cast hn q hq

/-- A source selected by its lower projection more than doubles the
    unscaled debt when multiplied by its label. -/
theorem forced_double_rebound (ha : A ⊆ pulse1Survivors W N b) (hw : 2 ∣ W)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt)
    (hs : S ⊆ gapPrimes b N.sqrt) (hcvr : ∀ x ∈ A, lowerBand N.sqrt x ⊆ S)
    (hr : 0 < ∑ x ∈ A, headRebate N x) :
    let R := ∑ x ∈ A, headRebate N x
    ∃ q ∈ S, 2*R < (q:ℤ)*strikeMass (lowerRebate N b) A q ∧
      ((A.filter Nat.Prime).card:ℤ) + R < compensation (clippedPulse N b) A q := by
  intro R
  obtain ⟨q,hq,h⟩ := double_choice hs hb h1 hc _ hr (covered_twice ha hcvr)
  have he : strikeMass (lowerRebate N b) A q = strikeMass (headRebate N) A q := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hi,h'⟩ := mem_filter.mp (ha (mem_filter.mp hx).1)
    exact lower_rebate_exact (mem_filter.mp hi).1 h' hb h1 hc
  have hh := choice_balance ha hw hb h1 hc (hs hq)
  rw [← he] at h
  exact ⟨q,hq,h,by unfold R; linarith only [h,hh]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
