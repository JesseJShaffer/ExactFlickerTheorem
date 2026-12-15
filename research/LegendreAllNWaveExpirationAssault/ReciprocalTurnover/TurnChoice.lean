import TurnBoard
import TurnFloor
import TurnMoments
import TurnCompensation
import TurnHeadOnly

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N b W q : ℕ} {A S : Finset ℕ}

theorem covered_twice (ha : A ⊆ pulse1Survivors W N b)
    (hs : ∀ x ∈ A, lowerBand N.sqrt x ⊆ S) :
    2*(∑ x ∈ A, headRebate N x) ≤ strikeLinear (headRebate N) A S := by
  rw [strike_linear_read,mul_sum]
  refine sum_le_sum fun x hx => ?_
  by_cases h : (lowerBand N.sqrt x).card ≤ 1
  · simp [headRebate,Nat.sub_eq_zero_of_le h]
  refine mul_le_mul_of_nonneg_right ?_ (head_rebate_nonnegative N x)
  have he : lowerBand N.sqrt x ⊆ struckLabels S x := by
    intro p hp
    have hu := (mem_filter.mp (mem_filter.mp (ha hx)).1).1
    exact mem_filter.mpr ⟨hs x hx hp,((proper_read_on_shell hu).mp (mem_filter.mp hp).1).2.2⟩
  exact_mod_cast (show 2 ≤ (struckLabels S x).card from
    le_trans (show 2 ≤ (lowerBand N.sqrt x).card from lt_of_not_ge h) (card_le_card he))

theorem choice_balance (ha : A ⊆ pulse1Survivors W N b) (hw : 2 ∣ W)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) :
    compensation (clippedPulse N b) A q + (∑ x ∈ A, headRebate N x) =
      ((A.filter Nat.Prime).card:ℤ) + (q:ℤ)*strikeMass (lowerRebate N b) A q := by
  have hr (x : ℕ) (hx : x ∈ A) : clippedPulse N b x + headRebate N x =
      if x.Prime then 1 else 0 := by
    obtain ⟨hi,h'⟩ := mem_filter.mp (ha hx)
    obtain ⟨hu,hw'⟩ := mem_filter.mp hi
    exact clipped_pulse_rebate hu hw' hw h' hb h1 hc
  have he := sum_congr (s₁ := A) rfl hr
  simp only [sum_add_distrib,sum_boole] at he
  have hn : strikeMass (clippedPulse N b) A q + strikeMass (lowerRebate N b) A q = 0 := by
    rw [strikeMass,strikeMass,←sum_add_distrib]
    apply sum_eq_zero
    intro x hx
    obtain ⟨ha',hd⟩ := mem_filter.mp hx
    obtain ⟨hi,h'⟩ := mem_filter.mp (ha ha')
    have hu := (mem_filter.mp hi).1
    rw [lower_rebate_exact hu h' hb h1 hc,hr x ha',ite_eq_right]
    intro hp
    obtain ⟨ht,pp⟩ := mem_filter.mp hq
    have hg := (mem_Ioc.mp ht).2.trans (Nat.sqrt_le_self N)
    rw [(Nat.prime_dvd_prime_iff_eq pp hp).mp hd] at hg
    exact (mem_Ioc.mp hu).1.not_ge (hg.trans (by nlinarith))
  rw [compensation,eq_neg_of_add_eq_zero_left hn,←he]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
