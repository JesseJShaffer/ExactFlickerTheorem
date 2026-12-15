import DifferenceSources
import DifferenceTower
import RemoteColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


/-- The top is measured between two different prime labels on one physical column. -/
def rayRange (N j : ℕ) := (2*N-1)/j

def setAside (M z j : ℕ) :=
  (Ioc 0 (M/z) ∪ echoedGaps M j) ∪ differenceTower M z.sqrt 1

theorem set_aside_bound {N z j J : ℕ} (hj : j ∈ remoteColumns N z J)
    (hz : 1 ≤ z.sqrt) (hz' : Nat.log 2 N ≤ z.sqrt) (M : ℕ) :
    z.sqrt*(setAside M z j).card ≤ 5*M := by
  have h₁ : z.sqrt*(Ioc 0 (M/z)).card ≤ M := by
    rw [Nat.card_Ioc,Nat.sub_zero]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le_self _)).trans (Nat.mul_div_le _ _)
  have h₂ : z.sqrt*(echoedGaps M j).card ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hz
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le z)).trans ((echoed_gaps_count hj M).trans
      (Nat.mul_le_mul_right _ hz'))
  have h₃ := gap_tower_budget hz M 1
  rw [one_mul,pow_one] at h₃
  rw [setAside]
  apply le_trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_union_le _ _) _))
  linarith only [h₁,h₂,h₃]

theorem kept_difference_spec {N z j t : ℕ} (hj : 0 < j) (ht : 0 < t) (hu : t*j < 2*N)
    (h : t ∉ setAside (rayRange N j) z j) (hz : 0 < z) :
    2*N ≤ t*j*z ∧ (∀ q ∈ j.primeFactors, ¬q ∣ t) ∧ ∀ d > z.sqrt, ¬d^2 ∣ t := by
  have htt : t ≤ rayRange N j := (Nat.le_div_iff_mul_le hj).mpr (Nat.le_pred_of_lt hu)
  refine ⟨?_,?_,?_⟩
  · apply le_of_not_gt
    intro hs
    rw [mul_right_comm] at hs
    exact h (mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨ht,
      (Nat.le_div_iff_mul_le hz).mpr ((Nat.le_div_iff_mul_le hj).mpr (Nat.le_pred_of_lt hs))⟩)))
  · intro q hq hqt
    exact h (mem_union_left _ (mem_union_right _ (echoed_gaps_iff.mpr ⟨ht,htt,q,hq,hqt⟩)))
  · intro d hd hdt
    exact h (mem_union_right _ (gap_tower_iff.mpr ⟨ht,htt,d,hd,hdt⟩))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
