import CrossingRulerThreshold
import ReciprocalPhaseDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

def contactTop (N : ℕ) := phaseFactor N ^ 1260
def contactWindow (N : ℕ) := rootWindow N (phaseHead N) (contactTop N)
def contactDepth (N : ℕ) := phaseFactor N ^ 1580

variable {N : ℕ}

theorem contact_order (hl : 4000000000 ≤ Nat.log 2 N) :
    phaseHead N ≤ contactTop N ∧ contactTop N * contactDepth N ≤ N ∧
    N < phaseFactor N ^ 2841 := by
  obtain ⟨hf,_,e,he,ht⟩ := phase_factor_room (le_trans (by norm_num) hl)
  have hp := Nat.zero_lt_of_lt hf
  unfold phaseHead contactTop contactDepth
  refine ⟨?_,?_,?_⟩
  · generalize h : (1260:ℕ) = r
    exact Nat.pow_le_pow_right hp (by linarith only [h])
  · rw [←pow_add]
    generalize h : (1260:ℕ)+1580 = r
    exact (Nat.pow_le_pow_right hp (show r ≤ e by linarith only [h,he])).trans ht
  · have h := phase_head_horizon hl
    rw [phaseHead,←pow_mul,show (3:ℕ)*947 = 2841 by norm_num] at h
    exact h

theorem contact_top_le (hl : 4000000000 ≤ Nat.log 2 N) :
    contactTop N ≤ N := by
  have hf := (phase_factor_room (N:=N) (le_trans (by norm_num) hl)).1
  have hp : 0 < contactDepth N := by
    unfold contactDepth
    generalize (1580:ℕ) = r
    exact Nat.pow_pos (Nat.zero_lt_of_lt hf)
  exact (Nat.le_mul_of_pos_right _ hp).trans (contact_order hl).2.1

theorem contact_depth_power (hl : 4000000000 ≤ Nat.log 2 N) :
    N ^ 5 < contactDepth N ^ 9 := by
  have hf := (phase_factor_room (N:=N) (le_trans (by norm_num) hl)).1
  have hu := Nat.pow_lt_pow_left (contact_order hl).2.2 (by norm_num : (5:ℕ) ≠ 0)
  unfold contactDepth
  rw [←pow_mul] at hu ⊢
  refine lt_of_lt_of_le hu ?_
  generalize h : (2841:ℕ)*5 = r
  generalize g : (1580:ℕ)*9 = s
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hf) (by linarith only [h,g])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
