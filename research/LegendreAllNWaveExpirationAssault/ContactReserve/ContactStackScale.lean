import CrossingRulerThreshold
import LagScale
import ContactScale
import ReciprocalPhaseDepth

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

def stackIndex (N k : ℕ) := Nat.log 2 N / 2840 / (128*k)
def stackWidth (N k : ℕ) := 2 ^ stackIndex N k
def stackCut (N k : ℕ) := 2 ^ (Nat.log 2 N / 2840 * 1260 - 4*stackIndex N k)
def stackDepth (N k : ℕ) := contactDepth N * stackWidth N k

def stackFits (N k : ℕ) : Prop :=
  1 ≤ k ∧ 128*k*(64+k^2) ≤ Nat.log 2 N / 2840

variable {N k : ℕ}

theorem stack_index_room (h : stackFits N k) :
    64+k^2 ≤ stackIndex N k ∧ 128*k*stackIndex N k ≤ Nat.log 2 N / 2840 :=
  ⟨(Nat.le_div_iff_mul_le (by have := h.1; positivity)).mpr
    ((Nat.mul_comm ..).le.trans h.2),Nat.mul_div_le ..⟩

theorem stack_cut_exact (h : stackFits N k) :
    stackCut N k * stackWidth N k ^ 4 = contactTop N ∧
    phaseHead N ≤ stackCut N k ∧ stackWidth N k ≤ phaseHead N := by
  have hk := h.1
  have ha := (stack_index_room h).2
  have hh : stackIndex N k ≤ Nat.log 2 N / 2840 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 128*k)).trans ha
  unfold stackCut stackWidth contactTop phaseHead phaseFactor
  rw [←pow_mul,←pow_add,←pow_mul,←pow_mul]
  refine ⟨?_,Nat.pow_le_pow_right (by norm_num) ?_,Nat.pow_le_pow_right (by norm_num) ?_⟩
  · rw [Nat.mul_comm (stackIndex N k) 4,Nat.sub_add_cancel (by linarith only [hh])]
  · exact Nat.le_sub_of_add_le (by linarith only [hh])
  · linarith only [hh]

theorem stack_width_cost (h : stackFits N k) :
    128*k*lagScale N ≤ stackWidth N k := by
  let a := stackIndex N k
  let j := Nat.log 2 N/2840
  have hk := h.1
  have ha : 64+k^2 ≤ a := (stack_index_room h).1
  have ht : j < 128*k*(a+1) := Nat.lt_mul_div_succ j (by positivity)
  have hn : Nat.log 2 N < 2840*(j+1) := Nat.lt_mul_div_succ _ (by norm_num)
  have hr : lagScale N ≤ 128*k*(2840*(a+1)+2) := by
    unfold lagScale
    linarith only [ht,hn,hk]
  have hc := ruler_square_control (show 64 ≤ a by linarith only [ha,Nat.zero_le (k^2)])
  have hb : k^2 ≤ 2840*(a+1)+2 := by linarith only [ha]
  refine (Nat.mul_le_mul_left (128*k) hr).trans (le_trans ?_ hc)
  linarith only [Nat.mul_le_mul_right (2840*(a+1)+2) hb,Nat.zero_le ((2840*(a+1)+2)^2)]

theorem stack_low_cost (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    64*k*lagScale N * (2*stackDepth N k * (stackWidth N k)^2 * stackCut N k) ≤ N := by
  have hp := Nat.mul_le_mul_right
    (contactDepth N * stackWidth N k ^ 3 * stackCut N k) (stack_width_cost h)
  have he := (contact_order hl).2.1
  rw [←(stack_cut_exact h).1] at he
  unfold stackDepth
  linarith only [he,hp]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
