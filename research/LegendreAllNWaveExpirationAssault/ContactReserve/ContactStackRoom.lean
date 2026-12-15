import ContactScale
import ContactStackScale
import LagScale

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

variable {N k : ℕ}

theorem stack_physical_room (hl : 4000000000 ≤ Nat.log 2 N) (h : stackFits N k) :
    28*stackWidth N k ≤ N ∧ stackDepth N k * stackWidth N k ≤ N ∧
      290*k*stackDepth N k * stackWidth N k * stackWidth N k ≤ N := by
  let H := stackWidth N k
  let M := stackDepth N k
  have hw : 290*k ≤ H := by
    refine le_trans ?_ (stack_width_cost h)
    unfold lagScale
    linarith only [Nat.mul_le_mul_left k hl,Nat.zero_le k]
  have hk := h.1
  have hs : 290 ≤ H := by linarith only [hw,hk]
  have hd : 1 ≤ M := by
    unfold M stackDepth contactDepth
    generalize (1580:ℕ) = a
    exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have hy := (contact_order hl).2.1
  rw [←(stack_cut_exact h).1] at hy
  have ht : M*H^3 ≤ N := by
    have he := (Nat.le_mul_of_pos_left (H^4) (Nat.two_pow_pos
      (Nat.log 2 N/2840*1260-4*stackIndex N k)))
    have hi := (Nat.mul_le_mul_right (contactDepth N) he).trans hy
    change contactDepth N * H * H^3 ≤ N
    rw [mul_assoc,←pow_succ',mul_comm]
    exact hi
  have hm : M*H ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num : (3:ℕ) ≠ 0) H)).trans ht
  have hh : 28*H ≤ N := by
    have he : H^3 ≤ N := (Nat.le_mul_of_pos_left _ hd).trans ht
    rw [pow_succ] at he
    exact (Nat.mul_le_mul_right _ (show 28 ≤ H^2 by nlinarith only [hs])).trans he
  refine ⟨hh,hm,?_⟩
  change 290*k*M*H*H ≤ N
  linarith only [ht,Nat.mul_le_mul_right (M*H*H) hw]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
