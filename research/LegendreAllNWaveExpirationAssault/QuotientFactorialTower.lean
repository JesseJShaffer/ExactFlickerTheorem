import SignedCrest
import Mathlib.Data.Nat.Choose.Factorization
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


def liftedHeight (x d k p : ℕ) := ∑ i ∈ Ico 1 (k+1), x/(d*p^i)

theorem factorial_tower_read {U x d k : ℕ} (hx : x ≤ U)
    (hk : Nat.log 2 U ≤ k) :
    (x/d).factorial = depthProduct U (liftedHeight x d k) := by
  apply Nat.eq_of_factorization_eq (Nat.factorial_ne_zero _) (depth_pos ..).ne'
  intro p
  by_cases hp : Nat.Prime p
  · have hh : Nat.log p (x/d) < k+1 := Nat.lt_succ_of_le
      ((Nat.log_anti_left (by norm_num : 1<2) hp.two_le).trans
        ((Nat.log_mono_right ((Nat.div_le_self x d).trans hx)).trans hk))
    rw [Nat.factorization_factorial hp hh,depth_at hp]
    by_cases hu : p ≤ U
    · rw [ite_eq_left hu]
      simp only [liftedHeight,Nat.div_div_eq_div_mul]
    rw [ite_eq_right hu]
    exact sum_eq_zero fun i hi => Nat.div_eq_of_lt
      (((Nat.div_le_self x d).trans hx).trans_lt
        ((lt_of_not_ge hu).trans_le (Nat.le_self_pow (Nat.ne_of_gt (mem_Ico.mp hi).1) p)))
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

def shellLevels (N : ℕ) := 2*(Nat.log 2 N+2)

theorem shell_levels_suffice {N : ℕ} (hn : 2 ≤ N) :
    Nat.log 2 (N*N+2*N) ≤ shellLevels N := by
  have ht := Nat.lt_pow_succ_log_self (by norm_num : 1<2) N
  have hu : N*N+2*N ≤ (2*N)^2 := by nlinarith
  have hh : 2*N < 2^(Nat.log 2 N+2) := by
    rw [show Nat.log 2 N+2=(Nat.log 2 N).succ+1 by rfl,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left ht (by norm_num)
  unfold shellLevels
  rw [mul_comm 2 (Nat.log 2 N+2)]
  have hi := hu.trans_lt (Nat.pow_lt_pow_left hh (by norm_num : 2 ≠ 0))
  rw [←pow_mul] at hi
  exact (Nat.log_lt_of_lt_pow (by have : 0<N := by linarith
                                  positivity) hi).le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
