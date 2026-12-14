module

public import DualLayer

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem dual_complement {N q r d e k : ℕ}
    (hl : N*N < q*(r*d)*e) (hu : q*(r*d)*e < (N+1)*(N+1))
    (hqr : q*r ≤ N) (hd : 2^k*d < N) (hw : 2^(k-1)*N < q*(r*d)) :
    1 < d ∧ 1 < e ∧ 2^(k-1)*e < N+2 := by
  have h1 : N < q*(r*d) := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hw
  have h2 : d < N := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hd
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hl)
  refine ⟨lt_of_not_ge (fun h => h1.not_ge (by rw [← mul_assoc]; simpa using
    (Nat.mul_le_mul hqr h))),?_,?_⟩
  · by_contra! he
    rw [← mul_assoc q r] at hl
    exact hl.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul hqr h2.le) he).trans_eq (mul_one _))
  · have h3 := (Nat.mul_lt_mul_of_pos_right hw hp).trans_le
      (show q*(r*d)*e ≤ N*(N+2) by linarith)
    rw [mul_comm (2^(k-1)) N,mul_assoc] at h3
    exact lt_of_mul_lt_mul_left' h3

theorem dual_width_pos {J a j : ℕ} (hj : j ≤ J) (ha : 1 ≤ a) :
    1 ≤ dualWidth J a j := by
  rw [dualWidth,ite_eq_left hj]
  exact Nat.mul_pos (by positivity) ha

theorem dual_even_halves {n i : ℕ} (hn : Even n) (hk : 2 ≤ n)
    (hi : Even i) (h : i ≤ n-2) : Even (n-2-i) :=
  (Nat.even_sub h).mpr (iff_of_true ((Nat.even_sub hk).mpr
    (iff_of_true hn (by exact even_two))) hi)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
