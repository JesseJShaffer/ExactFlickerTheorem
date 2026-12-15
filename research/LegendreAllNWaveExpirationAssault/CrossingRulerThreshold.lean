import BandTransferScale
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def phaseFactor (N : ℕ) := 2^(Nat.log 2 N/2840)

theorem ruler_square_control {k : ℕ} (hk : 64 ≤ k) :
    117600000*(2840*(k+1)+2)^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih,hj,Nat.mul_le_mul_left j hj]

theorem phase_factor_room {N : ℕ} (hl : 181760 ≤ Nat.log 2 N) :
    2 ≤ phaseFactor N ∧ 117600000*(Nat.log 2 N+2)^2 ≤ phaseFactor N ∧
    ∃ e, 2840 ≤ e ∧ phaseFactor N^e ≤ N := by
  let k := Nat.log 2 N/2840
  have hk : 64 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2840)).mpr hl
  have hup : Nat.log 2 N ≤ 2840*(k+1) := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2840)).mp (Nat.lt_succ_self _)).le
  have hh := (Nat.mul_le_mul_left 117600000
    (Nat.pow_le_pow_left (Nat.add_le_add_right hup 2) 2)).trans (ruler_square_control hk)
  refine ⟨(Nat.le_self_pow (by linarith : k ≠ 0) 2),hh,2840,le_rfl,?_⟩
  have hn : N ≠ 0 := by intro he; rw [he,Nat.log_zero_right] at hl; norm_num at hl
  rw [phaseFactor,←pow_mul]
  exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.div_mul_le_self _ 2840)).trans
    (Nat.pow_log_le_self 2 hn)

theorem phase_factor_le_turn (N : ℕ) : phaseFactor N ≤ turnScale N :=
  Nat.pow_le_pow_right (by norm_num : 0 < 2)
    (Nat.div_le_div_left (by norm_num : 34 ≤ 2840) (by norm_num))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
