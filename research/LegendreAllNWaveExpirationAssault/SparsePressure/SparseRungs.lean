import SparsePrice
import SparseContacts

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {j N : ℕ}

/-- The two logarithms pick a ruler. Bounds inside the rung keep N itself. -/
def sparseIndex (N : ℕ) := Nat.log 2 (Nat.log 2 N) - 7

theorem sparse_bracket (hn : 1 < N) (hj : 7 ≤ Nat.log 2 (Nat.log 2 N)) :
    (4^(2^sparseIndex N))^64 ≤ N ∧ N < 2^(256*2^sparseIndex N) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : 0 < Nat.log 2 N :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two h0).mpr (by rw [pow_one]; exact hn)
  have h2 : sparseIndex N + 7 = Nat.log 2 (Nat.log 2 N) := Nat.sub_add_cancel hj
  have h3 : 128*2^sparseIndex N ≤ Nat.log 2 N := by
    rw [mul_comm,show 128=2^7 by norm_num,←pow_add,h2]
    exact Nat.pow_log_le_self _ h1.ne'
  have h4 : Nat.log 2 N < 256*2^sparseIndex N := by
    rw [mul_comm,show 256=2^8 by norm_num,←pow_add,show 8=7+1 by rfl,←add_assoc,h2]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  refine ⟨?_,(Nat.log_lt_iff_lt_pow Nat.one_lt_two h0).mp h4⟩
  rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_mul,
    show 2*(2^sparseIndex N*64) = 128*2^sparseIndex N by ring]
  exact (Nat.le_log_iff_pow_le Nat.one_lt_two h0).mp h3

theorem sparse_rung_cap (hj : 46 ≤ j) :
    (40*j+25)*256*100663296 ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    linarith only [hj,ih]

theorem sparse_rung_price (hn : 1 < N) (hj : 9 ≤ Nat.log 2 (Nat.log 2 N)) :
    sparseContacts N ≤ (40*(sparseIndex N:ℚ)+25)*N/((2:ℚ)^sparseIndex N)^2 := by
  have h2 : 2 ≤ sparseIndex N := Nat.le_sub_of_add_le hj
  have h := sparse_contact_bound h2 rfl (sparse_bracket hn (by linarith)).1
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
