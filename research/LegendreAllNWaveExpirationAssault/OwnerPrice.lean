import MovingOwners
import SignedCrest
import OrderedPayments
import ExteriorGrid
import ExteriorFloor
import BalancedPrefix
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def ownerPrice (p : ℕ) := Nat.log 2 (p^20)

theorem price_height {N p : ℕ} (hn : 2 ≤ N) (hp : p ∈ oldExterior N) :
    ownerPrice p ≤ 40 * Nat.log 2 N := by
  have hu := Nat.pow_le_pow_left (exterior_octave hn hp).2 20
  rw [← pow_mul,← pow_mul] at hu
  unfold ownerPrice
  refine (Nat.log_mono_right hu).trans ?_
  rw [Nat.log_pow (by norm_num : 1 < 2)]
  linarith

theorem single_charge {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    (p ^ firstMark y p)^20 * 2^(ownerPrice p * firstMark x p) ≤
    (p ^ firstMark x p)^20 * 2^(ownerPrice p * firstMark y p +
      if firstMark y p ≠ firstMark x p then 1 else 0) := by
  have hl : 2^(ownerPrice p) ≤ p^20 := Nat.pow_log_le_self _ (pow_ne_zero _ hp.ne')
  have hu : p^20 ≤ 2^(ownerPrice p+1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le
  rcases crest_values (x/p) with hx|hx <;> rcases crest_values (y/p) with hy|hy <;>
    norm_num [firstMark,hx,hy] <;> first | assumption | exact hl.trans (Nat.le_mul_of_pos_right _ (by norm_num))

def sumPrice (N x : ℕ) := ∑ p ∈ oldExterior N, ownerPrice p * firstMark x p

theorem charge_product {N : ℕ} (hn : 10 ≤ N) :
    (exteriorPhase N (shellTop N))^20 * 2^sumPrice N (N*N) ≤
    (exteriorPhase N (N*N))^20 * 2^(sumPrice N (shellTop N) + (movingOwners N (N*N)).card) := by
  have hc : movingOwners N (N*N) =
      (oldExterior N).filter (fun p => firstMark (shellTop N) p ≠ firstMark (N*N) p) := by
    refine filter_congr fun p hp => ?_
    rw [swing_at_square hn hp,sub_ne_zero,Ne,Ne,Nat.cast_inj]
  have ha := prod_le_prod (s := oldExterior N)
    (fun p hp => single_charge (exterior_source hp).2.2.pos (N*N) (shellTop N))
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow,
      prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_add_distrib,sum_boole,Nat.cast_id] at ha
  rw [prod_exterior,prod_exterior,hc]
  exact ha

def priceWave (N z : ℕ) : ℤ :=
  ∑ p ∈ oldExterior N, (ownerPrice p : ℤ) * sourceSwing N z p

theorem price_wave_square {N : ℕ} (hn : 10 ≤ N) :
    priceWave N (N*N) = (sumPrice N (shellTop N) : ℤ) - sumPrice N (N*N) := by
  rw [priceWave,sumPrice,sumPrice,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [swing_at_square hn hp,Nat.cast_mul,Nat.cast_mul,mul_sub]

/-- One fixed sum handles every shell. The floor cost is paid only at
changing owners, with no charge at any inactive earlier column. -/
theorem missed_price {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    (2:ℤ)*N < priceWave N (N*N) + 16 := by
  have hs := empty_shell_exterior hn hd
  have ha := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hs (by norm_num : 20 ≠ 0))
    (pow_pos (by norm_num : 0 < 2) (sumPrice N (N*N)))
  have he := ha.trans_le (charge_product (show 10 ≤ N by linarith))
  rw [mul_pow,mul_comm ((2^(N/5))^20),mul_assoc,← pow_mul,← pow_add] at he
  have hl := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_left he)
  have hg := moving_card (N:=N) (le_refl (N*N))
  have ht : N/5*20 + sumPrice N (N*N) < sumPrice N (shellTop N) + 2*N :=
    hl.trans_le (Nat.add_le_add_left hg _)
  have hr := Nat.div_add_mod N 5
  have hm : N%5 ≤ 4 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  rw [price_wave_square (by linarith)]
  linarith only [hr,hm,ht]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
