import RankStrikeLift
import RootMassHorizon
import TowerSquareWeights
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem divisor_octaves {N k : ℕ} (hn : N < 2^k) :
    ∑ b ∈ Icc 1 N, 1/(b:ℚ) ≤ (k:ℚ) := by
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Ico_right hn)
    (fun _ _ _ => by positivity)).trans ?_
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0 < (2:ℕ)^k := by positivity
    rw [←sum_Ico_consecutive _ h (show 2^k ≤ (2:ℕ)^(k+1) by rw [pow_succ];linarith),
      Nat.cast_succ]
    apply add_le_add ih
    refine le_trans (b:=∑ _b ∈ Ico (2^k) ((2:ℕ)^(k+1)), 1/(((2:ℕ)^k):ℚ))
      (sum_le_sum fun b hb => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp hb).1)) ?_
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2^(k+1)-(2:ℕ)^k=2^k by
      rw [pow_succ,mul_two,Nat.add_sub_cancel]]
    push_cast
    exact (mul_one_div_cancel (by positivity : (2:ℚ)^k ≠ 0)).le

theorem rank_strike_payment {d N m k : ℕ} (hd : 0 < d) (hn : N < 2^k) :
    ∑ b ∈ Icc 1 N, (4:ℚ)^bigOmega d*(rankStrikes N m d b).card ≤
    squareCost d*(3*N*k) := by
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_octaves hn)
    (mul_nonneg (squareCost_nonneg d) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have hp : 0 < b := (mem_Icc.mp hb).1
  have hh : (d:ℚ)^2*b*(rankStrikes N m d b).card ≤ 3*(N:ℚ) := by
    exact_mod_cast rank_strike_cap hd hp N m
  rw [squareCost]
  field_simp
  linarith only [hh]

def rankTotal (N m : ℕ) :=
  ∑ v ∈ rankedPairs N m, 2^bigOmega (v.2+1)

theorem rank_root_bound {N k : ℕ} (hn : N < 2^k) (m : ℕ) :
    (rankTotal N m:ℚ) ≤ rootMass N m*(3*N*k) := by
  have h := Nat.cast_le (α:=ℚ) |>.mpr (rank_strike_count N m)
  rw [rankTotal]
  apply h.trans
  simp only [rootMass,sum_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact sum_le_sum fun _ hd => rank_strike_payment (mem_Icc.mp (mem_filter.mp hd).1).1 hn

theorem owner_rank_total {N k : ℕ} (hn : N < 2^k) :
    rankTotal N 2 ≤ 18*N*k^2 := by
  have h := (rank_root_bound hn 2).trans (mul_le_mul_of_nonneg_right
    (full_rootMass hn) (by positivity))
  exact_mod_cast h.trans (show 6*(k:ℚ)*(3*N*k) ≤ 18*N*k^2 by ring_nf;exact le_rfl)

theorem positive_rank_total {N k : ℕ} (hn : N < 2^k) :
    5*rankTotal N 7 ≤ 28*N*k := by
  have h := rank_root_bound hn 7
  have hu := mul_le_mul_of_nonneg_right (above_five_rootMass N)
    (show (0:ℚ) ≤ N*(k:ℚ) by positivity)
  exact_mod_cast (show (5:ℚ)*rankTotal N 7 ≤ 28*N*k by linarith only [h,hu])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
