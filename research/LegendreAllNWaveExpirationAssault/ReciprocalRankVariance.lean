import ReciprocalRankCenter
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx PowerBitmapAndBackfillClock

def pairVariance (x : ℕ) := ∑ d ∈ x.divisors, (divisorSkew x d)^2

theorem tower_variance {p : ℕ} (hp : p.Prime) (k : ℕ) :
    3 * pairVariance (p^k) =
      ((p^k).divisors.card:ℤ)*bigOmega (p^k)*(bigOmega (p^k)+2) := by
  have he (n : ℕ) :
      3*∑ i ∈ range n, (2*(i:ℤ)-k)^2 =
      (n:ℤ)*((n-1)*(4*n-2)-6*k*(n-1)+3*k^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      push_cast
      ring
  rw [pairVariance,Nat.sum_divisors_prime_pow hp]
  simp only [divisorSkew,prime_tower_rank hp]
  have hc : ((p^k).divisors.card:ℤ) = (k:ℤ)+1 := by
    have h := Nat.sum_divisors_prime_pow (k:=k) (f:=fun _ => (1:ℤ)) hp
    simpa using h
  rw [hc,he]
  push_cast
  ring

theorem pair_variance_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    pairVariance (a*b) =
      (a.divisors.card:ℤ)*pairVariance b + (b.divisors.card:ℤ)*pairVariance a := by
  rw [pairVariance,divisor_pair_read ha hb hc]
  have h (d : ℕ) (hd : d ∈ a.divisors) :
      ∑ e ∈ b.divisors, divisorSkew (a*b) (d*e)^2 =
        pairVariance b + (b.divisors.card:ℤ)*divisorSkew a d^2 := by
    have he :
        ∑ e ∈ b.divisors, divisorSkew (a*b) (d*e)^2 =
        ∑ e ∈ b.divisors, (divisorSkew b e^2 + divisorSkew a d^2 +
          2*divisorSkew a d * divisorSkew b e) := by
      refine sum_congr rfl fun e he => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      have he0 := Nat.pos_of_mem_divisors he
      unfold divisorSkew
      rw [(clock_hyperbola (d:=a) (u:=b) ha hb).1,
        (clock_hyperbola (d:=d) (u:=e) hd0 he0).1]
      push_cast
      ring
    rw [he,sum_add_distrib,sum_add_distrib,←mul_sum,centered_skew,
      mul_zero,add_zero,sum_const,nsmul_eq_mul]
    rfl
  rw [sum_congr rfl h,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  rfl

theorem rank_variance (x : ℕ) :
    3*pairVariance x ≤ (x.divisors.card:ℤ)*bigOmega x*(bigOmega x+2) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => simp [pairVariance]
  | prime_pow p k hp => exact (tower_variance hp k).le
  | coprime a b ha hb hc ia ib =>
    have hp := lt_trans Nat.zero_lt_one ha
    have hq := lt_trans Nat.zero_lt_one hb
    have he : ((a*b).divisors.card:ℤ) = (a.divisors.card:ℤ)*b.divisors.card := by
      simpa using divisor_pair_read hp hq hc (fun _ => (1:ℤ))
    rw [pair_variance_product hp hq hc,he,(clock_hyperbola (d:=a) (u:=b) hp hq).1,Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left ia (Int.natCast_nonneg b.divisors.card),
      mul_le_mul_of_nonneg_left ib (Int.natCast_nonneg a.divisors.card),
      show (0:ℤ) ≤ a.divisors.card*(↑b.divisors.card:ℤ)*bigOmega a*bigOmega b by positivity]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
