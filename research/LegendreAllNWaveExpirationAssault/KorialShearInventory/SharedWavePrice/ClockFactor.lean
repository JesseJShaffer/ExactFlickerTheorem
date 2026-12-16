import DivisorClock
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LegendreQuadMajorantAndSqfreeDepth LegendreClosure.KorialFTDMFilterBank GoldbachO1GreedyDualOffDiag
variable {m d b : ℕ}

theorem clock_common_read (hm : 0 < m) (b : ℕ) :
    clockRead m b = clockRead (m.gcd b) (m.gcd b) := by
  have hd := Nat.gcd_pos_of_pos_left b hm
  have hs : m.divisors.filter (· ∣ b) = (m.gcd b).divisors.filter (· ∣ m.gcd b) := by
    ext i
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',hd.ne',
      ne_eq,not_false_eq_true,and_true,and_self]
  rw [clockRead,clockRead,← sum_filter,← sum_filter,hs]

theorem clock_at_divisor (hm : 0 < m) (hf : Squarefree m) :
    |clockRead m m| = m.totient := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = 1
    · simp [he,clockRead]
    let p := m.minFac
    let k := m/p
    have hp : p.Prime := Nat.minFac_prime he
    have hk : k < m := Nat.div_lt_self hm hp.one_lt
    have eq : p*k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hu : 0 < k := Nat.pos_of_mul_pos_left (show 0 < p*k by rwa [eq])
    have ht := Nat.squarefree_mul_iff.mp (show Squarefree (p*k) by rw [eq]; exact hf)
    have hc : clockRead k (p*k) = clockRead k k := by
      rw [clock_common_read hu,Nat.gcd_eq_left (dvd_mul_left k p)]
    rw [← eq,clock_prime_step hp ht.1 hu.ne',hc,abs_mul,abs_neg,ih _ hk hu ht.2.2,
      Nat.totient_mul ht.1,Nat.totient_prime hp,wOrthZ_eq_ite_dvd,ite_eq_left (dvd_mul_right p k)]
    have hu' : (1:ℚ) ≤ p := by exact_mod_cast hp.one_le
    push_cast [Nat.cast_sub hp.one_le]
    rw [abs_of_nonneg (sub_nonneg.mpr hu')]

theorem clock_column_abs (hm : 0 < m) (hf : Squarefree m) (b : ℕ) :
    |clockColumn m b| = 1/kernelG idQ (m / m.gcd b) := by
  have hd := Nat.gcd_pos_of_pos_left b hm
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left m b)
  have ht : m.totient = (m.gcd b).totient * (m / m.gcd b).totient :=
    (congrArg Nat.totient he).symm.trans (Nat.totient_mul (Nat.coprime_of_squarefree_mul
      (he.symm ▸ hf : Squarefree (m.gcd b * (m / m.gcd b)))))
  have hp : (0:ℚ) < (m.gcd b).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  rw [clockColumn,kernelG_id_eq_totient,kernelG_id_eq_totient,abs_div,
    abs_of_nonneg (show (0:ℚ) ≤ (m.totient:ℚ) from Nat.cast_nonneg _),clock_common_read hm b,
    clock_at_divisor hd (hf.squarefree_of_dvd (Nat.gcd_dvd_left m b)),ht,Nat.cast_mul,
    ← mul_one ((m.gcd b).totient:ℚ)]
  field_simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
