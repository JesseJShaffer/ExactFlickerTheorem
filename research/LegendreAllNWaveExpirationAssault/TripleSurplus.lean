import PriceMoment
import SeparateTriples
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave

theorem octave_eight {k : ℕ} (hk : 128 ≤ k) : 2^66 * k^8 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : 128*(k+1) ≤ 129*k := by linarith
    have hh := Nat.pow_le_pow_left h 8
    rw [mul_pow,mul_pow] at hh
    rw [pow_succ 2 k]
    linarith only [hh,ih,Nat.zero_le (k^8)]

theorem octave_root {N : ℕ} (hn : 2^128 ≤ N) :
    2^33 * (Nat.log 2 N)^4 ≤ N.sqrt := by
  have h := octave_eight (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn)
  have hl := Nat.pow_log_le_self 2 (show N ≠ 0 by linarith)
  apply Nat.le_sqrt.mpr
  rw [show 2^33 * (Nat.log 2 N)^4 * (2^33 * (Nat.log 2 N)^4) =
    2^66 * (Nat.log 2 N)^8 by ring]
  exact h.trans hl

theorem paid_diagonal {N : ℕ} (hn : 2^128 ≤ N) :
    200*(Nat.log 2 N : ℤ) * (↑(N*N+1) : ℤ) *
      (128 * (Nat.log 2 N : ℤ) * (N.sqrt+1 : ℕ))^3 ≤ (N:ℤ)^4 := by
  have he : 1 ≤ N.sqrt := Nat.sqrt_pos.mpr (by linarith)
  have hh : N*N+1 ≤ 2*(N*N) := by nlinarith
  let l := Nat.log 2 N
  let t := N.sqrt
  have hl : 2^33 * l^4 * t ≤ N := (Nat.mul_le_mul_right t (octave_root hn)).trans (Nat.sqrt_le N)
  have hi : 128*l*(t+1) ≤ 256*l*t := by
    have ht : 1 ≤ t := he
    nlinarith
  have hc : 200*l*(N*N+1)*(128*l*(t+1))^3 ≤ N^4 := by
    calc
      _ ≤ 200*l*(2*(N*N))*(256*l*t)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (Nat.pow_le_pow_left hi _)
      _ ≤ (2^33 * l^4 * t) * (t*t) * (N*N) := by
        linarith only [Nat.zero_le (l^4*t^3*(N*N))]
      _ ≤ N*N*(N*N) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl (Nat.sqrt_le N))
      _ = _ := by ring
  exact_mod_cast hc

/-- Across *all* earlier origins, with all signs on three different owners
retained. Repeated owners have been paid out of half the forced mass. -/
theorem missed_distinct_triples {N : ℕ} (hn : 2^128 ≤ N) (hd : ¬ ShellPrime N) :
    (N:ℤ)^4 < 400*(Nat.log 2 N : ℤ)*positiveTripleMass N := by
  have hc := missed_cube (show 2^25 ≤ N by linarith) hd
  have hu := cube_sum_upper (show 2 ≤ N by linarith)
  have he := mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg (Nat.log 2 N))
  linarith only [hc,he,paid_diagonal hn]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
