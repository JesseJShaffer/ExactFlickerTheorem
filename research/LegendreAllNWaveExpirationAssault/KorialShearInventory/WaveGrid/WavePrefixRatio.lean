import WaveUnitClip
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import FlickerWaveform.PrefixCoset_Definition

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FlickerWaveform.PrefixCoset_Definition
variable {n : ℕ}

/-- With a spacing of two the lower endpoint cannot be one beyond a multiple of three. -/
theorem wave_next_rail (n : ℕ) : 3*n+1 ≤ genPrimeAt (n+1) := by
  induction n with
  | zero => exact (genPrimeAt_prime _).one_le
  | succ n ih =>
    have h2 : 2 < genPrimeAt (n+1) :=
      (show 2 = genPrimeAt 0 from rfl).trans_lt (genPrimeAt_strictMono (Nat.succ_pos n))
    have he := genPrimeAt_step_lt (n+1)
    obtain ⟨a,ha⟩ := (genPrimeAt_prime _).odd_of_ne_two h2.ne'
    obtain ⟨b,hb⟩ := (genPrimeAt_prime _).odd_of_ne_two (h2.trans he).ne'
    have hg : genPrimeAt (n+1)+2 ≤ genPrimeAt (n+1+1) := by
      have hh : a < b := by linarith
      linarith
    by_contra! h
    have hd : 3 ∣ genPrimeAt (n+1+1) := ⟨n+1,by linarith⟩
    have hp := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (genPrimeAt_prime _)).mp hd
    linarith

theorem wave_ratio_step {p : ℕ} (hn : 2 ≤ n) (hp : 3*n+1 ≤ p) :
    (n-1)*p^3 ≤ n*(p-1)^3 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 3*n+1+d-1 = 3*n+d by rw [Nat.add_right_comm,Nat.add_sub_cancel]]
  have h : (n-1)*(3*n+1+d)^3 + (3*n+1+d)^3 = n*(3*n+1+d)^3 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ n by linarith)]
  have he : n*(3*n+d)^3 + (3*n+1+d)^3 =
      n*(3*n+1+d)^3 + (18*n^2+8*n+1 + d*(9*n^2+15*n+3) + d^2*(6*n+3) + d^3) := by
    ring
  linarith only [he,h,Nat.zero_le (18*n^2+8*n+1 + d*(9*n^2+15*n+3) + d^2*(6*n+3) + d^3)]

/-- No estimate for the distribution of primes is used. -/
theorem wave_prefix_ratio (hn : 2 ≤ n) :
    genPrimorial n ^3 ≤ 53*(n-1)*(genPrimorial n).totient^3 := by
  induction hn with
  | refl =>
    rw [show genPrimorial 2 = 30 from rfl,wave_thirty_totient]
    norm_num
  | @step n hn ih =>
    have hp := genPrimeAt_prime (n+1)
    have hw := (genPrimorial_two_le n)
    have h0 : ¬ genPrimeAt (n+1) ∣ genPrimorial n := fun hd => (genPrimeAt_step_lt n).not_ge
      (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mp hd)
    have he := card_prefixSurvivors_mul_prime (show 1 ≤ genPrimorial n by linarith) hp h0
    rw [unitResidueFinset_card_eq_totient,unitResidueFinset_card_eq_totient] at he
    rw [genPrimorial_succ,he,mul_pow,mul_pow,Nat.succ_sub_one]
    have hf := wave_ratio_step hn (wave_next_rail n)
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    linarith only [Nat.mul_le_mul_right (53*(genPrimorial n).totient^3) hf]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
