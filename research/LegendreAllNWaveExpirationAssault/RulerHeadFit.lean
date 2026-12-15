import BandTransferScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.limits.PureNDyadicPrimeSupply
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.limits.PureNDyadicPrimeSupply

def sharedHead (N : ℕ) := Nat.log 2 N/512

theorem sharedHead_limits {N : ℕ} (hl : 3072 ≤ Nat.log 2 N) :
    6 ≤ sharedHead N ∧ Nat.log 2 N+1 ≤ 600*sharedHead N ∧
    12*sharedHead N+5 ≤ Nat.log 2 N/34 := by
  have ha : 6 ≤ sharedHead N := (Nat.le_div_iff_mul_le (by norm_num : 0 < 512)).mpr hl
  have hb := Nat.div_mul_le_self (Nat.log 2 N) 512
  have hc := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 512)).mp
    (Nat.lt_succ_self (sharedHead N))
  change Nat.log 2 N < (sharedHead N+1)*512 at hc
  change sharedHead N*512 ≤ Nat.log 2 N at hb
  refine ⟨ha,by linarith,?_⟩
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 34)).mpr (by linarith)

theorem generated_below (n z : ℕ) (hl : genPrimeAt n ≤ z) :
    genPrimorial n ∣ primorialUpTo z := by
  induction n with
  | zero =>
    exact (prime_dvd_primorialUpTo_iff Nat.prime_two).mpr hl
  | succ n ih =>
    have hp := genPrimeAt_prime (n+1)
    have hl' := genPrimeAt_step_lt n
    have hc := hp.coprime_iff_not_dvd.mpr
      (mt ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mp hl'.not_ge)
    rw [genPrimorial_succ]
    exact hc.mul_dvd_of_dvd_of_dvd ((prime_dvd_primorialUpTo_iff hp).mpr hl)
      (ih (hl'.le.trans hl))

theorem last_head {z : ℕ} (hz : 2 ≤ z) :
    ∃ n, genPrimeAt n ≤ z ∧ z < genPrimeAt (n+1) := by
  induction z, hz using Nat.le_induction with
  | base => exact ⟨0,le_rfl,by rw [genPrimeAt_small_values.1];norm_num⟩
  | succ z _ ih =>
    obtain ⟨n,ha,hb⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hb) with h|h
    · exact ⟨n,by linarith,h⟩
    exact ⟨n+1,h.ge,h.trans_lt (genPrimeAt_step_lt _)⟩

theorem cuborial_fit {N n : ℕ} (hl : 3072 ≤ Nat.log 2 N) (hh : genPrimeAt n ≤ sharedHead N) :
    ((genPrimorial n)^3)^2*30 ≤ turnScale N := by
  have h := (Nat.le_of_dvd (primorialUpTo_pos _) (generated_below _ _ hh)).trans
    (odd_primorial_le_four_pow _)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left h 3) 2)
    (by norm_num : 30 ≤ 2^5)).trans
  rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_mul,←pow_mul,←pow_add,turnScale]
  exact Nat.pow_le_pow_right (by norm_num)
    (by linarith only [(sharedHead_limits hl).2.2])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
