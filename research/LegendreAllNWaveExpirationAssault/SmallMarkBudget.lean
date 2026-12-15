import MissingSourceBank
import SignedCrest
import ShellOctaves
import AlignedSubinterval
import TurnBudget
import PowerChange
import VerticalCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.limits.PureNDyadicPrimeSupply
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Goldbach.limits.PureNDyadicPrimeSupply

theorem recover_prefix (x : ℕ) :
    primorialUpTo x ≤ crestValue x * primorialUpTo (x/6) := by
  have h := absent_product 0 x
  rw [pow_zero,mul_one] at h
  refine h.trans (Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le ?_ ?_))
  · intro p hp
    obtain ⟨ha,_,he⟩ := mem_filter.mp hp
    obtain ⟨hl,hprime⟩ := mem_derivedGeneratorFinset_iff_prime.mp ha
    refine mem_derivedGeneratorFinset_iff_prime.mpr ⟨?_,hprime⟩
    by_contra! hu
    have hc := crest_middle_vanishes hprime.pos hl hu le_rfl
    have ht := first_cast x p
    rw [hc,Nat.div_self hprime.pos,he] at ht
    norm_num [crest30] at ht
  · exact fun p hp _ => (mem_derivedGeneratorFinset_iff_prime.mp hp).2.pos

theorem small_crest_rate {N x : ℕ} (hn : 2^25 ≤ N) (hu : x ≤ shellTop N) :
    crestValue x ≤ 2^(4*x/3+N/100) := by
  let m := Nat.log 2 N + 2
  let s := x/30+1
  have he : x < 30*s := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self _)
  have hh : 30*s ≤ x+30 := by
    unfold s
    linarith only [Nat.mul_div_le x 30]
  have hp := Nat.mul_pos (by norm_num : 0 < 30) (Nat.succ_pos (x/30))
  have hl := shell_heights hn (show 0^3 ≤ shellTop N by simp)
  have h2 : 30*s ≤ 2^(2*m+1) := by
    rw [pow_succ]
    have ht : 30 ≤ shellTop N := by rw [shell_top_eval]; nlinarith
    have hg : shellTop N ≤ 2^(2*m) := hl.1
    linarith only [hg,hu,hh,ht]
  calc
    _ ≤ crestValue (30*s) * (30*s)^90 := crest_short he.le le_rfl hp hh
    _ ≤ 2^(40*s) * (2^(2*m+1))^31 * (2^(2*m+1))^90 :=
      Nat.mul_le_mul ((crest_prefix (Nat.succ_pos (x/30))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left s
          (by norm_num : 0 < 30)).trans h2) 31))) (Nat.pow_le_pow_left h2 90)
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have ht : 4*x < (4*x/3+1)*3 := (Nat.div_lt_iff_lt_mul
        (by norm_num : 0 < 3)).mp (Nat.lt_succ_self _)
      have hk : 100*(360*m+120) ≤ N := hl.2.2.2
      have hd := (Nat.div_lt_iff_lt_mul (by norm_num : 0<100)).mp (Nat.lt_succ_self (N/100))
      linarith only [hh,ht,hk,hd,show 2 ≤ m from Nat.le_add_left _ _]


theorem small_bank_limit {N : ℕ} (hn : 2^25 ≤ N) :
    primorialUpTo N ≤ 2^(33*N/20) := by
  have hu : N ≤ shellTop N := by rw [shell_top_eval]; nlinarith
  have h := (recover_prefix N).trans (Nat.mul_le_mul (small_crest_rate hn hu)
    ((recover_prefix (N/6)).trans (Nat.mul_le_mul
      (small_crest_rate hn ((Nat.div_le_self _ _).trans hu)) (odd_primorial_le_four_pow _))))
  rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_add,←pow_add,show (2:ℕ)^2=4 by norm_num] at h
  refine h.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  apply (Nat.le_div_iff_mul_le (by norm_num : 0<20)).mpr
  linarith only [Nat.div_mul_le_self (4*N) 3,Nat.div_mul_le_self (4*(N/6)) 3,
    Nat.div_mul_le_self N 6,Nat.div_mul_le_self (N/6) 6,Nat.div_mul_le_self N 100,Nat.zero_le N]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
