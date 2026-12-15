import AbsentCharge
import ReversePrices
import ShellOctaves
import AlignedSubinterval
import TurnBudget
import PowerChange
import VerticalCrest
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem crest_top_control {N x : ℕ} (hn : 2^25 ≤ N) (hu : x ≤ shellTop N) :
    crestValue x ≤ 2^(4*x/3+N) := by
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
      linarith only [hh,ht,hk,Nat.zero_le m]

/-- A wide deficit paid out of the earlier primorial, even if there
are fresh primes elsewhere in this shell. -/
theorem backward_discount {N i : ℕ} (hn : 2^25 ≤ N)
    (hp : ∀ x : ℕ, N*N ≤ x → 2^(36*x/25) ≤ primorialUpTo x)
    (hi : i < clipWidth N) :
    10*backwardValue N i + 21*(shellTop N : ℤ) ≤ 0 := by
  let x := shellTop N - i
  have hw : clipWidth N ≤ 2*N := Nat.sub_le _ _
  have h : N*N ≤ x := Nat.le_sub_of_add_le (by rw [shell_top_eval]; linarith)
  have hy : x ≤ shellTop N := Nat.sub_le _ _
  have ha := charge_deficit hn (hp x h) (crest_top_control hn hy)
  have hb := absent_trace (by linarith : 10 ≤ N) h hy
  have ht : 36*x < (36*x/25+1)*25 := (Nat.div_lt_iff_lt_mul
    (by norm_num : 0 < 25)).mp (Nat.lt_succ_self _)
  have hh : 2^25*N ≤ x := (Nat.mul_le_mul_right _ hn).trans h
  have ht' : 21*shellTop N ≤ 10 * ∑ p ∈ absentSources N x, ownerPrice p := by
    linarith only [ha,hh,ht,Nat.div_mul_le_self (4*x) 3,hn,shell_top_eval N,h]
  have hq : (21:ℤ)*shellTop N ≤ 10 * (↑(∑ p ∈ absentSources N x, ownerPrice p) : ℤ) := by
    exact_mod_cast ht'
  unfold backwardValue
  linarith only [hb,hq]

theorem terminal_discount {N m : ℕ} (hn : 2^25 ≤ N)
    (hp : ∀ x : ℕ, N*N ≤ x → 2^(36*x/25) ≤ primorialUpTo x)
    (hl : shellTop N ≤ m) (hu : m ≤ shellTop N + 64*N) :
    clipMass N m + 4*(m:ℤ)*N ≤ 0 := by
  have he : 10 * clipMass N m ≤ (clipWidth N : ℤ) * (-21 * shellTop N) := by
    rw [reverse_mass_commute,mul_sum,← nsmul_eq_mul,← card_range (clipWidth N),← sum_const,card_range]
    apply sum_le_sum
    intro i hi
    rw [backward_zero (hl.trans (Nat.le_add_left _ _)),sub_zero]
    linarith only [backward_discount hn hp (mem_range.mp hi)]
  have hw : 49*N ≤ 25*clipWidth N := by
    unfold clipWidth
    have h := Nat.div_mul_le_self N 25
    have hv := Nat.sub_add_cancel (show N/25 ≤ 2*N by linarith)
    linarith
  have hb : 40*m*N ≤ 21*clipWidth N * shellTop N := by
    have ht := Nat.mul_le_mul_right (shellTop N) hw
    have hv := Nat.mul_le_mul_right N hu
    have hn' := Nat.mul_le_mul_right (N*N) hn
    rw [shell_top_eval] at ht hv ⊢
    nlinarith only [ht,hv,hn',Nat.zero_le (N*N)]
  have hcast : (40:ℤ)*m*N ≤ 21*clipWidth N*shellTop N := by exact_mod_cast hb
  linarith only [he,hcast]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
