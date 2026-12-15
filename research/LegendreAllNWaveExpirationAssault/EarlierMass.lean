import EarlierPrice
import ReversePrices
import SourceExchange
import TurnBudget
import PowerChange
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem coarse_room {N m R : ℕ} (hn : 2^25 ≤ N) (hr : 2^R ≤ N)
    (hb : shellTop N ≤ R*m) :
    1000*N*(Nat.log 2 N+2) ≤ m := by
  have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hr
  have hh := (square_bin (show 22 ≤ Nat.log 2 N from
    le_trans (by norm_num) (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn))).trans
      (Nat.pow_log_le_self 2 (by linarith : N ≠ 0))
  have he : 1000*R*(Nat.log 2 N+2) ≤ N := by
    nlinarith only [hh,h,Nat.mul_le_mul_right (Nat.log 2 N+2) h]
  rw [shell_top_eval] at hb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R by
    by_contra! hr'
    rw [Nat.eq_zero_of_le_zero hr',zero_mul] at hb
    nlinarith)
  linarith only [hb,Nat.mul_le_mul_left N he,Nat.zero_le N]

theorem wide_landing {N m R : ℕ} (hn : 2^25 ≤ N) (hr : 2^R ≤ N)
    (hb : shellTop N ≤ R*m) (hm : 8*m ≤ shellTop N)
    (hc : ∀ x y : ℕ, N ≤ x → x+m=y → y ≤ R*m → 2^(36*m/25) ≤ newSources x y) :
    10 * clipMass N m + 19*(m:ℤ)*N ≤ 0 := by
  have hw := coarse_room hn hr hb
  have hh : clipMass N m ≤ (clipWidth N:ℤ)*(18-(m:ℤ)) := by
    rw [reverse_mass_commute,← nsmul_eq_mul,← card_range (clipWidth N),← sum_const,card_range]
    apply sum_le_sum
    intro i hi
    have hi' : i < 2*N := (mem_range.mp hi).trans_le (Nat.sub_le _ _)
    have hN : 100*N ≤ N*N := Nat.mul_le_mul_right N (by linarith)
    have ht := shell_top_eval N
    let x := shellTop N-(i+m)
    let y := shellTop N-i
    have hx : 5*(shellTop N/6) ≤ x :=
      Nat.le_sub_of_add_le (by linarith only [hN,ht,hm,hi',Nat.div_mul_le_self (shellTop N) 6])
    have hnx : N ≤ x := Nat.le_sub_of_add_le (by linarith only [hN,ht,hm,hi'])
    have he : x+m=y := by
      unfold x y
      rw [←Nat.sub_sub,Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith only [hN,ht,hm,hi']))]
    have hy : y ≤ shellTop N := Nat.sub_le _ _
    change priceTrace N y-priceTrace N x ≤ _
    linarith only [earlier_fall hn hnx hx he hy hw (hc x y hnx he (hy.trans hb))]
  have h0 : 1000 ≤ m := by
    have h1 : 1000*N*2 ≤ m := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans hw
    linarith
  have hw' : 49*N ≤ 25*clipWidth N := by
    have hs : clipWidth N+N/25=2*N := Nat.sub_add_cancel (by linarith [Nat.div_le_self N 25])
    linarith only [hs,Nat.div_mul_le_self N 25]
  have hl : 19*m*N + 180*clipWidth N ≤ 10*clipWidth N*m := by
    linarith only [Nat.mul_le_mul_right m hw',Nat.mul_le_mul_right N h0,
      show clipWidth N ≤ 2*N from Nat.sub_le _ _,Nat.zero_le N]
  have hi : 19*(m:ℤ)*N+180*clipWidth N ≤ 10*clipWidth N*(m:ℤ) := by exact_mod_cast hl
  linarith only [hh,hi]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
