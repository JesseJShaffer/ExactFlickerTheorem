import ColumnSupport
import ColumnTranspose
import ChargedColumns
import OwnerPrice
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem signal_range (K x H p : ℕ) :
    |labelSignal K x H p| ≤ 1 := by
  unfold labelSignal
  rw [sub_sub_sub_cancel_right]
  rcases crest_values (max 5 (min K ((x+H)/p))) with a|a <;>
    rcases crest_values (max 5 (min K (x/p))) with b|b <;> norm_num [a,b]

theorem octave_band {Z N : ℕ} (hz : 2^128 ≤ Z) (hn : N ≤ 2*Z) :
    128 ≤ Nat.log 2 Z ∧ Nat.log 2 N ≤ Nat.log 2 Z+1 := by
  have hk := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hz
  refine ⟨hk, Nat.le_of_lt_succ ?_⟩
  have h : N < 2^(Nat.log 2 Z+1+1) := by
    rw [pow_succ']
    exact hn.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _) (by norm_num))
  by_cases h0 : N = 0
  · simp [h0]
  exact Nat.log_lt_of_lt_pow h0 h

theorem centered_weight {Z N : ℕ} (hz : 2^128 ≤ Z) (hl : Z ≤ N) (hn : N ≤ 2*Z)
    (p : ℕ) :
    |exteriorWeight N p - 29| ≤ 40*((Nat.log 2 Z:ℤ)+1) := by
  obtain ⟨h1,h2⟩ := octave_band hz hn
  rw [abs_le,exteriorWeight]
  split
  next hp =>
    have h := price_height (by linarith) hp
    constructor <;> linarith
  constructor <;> linarith

theorem label_read_cap {Z N : ℕ} (hz : 2^128 ≤ Z) (hl : Z ≤ N) (hn : N ≤ 2*Z)
    (K p : ℕ) :
    |labelRead N K p| ≤ 40*(Nat.log 2 Z:ℤ)*Z := by
  have hs : |∑ s ∈ range (N/3), labelSignal K (N*N+s) (2*N-N/3) p| ≤ (↑(N/3):ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht := sum_le_sum (s := range (N/3)) fun s _ => signal_range K (N*N+s) (2*N-N/3) p
    simpa using ht
  rw [labelRead,abs_mul]
  apply (mul_le_mul (centered_weight hz hl hn p) hs (abs_nonneg _) (by positivity)).trans
  have h : 40*(Nat.log 2 Z+1)*(N/3) ≤ 40*Nat.log 2 Z*Z := by
    have hk := (octave_band hz hn).1
    linarith only [Nat.mul_le_mul_right Z hk,
      Nat.mul_le_mul_left (Nat.log 2 Z+1) ((Nat.mul_div_le N 3).trans hn),Nat.zero_le Z]
  exact_mod_cast h

theorem label_square_cap {Z N : ℕ} (hz : 2^128 ≤ Z) (hl : Z ≤ N) (hn : N ≤ 2*Z)
    (K : ℕ) :
    (∑ p ∈ columnLabels N, (labelRead N K p)^2) ≤ 10000*(Nat.log 2 Z:ℤ)^3*(Z:ℤ)^3 := by
  obtain ⟨h1,h2⟩ := octave_band hz hn
  have hc : (↑(columnLabels N).card:ℤ) ≤ 6*(Nat.log 2 Z:ℤ)*Z := by
    exact_mod_cast ((label_budget N).trans
      (Nat.mul_le_mul (show 2*Nat.log 2 N+5 ≤ 3*Nat.log 2 Z by linarith) hn)).trans
        (show 3*Nat.log 2 Z*(2*Z) ≤ 6*Nat.log 2 Z*Z by apply le_of_eq;ring)
  have he (p : ℕ) : (labelRead N K p)^2 ≤ (40*(Nat.log 2 Z:ℤ)*Z)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (label_read_cap hz hl hn K p) _
  refine (sum_le_sum (fun p _ => he p)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
  linarith only [show 0 ≤ (Nat.log 2 Z:ℤ)^3*(Z:ℤ)^3 by positivity]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
