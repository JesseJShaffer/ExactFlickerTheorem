import LabelRankBalance
import DescendingLabelSources
import ChargeByPriceRise
import PeriodicLabelBand
import PulseBandLinearity
import OwnerPrice
import PricedCrestTurns
import OwnerTurnoverRead
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def signedLabelPulse (d p : ℕ) : ℤ := if d ∣ p ∧ Squarefree d then labelSpin d else 0

def shortPrice (B p : ℕ) := (ownerPrice p:ℤ)*∑ d ∈ shortLabels p B, labelSpin d

theorem priced_pulse_bound (p d : ℕ) : |signedLabelPulse d p| ≤ ((1:ℕ):ℤ) := by
  unfold signedLabelPulse
  split
  · simp [labelSpin,abs_pow]
  norm_num

theorem priced_pulse_period {d t : ℕ} (ht : d ∣ t) (p : ℕ) :
    signedLabelPulse d (p+t) = signedLabelPulse d p := by
  simp only [signedLabelPulse,periodic_prices_bound ht]

theorem short_price_read (B p : ℕ) :
    shortPrice B p = ∑ d ∈ Icc 1 B, (ownerPrice p:ℤ)*signedLabelPulse d p := by
  simp only [shortPrice,shortLabels,sum_filter,signedLabelPulse,mul_sum]

theorem short_price_band {N T A L B : ℕ} (ht : B^2*30 ≤ T) (hn : 16*T^33 ≤ N)
    (ha : 6 ≤ A) (hh : N ≤ T*A) (he : A+L ≤ N+1) :
    (T:ℤ)*|paidChunk crestSign (shortPrice B) N A L| ≤
      1720*B*((Nat.log 2 N:ℤ)+1)*N^2 := by
  have h0 : shortPrice B = fun p =>
      ∑ d ∈ Icc 1 B, (ownerPrice p:ℤ)*signedLabelPulse d p :=
    funext (short_price_read B)
  rw [h0,paid_sum crestSign (fun d p => (ownerPrice p:ℤ)*signedLabelPulse d p)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Int.natCast_nonneg T)).trans
  rw [mul_sum]
  have h1 (d : ℕ) (h : d ∈ Icc 1 B) :
      (T:ℤ)*|paidChunk crestSign (fun p => (ownerPrice p:ℤ)*signedLabelPulse d p) N A L| ≤
      1720*((Nat.log 2 N:ℤ)+1)*N^2 := by
    obtain ⟨hd,hu⟩ := mem_Icc.mp h
    exact price_band_bound hd ((Nat.mul_le_mul_right 30 (Nat.pow_le_pow_left hu 2)).trans ht)
      hn ha hh he (fun p => priced_pulse_bound p d) (fun p _ u => priced_pulse_period u p)
  apply (sum_le_sum h1).trans
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  exact le_of_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
