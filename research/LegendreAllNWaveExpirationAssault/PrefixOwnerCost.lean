import OwnerReserve
import PriceShift
import OrderedPayments
import ExteriorGrid
import OwnerPrice
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def ownerClip (N K x : ℕ) : ℤ :=
  ∑ p ∈ oldExterior N, (ownerPrice p : ℤ) * (crest30 (max 5 (min K (x/p))) - 1)

/-- Clipping a contiguous sequence loses at most one mark in either direction.
The whole omitted path is a single difference at two positions. -/
theorem clip_tail {N K x y : ℕ} (hk : K ≤ N) (he : x ≤ y) :
    |(crest30 (max 5 (min N y)) - crest30 (max 5 (min N x))) -
      (crest30 (max 5 (min K y)) - crest30 (max 5 (min K x)))| ≤ 1 := by
  rcases le_total K x with hl|hl
  · rw [min_eq_left hl,min_eq_left (hl.trans he),sub_self,sub_zero]
    rcases crest_values (max 5 (min N y)) with g|g <;>
      rcases crest_values (max 5 (min N x)) with h|h <;> norm_num [g,h]
  rw [min_eq_right hl,min_eq_right (hl.trans hk),sub_sub_sub_cancel_right]
  rcases crest_values (max 5 (min N y)) with g|g <;>
    rcases crest_values (max 5 (min K y)) with h|h <;> norm_num [g,h]

theorem owner_clip_loss {N K B x y : ℕ} (hk : K ≤ N) (he : x ≤ y)
    (hy : y < (K+1)*(B+1)) :
    |(priceTrace N y - priceTrace N x) - (ownerClip N K y - ownerClip N K x)| ≤
      (bandPrice N B:ℤ) := by
  rw [priceTrace,priceTrace,ownerClip,ownerClip,←sum_sub_distrib,←sum_sub_distrib,
    ←sum_sub_distrib,bandPrice,sum_filter,Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [←mul_sub,←mul_sub,←mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  by_cases h : p ≤ B
  · rw [ite_eq_left h,abs_mul,Int.abs_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (clip_tail hk (Nat.div_le_div_right he))
  have hv : y/p ≤ K := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (exterior_source hp).2.2.pos).mpr
      (hy.trans_le (Nat.mul_le_mul_left _ (Nat.lt_of_not_ge h))))
  have hx : x/p ≤ K := (Nat.div_le_div_right he).trans hv
  rw [min_eq_right (hv.trans hk),min_eq_right (hx.trans hk),min_eq_right hv,
    min_eq_right hx,sub_self,mul_zero,abs_zero]
  exact Nat.cast_nonneg _


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
