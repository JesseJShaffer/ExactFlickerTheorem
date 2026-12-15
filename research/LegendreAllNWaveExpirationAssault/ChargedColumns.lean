import ExactCarryArea
import AddressTent
import PriceShift
import ExteriorGrid
import OrderedPayments
import OwnerPrice
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def markedColumn (x H j : ℕ) := Ioc (x/j) ((x+H)/j)

theorem marked_area {j : ℕ} (hj : 0 < j) (a H m : ℕ) :
    (∑ s ∈ range m, (markedColumn (a+s) H j).card) = phaseArea a H m j := by
  unfold markedColumn phaseArea windowSum extraCell
  simp_rw [Nat.card_Ioc,Nat.add_div (a := a+_) (b := H) hj,
    add_assoc,Nat.add_sub_cancel_left,sum_add_distrib]
  simp

theorem marked_cut {p : ℕ} (hp : 0 < p) (N x H : ℕ) :
    (crest30 (max 5 (min N ((x+H)/p))) - 1) - (crest30 (max 5 (min N (x/p))) - 1) =
      ∑ i ∈ range N, (if p ∈ markedColumn x H (i+1) then levelMark i else 0) := by
  have h (b : ℕ) := crest_profile N b 0 hp
  simp only [Nat.sub_zero] at h
  rw [h,h,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [markedColumn,mem_Ioc,Nat.div_lt_iff_lt_mul (Nat.succ_pos i),
    Nat.le_div_iff_mul_le (Nat.succ_pos i),markEnd,Nat.sub_pos_iff_lt,Nat.lt_succ_iff]
  by_cases ht : x < p*(i+1)
  · simp [ht,not_le.mpr ht]
  have he := le_of_not_gt ht
  simp [ht,he,he.trans (Nat.le_add_right x H)]

def exteriorWeight (N p : ℕ) : ℤ :=
  if p ∈ oldExterior N then ownerPrice p else 0

theorem weighted_marked_column (N x H : ℕ) :
    priceTrace N (x+H)-priceTrace N x =
      ∑ i ∈ range N, levelMark i * ∑ p ∈ markedColumn x H (i+1), exteriorWeight N p := by
  rw [priceTrace,priceTrace,←sum_sub_distrib]
  trans ∑ p ∈ oldExterior N, ∑ i ∈ range N,
    if p ∈ markedColumn x H (i+1) then levelMark i*(ownerPrice p:ℤ) else 0
  · refine sum_congr rfl fun p hp => ?_
    rw [←mul_sub,marked_cut (exterior_source hp).2.2.pos,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp [mul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [exteriorWeight,mul_sum,mul_ite,mul_zero]
  rw [←sum_filter,←sum_filter]
  congr 1
  ext p
  simp [and_comm]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
