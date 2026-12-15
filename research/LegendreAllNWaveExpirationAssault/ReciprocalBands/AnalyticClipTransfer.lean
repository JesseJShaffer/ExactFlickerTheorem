import AnalyticSignedHead
import AnalyticBandReserve
import ReciprocalBandBalance
import ReciprocalSourceBands
import ReciprocalColumnLimit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

noncomputable section

variable {x y z b N p : ℕ}

/-- Every physical slot scores at most one even before the early screen. -/
theorem band_top (hx : x ∈ shellSet N) (he : N < (y+1)*(z+1)) :
    bandValue y z x ≤ 1 := by
  unfold bandValue
  by_cases hs : 1 < (lateLow y z x).card
  · obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hs
    have ht := separated_pair_exclusion hx he (mem_filter.mp hp).1
      (mem_filter.mp hq).1 hpq (mem_filter.mp hp).2 (mem_filter.mp hq).2
    have h1 : (1:ℝ) ≤ (lateLow y z x).card := by exact_mod_cast hs.le
    have h2 : ((upperBand z x).card:ℝ) ≤ 1 := by exact_mod_cast ht
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1)
      (sub_nonneg.mpr h2)).trans zero_le_one
  have h1 : ((lateLow y z x).card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hs
  exact (mul_le_of_le_one_right (sub_nonneg.mpr h1)
    (sub_le_self _ (Nat.cast_nonneg _))).trans (sub_le_self _ (Nat.cast_nonneg _))

/-- At a removed row retain one copy of every extra middle strike and the
    difference between the worst and actual late score. -/
def middleReturn (b y z x : ℕ) : ℝ :=
  ((((priceBand b y).filter (· ∣ x)).card):ℝ) -
    (if isZRough y x then 0 else bandValue y z x)

theorem middleReturn_nonneg (hx : x ∈ shellSet N)
    (he : N < (y+1)*(z+1)) (hc : isZRough b x) : 0 ≤ middleReturn b y z x := by
  unfold middleReturn
  split
  · simp
  rename_i h
  rw [above_bank_iff] at h
  push Not at h
  obtain ⟨p,hp,hd,hy⟩ := h
  have hm := card_pos.mpr (show ((priceBand b y).filter (· ∣ x)).Nonempty from
    ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨above_bank_iff.mp hc p hp hd,hy⟩,hp⟩,hd⟩⟩)
  exact sub_nonneg.mpr ((band_top hx he).trans (by exact_mod_cast Nat.one_le_of_lt hm))

theorem middle_return_balance (hb : b ≤ y) (N z : ℕ) :
    screenSum N b (bandValue y z) + screenSum N b (middleReturn b y z) =
    screenSum N y (bandValue y z) +
    ∑ p ∈ priceBand b y, (((shellSet N).filter (fun x => p ∣ x ∧ isZRough b x)).card:ℝ) := by
  have hc : ((shellSet N).filter (isZRough b)).filter (isZRough y) =
      (shellSet N).filter (isZRough y) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun ⟨⟨h,_⟩,h'⟩ => ⟨h,h'⟩, fun ⟨h,h'⟩ =>
      ⟨⟨h,above_bank_iff.mpr fun p hp hd => hb.trans_lt (above_bank_iff.mp h' p hp hd)⟩,h'⟩⟩
  have ht (q : ℕ) : (shellSet N).filter (fun x => q ∣ x ∧ isZRough b x) =
      ((shellSet N).filter (isZRough b)).filter (q ∣ ·) := by
    ext
    simp only [mem_filter]
    tauto
  unfold screenSum
  rw [←hc, sum_filter (p := isZRough y)]
  simp only [ht,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm (s := priceBand b y),←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [middleReturn,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  split <;> ring

def terminalBill (N b y : ℕ) (D : ℕ → ℕ) : ℝ :=
  ∑ p ∈ priceBand b y, (clipBill (N*N/p) ((N*N+2*N)/p) (D p) : ℝ)

/-- An arbitrary support length may be chosen for each sheared column. -/
theorem signed_head_transfer (hb : b ≤ y) (N z : ℕ)
    (D : ℕ → ℕ) (hd : ∀ p ∈ priceBand b y, 1 ≤ D p ∧ D p ≤ b) :
    screenSum N b (bandValue y z) + screenSum N b (middleReturn b y z) ≤
      screenSum N y (bandValue y z) + terminalBill N b y D := by
  rw [middle_return_balance hb]
  apply add_le_add_right
  refine sum_le_sum fun p hp => ?_
  have h := column_gram_limit (Nat.le_add_right (N*N) (2*N)) (mem_filter.mp hp).2.pos
    (hd p hp).1 (hd p hp).2
  simpa only [shellSet,Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr h

theorem signed_head_prime_floor (hb : b ≤ y) (he : N < (y+1)*(z+1))
    (hu : N*N+2*N < (z+1)^3)
    (D : ℕ → ℕ) (hd : ∀ p ∈ priceBand b y, 1 ≤ D p ∧ D p ≤ b) :
    screenSum N b (bandValue y z) + screenSum N b (middleReturn b y z) +
      screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) ≤
      (((shellSet N).filter Nat.Prime).card:ℝ) + terminalBill N b y D := by
  have h : screenSum N y (bandValue y z) +
      screenSum N y (fun x => (missedLowerRepeats z x:ℝ)) ≤
      (((shellSet N).filter Nat.Prime).card:ℝ) := by
    rw [screenSum,screenSum,←sum_add_distrib]
    have ht : ((shellSet N).filter (isZRough y)).filter Nat.Prime ⊆
        (shellSet N).filter Nat.Prime := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    refine le_trans ?_ (Nat.cast_le.mpr (card_le_card ht))
    rw [card_filter,Nat.cast_sum]
    exact sum_le_sum fun x hx => le_of_eq (by
      push_cast
      exact paid_band_score (mem_filter.mp hx).1 (mem_filter.mp hx).2 he hu)
  linarith only [h,signed_head_transfer hb N z D hd]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
