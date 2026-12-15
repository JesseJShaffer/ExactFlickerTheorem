import Goldbach.Research.LegendreReciprocalTurnover.TurnNegative
import Goldbach.Research.LegendreReciprocalTurnover.TurnMoments
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalWaveRead

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N W b t h x : ℕ} {A : Finset ℕ}

/-- Fixed on the physical address. The read does not change as the screened
    head advances. A label counts once regardless of its power height. -/
def headRebate (N x : ℕ) : ℤ :=
  (((lowerBand N.sqrt x).card-1:ℕ):ℤ) * max (lateValue N x) 0

theorem head_rebate_nonnegative (N x : ℕ) : 0 ≤ headRebate N x :=
  mul_nonneg (Int.natCast_nonneg _) (le_max_right _ _)

theorem fixed_short_labels (hx : x ∈ shellSet N) (hr : isZRough b x) :
    lowerBand N.sqrt x = struckLabels (gapPrimes b N.sqrt) x := by
  ext r
  rw [lowerBand,mem_filter,proper_read_on_shell hx,struckLabels,mem_filter,
    gapPrimes,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨⟨above_bank_iff.mp hr r h.1.1 h.1.2.2,h.2⟩,h.1.1⟩,h.1.2.2⟩,
    fun h => ⟨⟨h.1.2,h.1.1.2.trans (Nat.sqrt_le_self N),h.2⟩,h.1.1.2⟩⟩

theorem first_order_rebate (hx : x ∈ shellSet N) (hw : x.Coprime W) (hW : 2 ∣ W)
    (hr : isZRough b x) (hb : N < (b+1)^3) (hw' : b ≤ N.sqrt) :
    let m := (struckLabels (gapPrimes b N.sqrt) x).card
    lateValue N x - (m:ℤ)*lateValue N x + headRebate N x =
      (if x.Prime then (1:ℤ) else 0) + if 1 < m ∧ tileValue N x < 0 then 1 else 0 := by
  intro m
  rw [headRebate,fixed_short_labels hx hr]
  change lateValue N x - (m:ℤ)*lateValue N x + ((m-1:ℕ):ℤ) * max (lateValue N x) 0 = _
  rcases Nat.eq_zero_or_pos m with he|he
  · have hh : x ∈ unstruck (({x} : Finset ℕ).filter (isZRough b)) (gapPrimes b N.sqrt) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_singleton_self _,hr⟩,he⟩
    rw [head_transfer _ hw'] at hh
    have ho := Nat.coprime_two_right.mp (hw.of_dvd_right hW)
    rw [terminal_read hx ho (mem_filter.mp hh).2,he]
    simp
  have hc : ¬ x.Prime := by
    intro hp
    obtain ⟨p,hh⟩ := card_pos.mp he
    obtain ⟨hh,hd⟩ := mem_filter.mp hh
    obtain ⟨hi,pp⟩ := mem_filter.mp hh
    have ht := (mem_Ioc.mp hi).2.trans (Nat.sqrt_le_self N)
    rw [(Nat.prime_dvd_prime_iff_eq pp hp).mp hd] at ht
    exact (mem_Ioc.mp hx).1.not_ge (ht.trans (by nlinarith))
  rw [ite_eq_right hc]
  by_cases ht : 1 < m ∧ tileValue N x < 0
  · have hu := tile_depth hx (Subset.refl _) hb ht.2.ne
    have hm : m = 2 := by change m < 3 at hu; linarith [ht.1]
    have hv := (negative_slot hx hw hW hr hb ht.1 ht.2).1
    have hl : lateValue N x = -1 := by
      unfold tileValue at hv
      split at hv
      · exact hv
      · norm_num at hv
    rw [ite_eq_left ht,hm,hl]
    norm_num
  rw [ite_eq_right ht]
  rcases Nat.eq_or_lt_of_le (show 1 ≤ m from he) with e|e
  · simp [←e]
  have h0 : 0 ≤ tileValue N x := le_of_not_gt fun h => ht ⟨e,h⟩
  have hl : 0 ≤ lateValue N x := by
    rw [signed_bank_partition hx]
    split <;> linarith
  rw [max_eq_left hl,Nat.cast_sub (show 1 ≤ m from he),Nat.cast_one]
  ring

theorem first_order_lower (hx : x ∈ shellSet N) (hw : x.Coprime W) (hW : 2 ∣ W)
    (hr : isZRough b x) (hb : N < (b+1)^3) (hw' : b ≤ N.sqrt) :
    let m := (struckLabels (gapPrimes b N.sqrt) x).card
    lateValue N x - (m:ℤ)*lateValue N x ≤
      (if x.Prime then (1:ℤ) else 0) + if 1 < m ∧ tileValue N x < 0 then 1 else 0 := by
  intro m
  exact (le_add_of_nonneg_right (head_rebate_nonnegative N x)).trans_eq
    (first_order_rebate hx hw hW hr hb hw')

/-- No exterior prime test in the lower bound. The price on the right
    is obtained by inverse placement of two lower-band labels. -/
theorem reciprocal_floor (hW : 2 ∣ W) (hb : N < (b+1)^3) (hw' : b ≤ N.sqrt)
    (ha : ∀ x ∈ A, x ∈ shellSet N ∧ x.Coprime W ∧ isZRough b x) :
    (∑ x ∈ A, lateValue N x) - strikeLinear (lateValue N) A (gapPrimes b N.sqrt) ≤
      ((A.filter Nat.Prime).card:ℤ) + (returnSlots N W b).card := by
  have h1 := sum_le_sum (s := A) fun x hx =>
    first_order_lower (ha x hx).1 (ha x hx).2.1 hW (ha x hx).2.2 hb hw'
  simp only [sum_sub_distrib,sum_add_distrib,sum_boole] at h1
  rw [strike_linear_read]
  exact le_trans h1 (add_le_add_right (Int.ofNat_le.mpr (loss_injection hW hb ha)) _)

theorem block_reciprocal_floor (hw : 0 < W) (hW : 2 ∣ W) (hf : board W t h ⊆ shellSet N)
    (hb : N < (b+1)^3) (hw' : b ≤ N.sqrt) :
    let A := (board W t h).filter (isZRough b)
    (∑ x ∈ A, lateValue N x) - strikeLinear (lateValue N) A (gapPrimes b N.sqrt) -
      (returnSlots N W b).card ≤ (blockPure W t h:ℤ) := by
  intro A
  have hc := screened_prime_read hw hf (hw'.trans (Nat.sqrt_le_self N))
  rw [←hc,sub_le_iff_le_add]
  exact reciprocal_floor hW hb hw' (fun x hx =>
    ⟨hf (mem_filter.mp hx).1,(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
