import Goldbach.Research.LegendreCubicShear.MovingDigitRead
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N b x p : ℕ}

/-- On the earlier screen this counts prime sources, excluding composite digits. -/
def upperSign (N x : ℕ) : ℤ := 1 - ((outerBand N x).card:ℤ)

def liftedSupply (N b : ℕ) : ℤ :=
  ∑ x ∈ headRows N b, (1 - ((lowerBand N.sqrt x).card:ℤ)) * upperSign N x

def shortRefund (N x : ℕ) : ℕ :=
  if (outerBand N x).card = 0 then (lowerBand N.sqrt x).card - 1 else 0

theorem upperSign_grid (hn : 4 ≤ N) (hx : x ∈ headRows N N.sqrt) :
    upperSign N x = 1 - gridLoad N N x := by
  have he := upper_digits (mem_filter.mp hx).1 (mem_filter.mp hx).2
    (show 1 ≤ N.sqrt from Nat.le_sqrt.mpr (by linarith)) le_rfl
  simp only [placedUpper,placedDigits,Ioc_self,filter_empty,notMem_empty,false_implies,
    implies_true,filter_true] at he
  unfold upperSign gridLoad
  rw [←he]
  rfl

theorem first_short_iff (hx : x ∈ shellSet N) :
    (lowerBand N.sqrt x).card = 0 ↔ x ∈ headRows N N.sqrt := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem,headRows,mem_filter,and_iff_right hx]
  refine ⟨fun h => above_bank_iff.mpr fun p hp hd => lt_of_not_ge fun hle =>
    h p (mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
      ⟨hp,hle.trans (Nat.sqrt_le_self N),hd⟩,hle⟩), ?_⟩
  intro hr p hp
  obtain ⟨hp,hle⟩ := mem_filter.mp hp
  obtain ⟨pp,_,hd⟩ := (proper_read_on_shell hx).mp hp
  exact (above_bank_iff.mp hr p pp hd).not_ge hle

theorem two_lower_sign (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (h : 1 < (lowerBand (gridRoot N) x).card) : (outerBand N x).card ≤ 1 :=
  no_double_mixed_pair (mem_filter.mp hx).1 (mem_filter.mp hx).2 (paired_cube_cut hb) h

theorem supply_row (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    (1 - ((lowerBand N.sqrt x).card:ℤ))*upperSign N x + (shortRefund N x:ℤ) =
      if x ∈ headRows N N.sqrt then upperSign N x else 0 := by
  simp only [←first_short_iff (mem_filter.mp hx).1]
  by_cases h : (lowerBand N.sqrt x).card = 0
  · simp [h,shortRefund]
  rw [ite_eq_right h]
  have hk := Nat.pos_of_ne_zero h
  rcases Nat.eq_or_lt_of_le hk with h1|hg
  · simp [shortRefund,←h1]
  have hs : lowerBand N.sqrt x ⊆ lowerBand (gridRoot N) x :=
    fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans (outer_cut_ge N)⟩
  have hu := two_lower_sign hb hx (hg.trans_le (card_le_card hs))
  rcases (Nat.eq_zero_or_pos (outerBand N x).card) with h0|h0
  · simp only [upperSign,shortRefund,h0,ite_true,Int.natCast_zero,sub_zero,mul_one,
      Nat.cast_sub hk, Nat.cast_one]
    ring
  simp [shortRefund,upperSign,le_antisymm hu h0]

/-- Supply at the square screen, including the exact price of using the earlier screen. -/
theorem lifted_supply_exact (hn : 4 ≤ N) (hb : N < (b+1)^3) (hs : b ≤ N.sqrt) :
    liftedSupply N b + ∑ x ∈ headRows N b, (shortRefund N x:ℤ) =
      ((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N := by
  unfold liftedSupply
  rw [←sum_add_distrib,sum_congr rfl (fun _ hx => supply_row hb hx),←sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (row_subset hs),
    sum_congr rfl (fun _ hx => upperSign_grid hn hx),sum_sub_distrib,grid_load_read,
    sum_const,nsmul_eq_mul,mul_one]

theorem lifted_supply_le (hn : 4 ≤ N) (hb : N < (b+1)^3) (hs : b ≤ N.sqrt) :
    liftedSupply N b ≤ ((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N := by
  rw [←lifted_supply_exact hn hb hs]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
