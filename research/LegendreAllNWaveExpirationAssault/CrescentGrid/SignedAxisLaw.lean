import AxisCases
import ShortDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalDepthRead

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b x : ℕ}

def axisRow (N x : ℕ) : ℤ :=
  let k : ℤ := axisDepth N x
  1-k + (k-1)*(clippedOuter N N x).card + (3-k)*(bankProductsAt N N x).card

/-- Restore both missing orientations at a four-source product. -/
def quarticRefund (N x : ℕ) : ℕ :=
  if axisDepth N x = 4 then 2*(bankProductsAt N N x).card else 0

def axisLoss (N x : ℕ) : ℕ :=
  if axisDepth N x = 3 ∧ shellBank N x = x then 2
  else if axisDepth N x = 4 then 3 - (bankProductsAt N N x).card
  else if axisDepth N x = 5 then 4 + 2*(bankProductsAt N N x).card else 0

theorem high_axis_read (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hk : 3 ≤ axisDepth N x) : (clippedOuter N N x).card =
      if shellBank N x = x then 0 else 1 := by
  have hm := (mem_filter.mp hx).1
  have hd := hb.trans_le (axis_large_bank hx hk)
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have hu : x / shellBank N x ≤ N := by
    have he : shellBank N x * (x / shellBank N x) = x := Nat.mul_div_cancel' (bank_dvd _ h0)
    exact le_of_not_gt fun h =>
      (by nlinarith only [(mem_Ioc.mp hm).2] : x < (N+1)*(N+1)).not_ge
        ((Nat.mul_le_mul hd h).trans he.le)
  rw [large_bank_clip hm ((grid_root_le N).trans_lt hd),residualInClip]
  by_cases e : shellBank N x = x
  · simp [e]
  simp [hd,hu,e]

theorem signed_axis_law (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N) (hx : x ∈ headRows N b) :
    axisRow N x + quarticRefund N x + axisLoss N x = if x.Prime then 1 else 0 := by
  have hm := (mem_filter.mp hx).1
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have hd := Nat.pos_of_dvd_of_pos (bank_dvd (gridRoot N) h0) h0
  rcases eq_or_ne (axisDepth N x) 0 with he|he
  · obtain ⟨hj,hh⟩ := axis_unit_case hm (hz.trans (grid_root_le N)) he
    by_cases hp : x.Prime
    · simp [hp] at hh
      simp [axisRow,quarticRefund,axisLoss,he,hj,hh,hp]
    simp [hp] at hh
    simp [axisRow,quarticRefund,axisLoss,he,hj,hh,hp]
  have hn : ¬x.Prime := fun hp => he ((depth_zero_iff_unit hd).mpr
    ((unit_bank_rough hm).mpr (prime_clears_cut hm hp (grid_root_le N))))
  rw [ite_eq_right hn]
  rcases Nat.eq_or_lt_of_le (show 1 ≤ axisDepth N x from Nat.pos_of_ne_zero he) with hk|hk
  · have hj := bundle_pascal_cap hb hz hx
    rw [←hk,show Nat.choose 1 2 = 0 by norm_num [Nat.choose]] at hj
    simp [axisRow,quarticRefund,axisLoss,←hk,Nat.eq_zero_of_le_zero hj]
  rcases Nat.eq_or_lt_of_le (show 2 ≤ axisDepth N x from hk) with h2|h2
  · have ht := axis_two_case hb hz hx h2.symm
    norm_num [axisRow,quarticRefund,axisLoss,←h2]
    linarith only [ht]
  have hh := high_axis_read hb hx h2
  rcases Nat.eq_or_lt_of_le (show 3 ≤ axisDepth N x from h2) with h3|h3
  · by_cases hs : shellBank N x = x <;>
      norm_num [axisRow,quarticRefund,axisLoss,←h3,hh,hs]
  have hs : shellBank N x = x :=
    bank_four_absorbs hm (mem_filter.mp hx).2 (paired_cube_cut hb) hb h3
  rw [ite_eq_left hs] at hh
  rcases Nat.eq_or_lt_of_le (show 4 ≤ axisDepth N x from h3) with h4|h4
  · have hj := bundle_four_cap hb hz hx h4.symm
    norm_num [axisRow,quarticRefund,axisLoss,←h4,hh,Nat.cast_sub hj]
    ring
  have h5 : axisDepth N x = 5 := le_antisymm
    (by rw [axisDepth,hs]; exact screened_depth hb hx) h4
  norm_num [axisRow,quarticRefund,axisLoss,h5,hh]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
