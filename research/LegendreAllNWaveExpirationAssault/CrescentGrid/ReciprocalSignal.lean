import SignedAxisLaw
import BundleDepth
import AxisDepth
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N b x d p : ℕ}

def signalCell (N d u : ℕ) : ℤ :=
  axisSign N d * axisSign N u -
    if axisDepth N u = 2 then (axisDepth N d : ℤ) else 0

theorem upper_axis_zero (hp : p.Prime) (hz : gridRoot N < p) : axisDepth N p = 0 := by
  rw [axis_depth_linear N hp.pos]
  refine sum_eq_zero fun q hq => ?_
  obtain ⟨hi,pq⟩ := mem_filter.mp hq
  exact zero_height_of_miss hp.pos pq fun h =>
    (mem_Ioc.mp hi).2.not_gt (hz.trans_eq ((Nat.prime_dvd_prime_iff_eq pq hp).mp h).symm)

theorem signal_partition (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    placedDigits N x (gridRoot N) N = bankProductsAt N N x ∪ clippedOuter N N x ∧
    Disjoint (bankProductsAt N N x) (clippedOuter N N x) := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  constructor
  · ext d
    rw [placed_digit_iff hi,mem_union,bankProductsAt,mem_filter,mem_Ioc,clipped_outer_mem hi le_rfl]
    constructor
    · rintro ⟨hl,hu,hd⟩
      by_cases hp : d.Prime
      · exact Or.inr ⟨hl,hu,hp,hd⟩
      exact Or.inl ⟨⟨hl,hu⟩,short_composite_absorbed hi hr hb hd hu hp⟩
    rintro (⟨⟨hl,hu⟩,hd⟩|⟨hl,hu,_,hd⟩)
    · exact ⟨hl,hu,hd.trans (bank_dvd (gridRoot N) (Nat.one_le_of_lt (mem_Ioc.mp hi).1))⟩
    exact ⟨hl,hu,hd⟩
  refine disjoint_left.mpr fun d hd he => ?_
  obtain ⟨hl,_,hp,_⟩ := (clipped_outer_mem hi le_rfl).mp he
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hi).1
  exact hl.not_ge ((bank_support (z:=gridRoot N) h0 hp).mp (mem_filter.mp hd).2).2

theorem cell_depth (N : ℕ) (hx : 1 ≤ x) (hd : d ∣ x) :
    axisDepth N x = axisDepth N d + axisDepth N (x/d) := by
  have hd1 := Nat.pos_of_dvd_of_pos hd hx
  exact (congrArg (axisDepth N) (Nat.mul_div_cancel' hd).symm).trans
    (axis_depth_mul N hd1 (Nat.div_pos (Nat.le_of_dvd hx hd) hd1))

theorem signal_row (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N) (hx : x ∈ headRows N b) :
    axisSign N x - ∑ d ∈ placedDigits N x (gridRoot N) N, signalCell N d (x/d) =
      axisRow N x + quarticRefund N x := by
  have hm := (mem_filter.mp hx).1
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  obtain ⟨he,hd⟩ := signal_partition hb hx
  have h1 (d : ℕ) (ha : d ∈ bankProductsAt N N x) :
      signalCell N d (x/d) =
        (axisDepth N x:ℤ)-3-(if axisDepth N x = 4 then 2 else 0) := by
    obtain ⟨hk,hu,hv,_⟩ := bank_product_depth hb hz hx ha
    have he' : axisDepth N d = 2 := by rw [axisDepth,hu,hk]
    have ht := cell_depth N h0 hv
    rw [he'] at ht
    have hiff : axisDepth N (x/d) = 2 ↔ axisDepth N x = 4 := by constructor <;> intro <;> linarith
    simp only [signalCell,axisSign,he',hiff]
    push_cast
    linarith only [ht]
  have h2 (d : ℕ) (ha : d ∈ clippedOuter N N x) :
      signalCell N d (x/d) = 1-(axisDepth N x:ℤ) := by
    obtain ⟨hl,_,hp,hv⟩ := (clipped_outer_mem hm le_rfl).mp ha
    have ht := cell_depth N h0 hv
    rw [upper_axis_zero hp hl,zero_add] at ht
    simp [signalCell,axisSign,upper_axis_zero hp hl,ht]
  rw [he,sum_union hd,sum_congr rfl h1,sum_congr rfl h2,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
  unfold axisSign axisRow quarticRefund
  dsimp only
  split <;> push_cast <;> ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
