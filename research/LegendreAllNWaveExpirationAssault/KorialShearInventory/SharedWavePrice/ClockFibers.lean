import ClockStrips
import ClockFactor
import ClockBoundary
import DivisorClock
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n c p d b j : ℕ}

def clockFibers (n c p b : ℕ) := (clockBorder n c p).image fun m => m.gcd b

theorem clock_fiber_cap (hn : 256 ≤ n) (hc : 1 ≤ c) (hj : p ≤ genPrimeAt (n+1)^j)
    (hd : d ∈ clockFibers n c p b) :
    (∑ m ∈ clockBorder n c p with m.gcd b = d, |clockColumn m b|) ≤ 32/15*(j:ℚ) := by
  let S := (clockBorder n c p).filter fun m => m.gcd b = d
  have hs := cap2Set_quadSupport n c hc
  have hm : ∀ m ∈ S, m ∈ cap2SetSelbergSupport n c ∧ d ∣ m ∧ c < p*m := by
    intro m h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp (mem_filter.mp ha).1).1,hb ▸ Nat.gcd_dvd_left m b,(mem_filter.mp ha).2⟩
  have hd0 : 0 < d := by
    obtain ⟨m,h,h'⟩ := mem_image.mp hd
    rw [← h']
    exact Nat.gcd_pos_of_pos_left _ (support_pos hs (mem_filter.mp (mem_filter.mp h).1).1)
  have hi : Set.InjOn (fun m => m/d) ↑S := by
    intro m h k l e
    exact (Nat.div_mul_cancel (hm m h).2.1).symm.trans
      ((congrArg (· * d) e).trans (Nat.div_mul_cancel (hm k l).2.1))
  calc
    _ = totalG (S.image fun m => m/d) idQ := by
      rw [totalG,sum_image hi]
      refine sum_congr rfl fun m h => ?_
      have ht := (hm m h).1
      rw [clock_column_abs (support_pos hs ht) (hs.free _ ht),(mem_filter.mp h).2]
    _ ≤ _ := by
      apply clock_strip_mass (c := c/d) hn hj
      · intro k hk
        obtain ⟨m,h,rfl⟩ := mem_image.mp hk
        have ht := (hm m h).1
        have hv := (hm m h).2.1
        obtain ⟨h1,h2⟩ := mem_filter.mp (hs.closed (Nat.div_dvd_of_dvd hv) ht)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1,
          Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp ht).1).2⟩,h2⟩
      · intro k hk
        obtain ⟨m,h,rfl⟩ := mem_image.mp hk
        rw [Nat.div_lt_iff_lt_mul hd0,mul_assoc,Nat.div_mul_cancel (hm m h).2.1]
        exact (hm m h).2.2

theorem clock_fiber_total (hn : 256 ≤ n) (hc : 1 ≤ c) (hj : p ≤ genPrimeAt (n+1)^j) (b : ℕ) :
    (∑ m ∈ clockBorder n c p, |clockColumn m b|) ≤
      (clockFibers n c p b).card * (32/15*(j:ℚ)) := by
  have hm : ∀ m ∈ clockBorder n c p, m.gcd b ∈ clockFibers n c p b :=
    fun _ h => mem_image_of_mem (fun m => m.gcd b) h
  rw [← sum_fiberwise_of_maps_to hm (fun m => |clockColumn m b|)]
  exact (sum_le_sum (fun _ h => clock_fiber_cap hn hc hj h)).trans_eq (by simp)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
