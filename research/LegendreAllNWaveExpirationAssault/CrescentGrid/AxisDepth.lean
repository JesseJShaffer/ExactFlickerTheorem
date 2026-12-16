import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N x y p : ℕ}

/-- Height through the cube-root mark, including all repetitions. -/
def axisDepth (N x : ℕ) := bigOmega (shellBank N x)
def axisSign (N x : ℕ) : ℤ := 1 - (axisDepth N x : ℤ)

theorem zero_height_of_miss (hx : 1 ≤ x) (hp : p.Prime) (h : ¬p ∣ x) :
    eDepthExec x p = 0 := by
  exact Nat.eq_zero_of_not_pos fun h1 => h ((pow_one p).symm ▸
    ((Nat.pow_dvd_pow p (show 1 ≤ eDepthExec x p from h1)).trans
      (eDepthExec_spec hx hp.two_le).1) : p ∣ x)

theorem axis_depth_linear (N : ℕ) (hx : 1 ≤ x) :
    axisDepth N x = ∑ p ∈ gapPrimes 0 (gridRoot N), eDepthExec x p := by
  have hd : shellBank N x ∣ x := bank_dvd (gridRoot N) hx
  have hD := Nat.pos_of_dvd_of_pos hd hx
  have hv : 1 ≤ x / shellBank N x := Nat.div_pos (Nat.le_of_dvd hx hd) hD
  have hc := above_bank_iff.mp (bank_residual_clear (gridRoot N) hx)
  unfold axisDepth bigOmega
  refine (sum_subset (s₂ := gapPrimes 0 (gridRoot N)) ?_ ?_).trans ?_
  · intro p hp
    obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff hD).mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,((bank_support (z:=gridRoot N) hx pp).mp dp).2⟩,pp⟩
  · intro p hp h
    have pp := (mem_filter.mp hp).2
    exact zero_height_of_miss hD pp fun dv => h ((mem_primeDivisorSupport_iff hD).mpr ⟨pp,dv⟩)
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi,pp⟩ := mem_filter.mp hp
  have hn : ¬p ∣ x / shellBank N x := fun h => (mem_Ioc.mp hi).2.not_gt (hc p pp h)
  have he := eDepthExec_mul hD hv pp
  rw [Nat.mul_div_cancel' hd,zero_height_of_miss hv pp hn,add_zero] at he
  exact he.symm

theorem axis_depth_mul (N : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    axisDepth N (x*y) = axisDepth N x + axisDepth N y := by
  rw [axis_depth_linear N (Nat.mul_pos hx hy),axis_depth_linear N hx,
    axis_depth_linear N hy,←sum_add_distrib]
  exact sum_congr rfl fun _ hp => eDepthExec_mul hx hy (mem_filter.mp hp).2

theorem depth_zero_iff_unit (hx : 1 ≤ x) : bigOmega x = 0 ↔ x = 1 := by
  constructor
  · intro he
    exact hx.eq_or_lt.elim Eq.symm fun hl =>
      False.elim ((Nat.ne_of_gt ((clock_nonunit hl).trans (clock_bounds hx))) he)
  rintro rfl
  have h : primeDivisorSupport 1 = ∅ := by
    ext p
    rw [mem_primeDivisorSupport_iff le_rfl]
    simp only [notMem_empty,iff_false]
    exact fun ⟨pp,hd⟩ => pp.ne_one (Nat.eq_one_of_dvd_one hd)
  simp [bigOmega,h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
