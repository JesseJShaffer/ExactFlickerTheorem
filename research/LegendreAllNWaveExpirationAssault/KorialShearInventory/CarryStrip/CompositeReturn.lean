import StripCore
import StripOrbit
import MixedShearCells
import MateOrder
import ReciprocalCarry
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N M b p q : ℕ}

theorem grid_below_head_square (hb : N < (b+1)^3) : gridRoot N < (b+1)^2 := by
  have h : N*N+2*N < ((b+1)^2)^3 := by
    rw [←pow_mul,show 2*3=3*2 by rfl,pow_mul]
    exact (show N*N+2*N < (N+1)^2 by nlinarith).trans_le (Nat.pow_le_pow_left hb 2)
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp
    (((icbrtNat_spec (N*N+2*N)).1.trans_lt h) : gridRoot N ^ 3 < _)

/-- Every composite return has a zero in the full signature above z, with all
    multiplicities in the lower bank. Reversing p times that digit recovers q. -/
theorem strip_composite_return (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hm : 2 ≤ M)
    (hp : p ∈ stripKeys b (gridRoot N) M) (hq : q ∈ shearRow N b p)
    (hc : ¬(shearMate N p q).Prime) :
    let a := shearMate N p q
    (b+1)^2 ≤ a ∧ a ∈ bankProductsAt N N (p*q*a) ∧
    (N*N+2*N)/(p*a) = q := by
  intro a
  have hp' := strip_subset (le_trans (by norm_num) hm) _ _ hp
  obtain ⟨hx,_,ha,hu,hd,_⟩ := mate_cell h2 hb hp' hq
  have hs : 1 < a := by
    apply lt_of_not_ge
    intro he
    have hl := (mem_Ioc.mp (mem_filter.mp hp').1).2.trans (grid_root_le N)
    exact hd.not_ge ((Nat.mul_le_mul hl he).trans_eq (mul_one N))
  obtain ⟨hh,_,hr⟩ := shear_clip h2 hx
  have dv : a ∣ p*q*a := dvd_mul_left ..
  have hm' := above_bank_iff.mp hr a.minFac (Nat.minFac_prime hs.ne') ((Nat.minFac_dvd _).trans dv)
  have ha' : (b+1)^2 ≤ a := (Nat.pow_le_pow_left hm' 2).trans (Nat.minFac_sq_le_self ha hc)
  have hz := (grid_below_head_square hb).trans_le ha'
  exact ⟨ha',mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hu⟩,
    short_composite_absorbed hh hr hb dv hu hc⟩,(strip_mate h2 hb hm hp hq).2.2.2 hz⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
