import PowerPhase
import PowerSubsets
import PowerBands
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x p : ℕ}

theorem source_power_gt (hx : x ∈ headRows N b) (hp : p ∈ primeDivisorSupport x) :
    b < sourcePower x p := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hi).1
  obtain ⟨pp,hv⟩ := (mem_primeDivisorSupport_iff h0).mp hp
  obtain ⟨ha,hd⟩ := source_power_born h0 hp
  exact (above_bank_iff.mp hr _ pp hv).trans_le (Nat.le_of_dvd (Nat.zero_lt_of_lt ha) hd)

theorem whole_power_split (N x : ℕ) :
    (lowPowers N x).card + (highPowers N x).card = smallOmega x :=
  by
    have hs : lowPowers N x ⊆ primeDivisorSupport x := filter_subset ..
    rw [highPowers,card_sdiff_of_subset hs,Nat.add_sub_of_le (card_le_card hs)]
    rfl

theorem stem_product_limit (hx : x ∈ headRows N b) :
    (b+1)^(lowPowers N x).card * (gridRoot N+1)^(highPowers N x).card ≤ x := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  have he := (source_product_split h0 (show lowPowers N x ⊆ primeDivisorSupport x
    from filter_subset ..)).1
  refine (Nat.mul_le_mul ?_ ?_).trans he.le
  · rw [←prod_const]
    exact prod_le_prod fun _ hp => source_power_gt hx (mem_filter.mp hp).1
  · rw [←prod_const]
    exact prod_le_prod fun _ hp => lt_of_not_ge fun h =>
      (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)

/-- A strict integer simplex bound for arbitrary complete power blocks. -/
theorem power_slope_wall {j : ℕ} (hj : 0 < j) (ht : N*N+2*N < (b+1)^j)
    (hx : x ∈ headRows N b) :
    3*(lowPowers N x).card + j*(highPowers N x).card < 3*j := by
  let U := N*N+2*N
  let h := (lowPowers N x).card
  let a := (highPowers N x).card
  have hz : U+1 ≤ (gridRoot N+1)^3 := (icbrtNat_spec U).2
  have hu : x ≤ U := (mem_Ioc.mp (mem_filter.mp hx).1).2
  apply lt_of_not_ge
  intro he
  have hle : (U+1)^(3*j) ≤ U^(3*j) := calc
    _ ≤ (U+1)^(3*h + j*a) := Nat.pow_le_pow_right (Nat.succ_pos _) he
    _ = ((U+1)^h)^3 * ((U+1)^a)^j := by rw [pow_add, mul_comm 3 h,mul_comm j a,pow_mul,pow_mul]
    _ ≤ (((b+1)^j)^h)^3 * (((gridRoot N+1)^3)^a)^j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left ht h) 3)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hz a) j)
    _ = ((b+1)^h*(gridRoot N+1)^a)^(3*j) := by rw [mul_pow]; simp only [←pow_mul]; ring
    _ ≤ U^(3*j) := Nat.pow_le_pow_left ((stem_product_limit hx).trans hu) _
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self U) (by positivity : 3*j ≠ 0)).not_ge hle

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
