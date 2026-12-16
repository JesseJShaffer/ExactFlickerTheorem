import AxisCases
import AxisDepth
import Goldbach.Research.LegendreReciprocalBands.ReciprocalDepthRead
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b x : ℕ}

theorem fms_low_support (h2 : 2 ≤ b) (hc : N < (b+1)^3) (hx : x ∈ headRows N b) :
    placedDigits N x b (gridRoot N) = primeDivisorSupport (shellBank N x) := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have hd : 1 ≤ shellBank N x := Nat.pos_of_dvd_of_pos (bank_dvd (gridRoot N) h0) h0
  ext p
  rw [mem_primeDivisorSupport_iff hd]
  constructor
  · intro hp
    have pp := placed_below_cube hm hr hc le_rfl (by linarith) le_rfl hp
    obtain ⟨_,hu,dv⟩ := (placed_digit_iff hm).mp hp
    exact ⟨pp,(bank_support h0 pp).mpr ⟨dv,hu⟩⟩
  rintro ⟨pp,dp⟩
  obtain ⟨dv,hu⟩ := (bank_support h0 pp).mp dp
  exact (placed_digit_iff hm).mpr ⟨above_bank_iff.mp hr _ pp dv,hu,dv⟩

/-- The above-root quotient adds at most two sources, at most one at order four. -/
theorem fms_high_support (hc : N < (b+1)^3) (hx : x ∈ headRows N b) :
    let D := shellBank N x
    let u := x / D
    smallOmega D + smallOmega u = smallOmega x ∧
      bigOmega x = bigOmega D + bigOmega u ∧ bigOmega u < 3 ∧
      (bigOmega x = 4 → bigOmega u < 2) := by
  intro D u
  have hm := (mem_filter.mp hx).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have h0 := Nat.one_le_of_lt hl
  have hd : D ∣ x := bank_dvd (gridRoot N) h0
  have hD := Nat.pos_of_dvd_of_pos hd h0
  have hv : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd h0 hd) hD
  have he : D * u = x := Nat.mul_div_cancel' hd
  have hr : isZRough (gridRoot N) u := bank_residual_clear (gridRoot N) h0
  have hi : primeDivisorSupport D ∩ primeDivisorSupport u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    obtain ⟨pp,dp⟩ := (mem_primeDivisorSupport_iff hD).mp ha
    exact ((bank_support (z:=gridRoot N) h0 pp).mp dp).2.not_gt
      (above_bank_iff.mp hr _ pp ((mem_primeDivisorSupport_iff hv).mp hb).2)
  obtain ⟨hk,hw⟩ := clock_hyperbola hD hv
  rw [hi,card_empty,add_zero,he] at hw
  rw [he] at hk
  have ht := power_stretch_reverse_backfill_omega_lt hv hr
    (((Nat.div_le_self x D).trans hu).trans_lt (icbrtNat_spec _).2)
  refine ⟨hw,hk,ht,fun hm4 => power_stretch_reverse_backfill_omega_lt hv hr ?_⟩
  have ha : 2 ≤ bigOmega D := by linarith only [ht,hk,hm4]
  apply lt_of_not_ge
  intro h
  have hlo : (N+1)^2 ≤ x := calc
    _ ≤ ((b+1)*(gridRoot N+1))^2 := Nat.pow_le_pow_left (paired_cube_cut hc) _
    _ = (b+1)^2*(gridRoot N+1)^2 := mul_pow ..
    _ ≤ D*u := Nat.mul_le_mul (axis_large_bank hx ha) h
    _ = x := he
  nlinarith only [hlo,hu]

theorem fms_band_limits (h2 : 2 ≤ b) (hc : N < (b+1)^3) (hx : x ∈ headRows N b) :
    let c := (placedDigits N x b (gridRoot N)).card
    c ≤ smallOmega x ∧ (bigOmega x = 3 → 1 ≤ c) ∧
    (bigOmega x = 4 → smallOmega x ≤ c + 1) ∧
    (bigOmega x < 4 → c = smallOmega x → c ≤ 1) := by
  rw [fms_low_support h2 hc hx]
  obtain ⟨hw,hk,ht,h4⟩ := fms_high_support hc hx
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hi).1
  let D := shellBank N x
  have hd : D ∣ x := bank_dvd (gridRoot N) h0
  have hD := Nat.pos_of_dvd_of_pos hd h0
  have hv : 1 ≤ x/D := Nat.div_pos (Nat.le_of_dvd h0 hd) hD
  change smallOmega D + smallOmega (x/D) = smallOmega x at hw
  change bigOmega x = bigOmega D + bigOmega (x/D) at hk
  have hu := clock_bounds hv
  intro c
  have he : c = smallOmega D := rfl
  refine ⟨by linarith only [hw,he],?_,?_,?_⟩
  · intro h3
    have hn : D ≠ 1 := fun h => (by
      have := (depth_zero_iff_unit hD).mpr h
      linarith only [ht,hk,h3,this])
    exact clock_nonunit (lt_of_le_of_ne hD (Ne.symm hn))
  · intro h
    have h1 : bigOmega (x/D) < 2 := h4 h
    linarith only [hw,he,h1,hu]
  intro hm hs
  apply le_of_not_gt
  intro ht'
  have hv1 : x/D = 1 := hv.eq_or_lt.elim Eq.symm fun h =>
    False.elim (by linarith only [clock_nonunit h,hw,he,hs])
  have hf : D = x := by simpa only [hv1,mul_one] using Nat.mul_div_cancel' hd
  have ho := Nat.not_even_iff_odd.mp fun h : Even x =>
    h2.not_gt (above_bank_iff.mp hr _ Nat.prime_two (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp h)))
  have hl : 1 < (lowerBand (gridRoot N) x).card := by
    rw [←bank_rank_read hi (grid_root_le N)]
    exact ht'
  have ha : 4 ≤ bigOmega D := bank_full_needs_four hi ho (icbrtNat_spec _).1 hl hf
  exact hm.not_ge (hf ▸ ha)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
