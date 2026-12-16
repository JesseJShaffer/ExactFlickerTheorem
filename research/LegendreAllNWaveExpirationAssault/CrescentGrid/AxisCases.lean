import BundleDepth
import AxisDepth
import Goldbach.Research.LegendreBilateralRead.BilateralOuter
import Goldbach.Research.LegendreBilateralRead.BilateralReadout

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
variable {N b x : ℕ}

theorem axis_large_bank (hx : x ∈ headRows N b)
    {j : ℕ} (hk : j ≤ axisDepth N x) : (b+1)^j ≤ shellBank N x := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  have hd : shellBank N x ∣ x := bank_dvd (gridRoot N) h0
  have hr : isZRough b (shellBank N x) := fun p hp h => (mem_filter.mp hx).2 _ hp (h.trans hd)
  exact le_of_not_gt fun h => hk.not_gt (power_stretch_reverse_backfill_omega_lt
    (Nat.pos_of_dvd_of_pos hd h0) hr h)

theorem axis_unit_case (hx : x ∈ shellSet N) (hn : 1 ≤ N) (hk : axisDepth N x = 0) :
    (bankProductsAt N N x).card = 0 ∧
    (clippedOuter N N x).card + (if x.Prime then 1 else 0) = 1 := by
  have hv := (mem_Ioc.mp hx).1
  have h0 := Nat.one_le_of_lt hv
  have hd := Nat.pos_of_dvd_of_pos (bank_dvd (gridRoot N) h0) h0
  have he : shellBank N x = 1 := (depth_zero_iff_unit hd).mp hk
  have hu := unit_cut_balance hx le_rfl he
  have hh : isZRough N x ↔ x.Prime := by
    refine ⟨fun hr => by_contra fun hp => ?_,fun hp => prime_clears_cut hx hp le_rfl⟩
    have ht := above_head (hn.trans_lt ((Nat.le_mul_self N).trans_lt hv)) hr
    have hs := (Nat.pow_le_pow_left ht 2).trans (Nat.minFac_sq_le_self h0 hp)
    nlinarith only [hs,(mem_Ioc.mp hx).2]
  refine ⟨card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun d h => ?_),by simpa only [hh] using hu⟩
  obtain ⟨hi,hv⟩ := mem_filter.mp h
  rw [he] at hv
  have hz : 1 ≤ gridRoot N := by
    apply Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge.le_icbrtNat_of_cube_le
    nlinarith
  exact (hz.trans_lt (mem_Ioc.mp hi).1).ne (Nat.eq_one_of_dvd_one hv).symm

theorem axis_two_case (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (hk : axisDepth N x = 2) :
    (clippedOuter N N x).card + (bankProductsAt N N x).card = 1 := by
  have hm := (mem_filter.mp hx).1
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have hD : gridRoot N < shellBank N x := (cube_separation hb).trans_le (axis_large_bank hx hk.ge)
  have hu : shellBank N x < x := by
    obtain ⟨p,q,pp,pq,_,he⟩ := (bigOmega_two_factor_unique (hz.trans_lt hD)).mp hk
    have hp := ((bank_support (z:=gridRoot N) h0 pp).mp
      (show p ∣ shellBank N x by rw [he]; exact dvd_mul_right ..)).2
    have hq := ((bank_support (z:=gridRoot N) h0 pq).mp
      (show q ∣ shellBank N x by rw [he]; exact dvd_mul_left ..)).2
    rw [he]
    exact (Nat.mul_le_mul (hp.trans (grid_root_le _)) (hq.trans (grid_root_le _))).trans_lt
      (mem_Ioc.mp hm).1
  rw [large_bank_clip hm hD,residualInClip]
  rcases le_or_gt (shellBank N x) N with hd|hd
  · rw [ite_eq_right (fun h => hd.not_gt h.1),zero_add]
    have hc := bundle_pascal_cap hb hz hx
    rw [hk,Nat.choose_self] at hc
    exact le_antisymm hc (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hD,hd⟩,dvd_refl _⟩⟩)
  have hne : x / shellBank N x ≤ N := by
    have he : shellBank N x * (x / shellBank N x) = x := Nat.mul_div_cancel' (bank_dvd _ h0)
    exact le_of_not_gt fun h =>
      (by nlinarith only [(mem_Ioc.mp hm).2] : x < (N+1)*(N+1)).not_ge
        ((Nat.mul_le_mul hd h).trans he.le)
  rw [ite_eq_left ⟨hd,hu.ne,hne⟩,add_eq_left,card_eq_zero]
  refine eq_empty_iff_forall_notMem.mpr fun d hd' => ?_
  obtain ⟨hk',_,_,hdn⟩ := bank_product_depth hb hz hx hd'
  obtain ⟨t,ht⟩ := (mem_filter.mp hd').2
  have hv := Nat.pos_of_dvd_of_pos (bank_dvd (gridRoot N) h0) h0
  change 0 < shellBank N x at hv
  rw [ht] at hv
  have ha := (clock_hyperbola (Nat.pos_of_mul_pos_right hv) (Nat.pos_of_mul_pos_left hv)).1
  unfold axisDepth at hk
  rw [ht,ha,hk'] at hk
  have ht1 := (depth_zero_iff_unit (Nat.pos_of_mul_pos_left hv)).mp (by linarith only [hk])
  rw [ht1,mul_one] at ht
  exact hd.not_ge (ht.le.trans hdn)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
