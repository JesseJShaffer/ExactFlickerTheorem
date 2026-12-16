import KorialStep
import KorialChart
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
variable {b x N j : ℕ} {S : Finset ℕ}

theorem bundle_ceiling (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b) :
    x < (b+1)^6 := by
  rw [show 6=3*2 by rfl,pow_mul]
  exact (show x < (N+1)^2 by nlinarith only [(mem_Ioc.mp (mem_filter.mp hx).1).2]).trans_le
    (Nat.pow_le_pow_left hn 2)

theorem bundle_lower (hh : S ⊆ bundleBank N b x) :
    (b+1)^S.card ≤ rayProduct S :=
  (prod_const (s:=S) (b+1)).symm.trans_le (prod_le_prod fun _ h => (bundle_prime (hh h)).1)

theorem bundle_depth (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b) :
    (bundleStrikes N b x).card ≤ 5 := by
  have h : bundleStrikes N b x ⊆ bundleBank N b x := filter_subset ..
  have hd : rayProduct (bundleStrikes N b x) ∣ x :=
    (ray_dvd_iff fun _ hh => (bundle_prime (h hh)).2.2).mpr fun _ hh => (mem_filter.mp hh).2
  by_contra! hg
  exact (bundle_ceiling hn hx).not_ge
    (((Nat.pow_le_pow_right (Nat.succ_pos b) hg).trans (bundle_lower h)).trans
      (Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1) hd))

theorem bundle_tail_bound (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b)
    (hj : j ≤ 6) (hh : S ∈ rayHits (bundleBank N b x) j x) :
    let u := x/rayProduct S
    isZRough b u ∧ 0 < u ∧ u < (b+1)^(6-j) := by
  obtain ⟨hs,hd⟩ := mem_filter.mp hh
  obtain ⟨hm,hc⟩ := mem_powersetCard.mp hs
  have he := Nat.mul_div_cancel' hd
  have hu := (mem_filter.mp hx).2
  have hl := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  rw [←he] at hu hl
  refine ⟨(bilateral_read.mp hu).2,Nat.pos_of_mul_pos_left hl,?_⟩
  by_contra h
  have hlow := bundle_lower hm
  rw [hc] at hlow
  have hge := Nat.mul_le_mul hlow (le_of_not_gt h)
  rw [←pow_add,Nat.add_sub_of_le hj,he] at hge
  exact (bundle_ceiling hn hx).not_ge hge

/-- At degree four the single possible address is the ray itself, or
one more prime times the ray. The extra prime can be in the bundle. -/
theorem fourth_ray_terminal (hb : 1 ≤ b) (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b)
    (hh : S ∈ rayHits (bundleBank N b x) 4 x) :
    x = rayProduct S ∨ (x/rayProduct S).Prime := by
  obtain ⟨hr,h0,hbnd⟩ := bundle_tail_bound hn hx (by norm_num) hh
  rcases (show 1 ≤ x/rayProduct S from h0).eq_or_lt with he|he
  · left
    have h := Nat.mul_div_cancel' (mem_filter.mp hh).2
    rwa [←he,mul_one,eq_comm] at h
  right
  have hsmall := (above_head he hr).trans_le (Nat.minFac_le (by linarith))
  refine (square_cutoff hb (x:=x/rayProduct S) ?_).1
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by simpa using hsmall,hbnd⟩,hr⟩

theorem fifth_ray_terminal (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b)
    (hh : S ∈ rayHits (bundleBank N b x) 5 x) :
    x = rayProduct S := by
  obtain ⟨hr,h0,hbnd⟩ := bundle_tail_bound hn hx (by norm_num) hh
  rcases (show 1 ≤ x/rayProduct S from h0).eq_or_lt with he|he
  · have h := Nat.mul_div_cancel' (mem_filter.mp hh).2
    rwa [←he,mul_one,eq_comm] at h
  have hsmall := (above_head he hr).trans_le (Nat.minFac_le (by linarith))
  exact False.elim (hbnd.not_ge (by simpa using hsmall))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
