import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreFirstOwner.OwnerRung
import Goldbach.Research.LegendreKorialRows.KorialStep
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open LimitsAndBounds.LPFownershipRules PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar

theorem live_odd (hb : 2 ≤ b) (hx : x ∈ bundleRows N b) : Odd x :=
  Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => (above_bank_iff.mp (mem_filter.mp hx).2 2 Nat.prime_two hd).not_ge hb))

theorem live_gap (hb : 2 ≤ b) (hx : x ∈ bundleRows N b)
    (hy : y ∈ bundleRows N b) (hlt : x<y) :
    2*x.gcd y ∣ y-x ∧ y-x < 2*N := by
  have hi := (mem_Ioc.mp (mem_filter.mp hx).1).1
  have hu := (mem_Ioc.mp (mem_filter.mp hy).1).2
  have h2 := Nat.coprime_two_left.mpr (live_odd hb hx)
  have ht : 2 ∣ y-x := by
    obtain ⟨s,hs⟩ := live_odd hb hx
    obtain ⟨t,ht⟩ := live_odd hb hy
    refine ⟨t-s,?_⟩
    have h : s ≤ t := by linarith
    rw [Nat.mul_sub]
    exact Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (Nat.mul_le_mul_left 2 h)])
  exact ⟨(h2.of_dvd_right (Nat.gcd_dvd_left x y)).mul_dvd_of_dvd_of_dvd ht
    (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)),
    by linarith [Nat.sub_add_cancel hlt.le]⟩

theorem live_return (hb : 2 ≤ b) (hn : N < (b+1)^3) (hp : p ∈ gapPrimes b N)
    (hx : x ∈ liveFiber N b p) (hy : y ∈ liveFiber N b p) (hlt : x<y) :
    let g := (lpfCofactor x).gcd (lpfCofactor y)
    x.gcd y = p*g ∧ 2*(p*g) ∣ y-x ∧ p*g<N ∧
      (g=1 ∨ (g.Prime ∧ p ≤ g)) := by
  intro g
  obtain ⟨hu,he,hx'⟩ := live_fiber_owner hp hx
  obtain ⟨hv,_,hy'⟩ := live_fiber_owner hp hy
  have hg : x.gcd y=p*g := congrArg₂ Nat.gcd hx' hy' |>.trans (Nat.gcd_mul_left ..)
  obtain ⟨hd,hl⟩ := live_gap hb hu hv hlt
  rw [hg] at hd
  have hs := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  have hh : p*g<N := by linarith
  refine ⟨hg,hd,hh,?_⟩
  by_cases h : g=1
  · exact Or.inl h
  have hg0 : 0<g := Nat.pos_of_mul_pos_left (show 0<p*g from hg ▸
    Nat.gcd_pos_of_pos_left y (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hu).1).1))
  have hdg : g ∣ x := dvd_trans (dvd_mul_left g p) (hg ▸ Nat.gcd_dvd_left x y)
  have hm : p ≤ g.minFac := he ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le
    (dvd_trans (Nat.minFac_dvd g) hdg)
  refine Or.inr ⟨?_,hm.trans (Nat.minFac_le (by linarith))⟩
  by_contra hnp

  have h1 : (b+1)^3 ≤ p^3 := Nat.pow_le_pow_left (mem_Ioc.mp (mem_filter.mp hp).1).1 _
  rw [show p^3=p*p^2 by ring] at h1
  exact hn.not_ge (h1.trans ((Nat.mul_le_mul_left p ((Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self hg0 hnp))).trans hh.le))

theorem live_support_limit (hn : N < (b+1)^3) (hx : x ∈ bundleRows N b) :
    ((gapPrimes b N).filter (· ∣ x)).card ≤ 5 := by
  let S := (gapPrimes b N).filter (· ∣ x)
  have ht (p) (h : p ∈ S) := mem_filter.mp (mem_filter.mp h).1
  have hd : rayProduct S ∣ x :=
    (ray_dvd_iff fun p h => (ht p h).2).mpr fun _ h => (mem_filter.mp h).2
  have hl : (b+1)^S.card ≤ rayProduct S :=
    (prod_const (s:=S) (b+1)).symm.trans_le (prod_le_prod fun p h => (mem_Ioc.mp (ht p h).1).1)
  by_contra! hg
  exact (bundle_ceiling hn hx).not_ge
    (((Nat.pow_le_pow_right (Nat.succ_pos b) hg).trans hl).trans
      (Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1) hd))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
