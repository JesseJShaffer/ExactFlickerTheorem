import CrossingBalance
import CubeTick
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N p u a b : ℕ}

/-- The reciprocal side has one or two prime factors. Both factors in the
second case lie on the short side of the physical square. -/
theorem cofactor_two_arms (hn : 4 ≤ N) (hs : N.sqrt < p) (hz : p ≤ gridRoot N)
    (hx : p*u ∈ headRows N N.sqrt) (hc : ¬u.Prime) :
    ∃ a b, u = a*b ∧ a.Prime ∧ b.Prime ∧ a ≤ N ∧ b ≤ N ∧ a ≤ b := by
  obtain ⟨ht,hr⟩ := mem_filter.mp hx
  have hu := (reciprocal_shell_cut ht).mp (hz.trans (grid_root_le N))
  have ha := Nat.minFac_prime (by linarith : u ≠ 1)
  have hv := Nat.minFac_sq_le_self (by linarith : 0 < u) hc
  obtain ⟨b,hb⟩ := Nat.minFac_dvd u
  have hab : u.minFac ≤ b := by
    rw [sq] at hv
    exact Nat.le_of_mul_le_mul_left (hv.trans hb.le) ha.pos
  have hd : u.minFac ∣ p*u := dvd_mul_of_dvd_right (Nat.minFac_dvd u) p
  have h0 := above_bank_iff.mp hr _ ha hd
  have h1 : N+1 ≤ p*u.minFac := (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul hs h0)
  have ht' : p*u.minFac*b ∈ shellSet N := by rwa [mul_assoc,←hb]
  have h2 : b ≤ N := (reciprocal_shell_cut (d:=b) (u:=p*u.minFac)
    (by rwa [mul_comm])).mpr h1
  exact ⟨_,_,hb,ha,cleared_digit_prime hx (dvd_mul_of_dvd_right ⟨_,hb.trans
    (mul_comm ..)⟩ _) (ha.one_lt.trans_le hab) h2,hab.trans h2,h2,hab⟩

theorem three_below_grid (hn : 16 ≤ N) (hp : p ≤ gridRoot N)
    (ha : a ≤ gridRoot N) (hb : b ≤ gridRoot N)
    (hx : p*(a*b) ∈ shellSet N) : p = gridRoot N ∧ a = p ∧ b = p := by
  let z := gridRoot N
  have hz : z^3 ∈ shellSet N := mem_Ioc.mpr
    ⟨(mem_Ioc.mp hx).1.trans_le ((Nat.mul_le_mul hp (Nat.mul_le_mul ha hb)).trans_eq
      (by change z*(z*z) = z^3; ring)),(icbrtNat_spec _).1⟩
  have hz5 : 5 ≤ z := by
    by_contra! h
    have h4 := Nat.pow_le_pow_left (show z ≤ 4 by linarith) 3
    nlinarith only [h4, (mem_Ioc.mp hz).1, Nat.mul_le_mul hn hn]
  have hw := (cube_tick_bounds hz5 hz).1
  have hh {d e f : ℕ} (he : e ≤ z) (hf : f ≤ z) (heq : p*(a*b)=d*(e*f)) : z ≤ d := by
    by_contra! h
    have hu := Nat.mul_le_mul (show d+1 ≤ z from h) (Nat.le_refl (z*z))
    have hl := Nat.mul_le_mul_left d (Nat.mul_le_mul he hf)
    nlinarith only [hl,hu,hw,heq,(mem_Ioc.mp hz).2,(mem_Ioc.mp hx).1]
  have h := le_antisymm hp (hh ha hb rfl)
  exact ⟨h,(le_antisymm ha (hh hp hb (mul_left_comm ..))).trans h.symm,
    (le_antisymm hb (hh hp ha (by ring))).trans h.symm⟩

theorem cofactor_upper_digits (hn : 4 ≤ N) (hp : p ≤ gridRoot N)
    (ha : a.Prime) (hb : b.Prime) (ha' : a ≤ N) (hb' : b ≤ N)
    (hx : p*(a*b) ∈ headRows N N.sqrt) :
    placedDigits N (p*(a*b)) (gridRoot N) N = ({a,b} : Finset ℕ).filter (gridRoot N < ·) := by
  ext d
  rw [placed_digit_iff (mem_filter.mp hx).1,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ht,hn',hd⟩
    have h1 : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
    have h2 : N.sqrt ≤ gridRoot N := outer_cut_ge N
    have dp := cleared_digit_prime hx hd (by linarith) hn'
    have dm := (dp.dvd_mul.mp hd).resolve_left fun hh =>
      (hp.trans_lt ht).not_ge (Nat.le_of_dvd (by
        have he := (mem_Ioc.mp (mem_filter.mp hx).1).1
        exact Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt he)) hh)
    exact ⟨(dp.dvd_mul.mp dm).imp (Nat.prime_dvd_prime_iff_eq dp ha).mp
      (Nat.prime_dvd_prime_iff_eq dp hb).mp,ht⟩
  · rintro ⟨h,ht⟩
    rcases h with h|h <;> subst d
    · exact ⟨ht,ha',dvd_mul_of_dvd_right (dvd_mul_right ..) _⟩
    exact ⟨ht,hb',dvd_mul_of_dvd_right (dvd_mul_left ..) _⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
