import ReciprocalCuts
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreBilateralRead.BilateralBalance
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x : ℕ}

/-- A hit above a lone lower source has a second upper coordinate, possibly equal. -/
theorem singleton_mirror (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hs : 0 < singletonCost N N x) :
    let p := shellBank N x
    p.Prime ∧ b < p ∧ p ≤ gridRoot N ∧
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ gridRoot N < q ∧ gridRoot N < r ∧
        q ≤ N ∧ r ≤ N ∧ N < p*q ∧ p*(q*r) = x ∧
        clippedOuter N N x = {q,r} ∧ singletonCost N N x = ({q,r} : Finset ℕ).card := by
  unfold singletonCost at hs
  split at hs
  case isFalse => exact (lt_irrefl 0 hs).elim
  rename_i ht
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hi).1
  let p := shellBank N x
  have pp : p.Prime := small_bank_prime hi hr hb ht.1 ht.2
  have hp : p ∣ x := bank_dvd _ hx1
  have hbp := above_bank_iff.mp hr p pp hp
  obtain ⟨q,hq⟩ := card_pos.mp hs
  obtain ⟨hz,hu,pq,dq⟩ := (clipped_outer_mem hi le_rfl).mp hq
  obtain ⟨r,he⟩ := outer_dvd_residue hi (mem_filter.mp hq).1
  change x/p = q*r at he
  have ha : p*(q*r) = x := he ▸ Nat.mul_div_cancel' hp
  have hd : q*(p*r) = x := (mul_left_comm ..).trans ha
  have hpq : N < p*q := (paired_cube_cut hb).trans_le (Nat.mul_le_mul hbp hz)
  have hr1 : 1 < r := by
    have hpr := (shell_reciprocal_iff hi hd).mp hu
    exact lt_of_not_ge fun hle =>
      hpr.not_ge ((Nat.mul_le_mul_left p hle).trans (by rw [mul_one]; exact ht.2.trans (grid_root_le N)))
  have hru := (shell_reciprocal_iff hi
    (show r*(p*q) = x by rw [mul_comm,mul_assoc,ha])).mpr hpq
  have hc : isZRough (gridRoot N) (q*r) := he ▸ bank_residual_clear (gridRoot N) hx1
  have hlt : q*r < (gridRoot N+1)^3 :=
    (Nat.le_of_dvd hx1 ((dvd_mul_left ..).trans (dvd_of_eq ha))).trans_lt
      ((mem_Ioc.mp hi).2.trans_lt (icbrtNat_spec _).2)
  have pr := (factor_forced pq.one_lt hr1 hlt hc).2
  have hzr := above_bank_iff.mp hc r pr (dvd_mul_left ..)
  have hrx : r ∣ x := (dvd_mul_left ..).trans ((dvd_mul_left ..).trans (dvd_of_eq ha))
  have hset : clippedOuter N N x = {q,r} := by
    ext a
    constructor
    · intro h
      have pa := ((clipped_outer_mem hi le_rfl).mp h).2.2.1
      have da : a ∣ x/p := outer_dvd_residue hi (mem_filter.mp h).1
      rw [he,pa.dvd_mul,Nat.prime_dvd_prime_iff_eq pa pq,Nat.prime_dvd_prime_iff_eq pa pr] at da
      simpa only [mem_insert,mem_singleton] using da
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hq
    exact (clipped_outer_mem hi le_rfl).mpr ⟨hzr,hru,pr,hrx⟩
  refine ⟨pp,hbp,ht.2,q,r,pq,pr,hz,hzr,hu,hru,hpq,ha,hset,?_⟩
  rw [singletonCost,ite_eq_left ht,hset]

theorem singleton_exception (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    singletonCost N N x = 0 ∨ singletonCost N N x = 2 ∨
    (singletonCost N N x = 1 ∧ shellBank N x ∈ gapPrimes b (gridRoot N) ∧
      ∃ q, N < shellBank N x*q ∧ shellBank N x*(q*q) = x) := by
  rcases Nat.eq_zero_or_pos (singletonCost N N x) with h|h
  · exact .inl h
  obtain ⟨pp,hp,hz,q,r,_,_,_,_,_,_,hu,he,_,hc⟩ := singleton_mirror hb hx h
  by_cases hqr : q = r
  · subst r
    exact .inr (.inr ⟨by simpa using hc, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hz⟩,pp⟩,q,hu,he⟩)
  exact .inr (.inl (hc.trans (card_pair hqr)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
