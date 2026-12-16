import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.ScreenedRotorFold
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
import ExactSpecies.NativeOmegaV4_QuarterTurnRotor

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.ScreenedRotorFold
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor
variable {N b x p q : ℕ}

/-- The reciprocal digit is between the large member of the short pair and N.
    Three removed primes leave multiplicity one or two, on either side of the turn. -/
theorem short_rotor_reflection (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ shortEdges N b x) (hn : p ≠ x.minFac) :
    let v := x/(x.minFac*(p*q))
    (omegaQuarterTurnRotor (bigOmega x)).im ≠ 1 ↔ v.Prime := by
  let a := x.minFac
  let v := x/(a*(p*q))
  obtain ⟨he,hqv,_,_⟩ := nonowner_quotient hb hx hc hn
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hc).1
  have pp := (digit_read hp).1
  have pq := (digit_read hq).1
  have pa := (digit_read (owner_digit hx hp)).1
  have hv : 2 ≤ v := pq.two_le.trans hqv.le
  have hv0 : 1 ≤ v := Nat.one_lt_two.le.trans hv
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have ht : x < (b+1)^6 := by
    rw [show 6 = 3*2 by norm_num,pow_mul]
    exact lt_of_lt_of_le (show x < (N+1)^2 by nlinarith only [hu])
      (Nat.pow_le_pow_left hb 2)
  have bound := power_stretch_reverse_backfill_omega_lt (Nat.one_le_of_lt hl) hr ht
  have hk : bigOmega x = 3 + bigOmega v := by
    calc
      bigOmega x = bigOmega (a*(p*q)*v) := congrArg _ he.symm
      _ = 3 + bigOmega v := by
        rw [(clock_hyperbola (Nat.mul_pos pa.pos (Nat.mul_pos pp.pos pq.pos)) hv0).1,
          (clock_hyperbola pa.pos (Nat.mul_pos pp.pos pq.pos)).1,
          (clock_hyperbola pp.pos pq.pos).1,
          bigOmega_prime_eq_one pa,bigOmega_prime_eq_one pp,bigOmega_prime_eq_one pq]
  have he' := (clock_nonunit hv).trans (clock_bounds hv0)
  dsimp only
  rw [Ne,rotor_im_one_iff]
  constructor
  · intro h
    apply bigOmega_eq_one_imp_prime hv
    by_contra h'
    have h5 : bigOmega x = 5 := by
      have ht' := lt_of_le_of_ne he' (Ne.symm h')
      linarith
    exact h (by rw [h5])
  · intro hp'
    rw [hk,bigOmega_prime_eq_one hp']
    norm_num

theorem short_partner_test (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ shortEdges N b x) (hn : p ≠ x.minFac) :
    (p,q) ∈ keptShort N b x ↔
      isZRough N.sqrt (x/(x.minFac*(p*q))) := by
  let v := x/(x.minFac*(p*q))
  have h : (p,q) ∈ keptShort N b x ↔ v.Prime := by
    simp only [keptShort,mem_filter,hc,true_and,or_iff_right hn]
    exact short_rotor_reflection hb hx hc hn
  rw [h]
  obtain ⟨_,hv,hu,hm⟩ := nonowner_quotient hb hx hc hn
  have hp := (digit_read (mem_product.mp (mem_filter.mp hc).1).2).1
  have h2 : 1 < v := hp.one_lt.trans hv
  have ht := (digit_read (mem_product.mp (mem_filter.mp hc).1).2).2.2.2.2.trans hv.le
  have hs : N.sqrt < v := lt_of_not_ge fun h =>
    hm.not_ge ((Nat.mul_le_mul_right v ht).trans (Nat.le_sqrt.mp h))
  constructor
  · intro hv'
    exact above_bank_iff.mpr fun r hpr hd =>
      (Nat.prime_dvd_prime_iff_eq hpr hv').mp hd ▸ hs
  · intro hr
    by_contra hn'
    have hh := (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h2) hn').trans hu
    exact (above_head h2 hr).not_ge (Nat.le_sqrt.mpr (by simpa only [sq] using hh))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
