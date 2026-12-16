import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor
variable {N b x p q : ℕ}

def digitSet (N b x : ℕ) := (gapPrimes b N).filter (· ∣ x)

def shortEdges (N b x : ℕ) :=
  (digitSet N b x ×ˢ digitSet N b x).filter fun c => c.1 < c.2 ∧ c.1*c.2 ≤ N

def keptShort (N b x : ℕ) := (shortEdges N b x).filter fun c =>
  c.1 = x.minFac ∨ (omegaQuarterTurnRotor (bigOmega x)).im ≠ 1

def shortImage (x : ℕ) (c : ℕ × ℕ) : ℕ :=
  if c.1 = x.minFac then c.2 else x/(x.minFac*(c.1*c.2))

theorem digit_read (hp : p ∈ digitSet N b x) :
    p.Prime ∧ b < p ∧ p ≤ N ∧ p ∣ x ∧ x.minFac ≤ p := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hi,pp⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨pp,hl,hu,hd,Nat.minFac_le_of_dvd pp.two_le hd⟩

theorem owner_digit (hx : x ∈ headRows N b) (hp : p ∈ digitSet N b x) :
    x.minFac ∈ digitSet N b x := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have ha := Nat.minFac_prime (by linarith only [(shell_bounds hm).1] : x ≠ 1)
  have hv := Nat.minFac_dvd x
  obtain ⟨_,_,hu,_,ht⟩ := digit_read hp
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨above_bank_iff.mp hr _ ha hv,ht.trans hu⟩,ha⟩,hv⟩

theorem nonowner_quotient (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ shortEdges N b x) (hn : p ≠ x.minFac) :
    let a := x.minFac
    let v := x/(a*(p*q))
    a*(p*q)*v = x ∧ q < v ∧ v ≤ N ∧ N < a*v := by
  obtain ⟨hm,hpq,hshort⟩ := mem_filter.mp hc
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  obtain ⟨pp,hbp,_,dp,hap⟩ := digit_read hp
  obtain ⟨pq,hbq,_,dq,_⟩ := digit_read hq
  obtain ⟨pa,hba,_,da,_⟩ := digit_read (owner_digit hx hp)
  change p < q at hpq
  change p*q ≤ N at hshort
  let a := x.minFac
  let v := x/(a*(p*q))
  have c := (Nat.coprime_primes pa pp).mpr hn.symm
  have e := (Nat.coprime_primes pa pq).mpr (hap.trans_lt hpq).ne
  have d := (Nat.coprime_primes pp pq).mpr hpq.ne
  have he : a*(p*q)*v = x :=
    Nat.mul_div_cancel' ((c.mul_right e).mul_dvd_of_dvd_of_dvd da
      (d.mul_dvd_of_dvd_of_dvd dp dq))
  have hg : N < a*(p*q) :=
    hb.trans_le (by rw [pow_succ',sq]; exact Nat.mul_le_mul hba (Nat.mul_le_mul hbp hbq))
  have hv : v ≤ N := le_of_not_gt fun h =>
    hg.not_ge ((reciprocal_shell_cut (he.symm ▸ (mem_filter.mp hx).1)).mpr h)
  have hs : N < a*v :=
    (reciprocal_shell_cut (d:=p*q) (u:=a*v) (by
      rw [show p*q*(a*v) = x by rw [←he]; ring]
      exact (mem_filter.mp hx).1)).mp hshort
  exact ⟨he,lt_of_not_ge fun h => hs.not_ge ((Nat.mul_le_mul hap h).trans hshort),hv,hs⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
