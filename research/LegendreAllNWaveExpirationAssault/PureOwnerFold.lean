import StablePrimeRanks
import PowerTailPayment
import OwnerPairs
import CofactorRankWitness
import LowerFactorRank
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

open PrimePulseGenerator.FactorialPrimorialGeneratorSource


theorem pure_column_sqfree {N z : ℕ} {v : ℕ × ℕ} (hv : v ∈ pureOwners N z) :
    Squarefree (v.2+1) := by
  obtain ⟨ho,hl⟩ := mem_sdiff.mp hv
  obtain ⟨he,hc⟩ := mem_filter.mp ho
  have hu := (paid_pair_spec he).2.2.2.1
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hh := dvd_trans (dvd_mul_right p p) hd
  have h1 := Nat.le_of_dvd (Nat.succ_pos _) hh
  have h2 : z < p := lt_of_not_ge (fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    hh ((prime_dvd_primorialUpTo_iff hp).mpr h) hc)
  exact hl (mem_filter.mpr ⟨he,p,mem_Ioc.mpr ⟨h2,h1.trans hu⟩,hp,by simpa [pow_two] using hd⟩)

theorem pure_divisor_count {j : ℕ} (hj : 0 < j) (hs : Squarefree j) :
    j.divisors.card = 2^bigOmega j := by
  refine le_antisymm ?_ (pure_cofactor_subsets hj hs)
  have he := source_set_rank j.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [Nat.prod_primeFactors_of_squarefree hs] at he
  rw [he,←card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · exact fun _ h => mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors h) hj.ne')
  intro a ha b hb h
  have hv (d : ℕ) (hd : d ∈ j.divisors) :=
    Nat.prod_primeFactors_of_squarefree
      (Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hs)
  exact (hv a ha).symm.trans ((congrArg (fun S => ∏ p ∈ S,p) h).trans (hv b hb))

def shortFaces (v : ℕ × ℕ) := shortDivisors (v.2+1).sqrt (v.2+1)

theorem pure_short_faces {N z : ℕ} {v : ℕ × ℕ} (hv : v ∈ pureOwners N z) :
    4*(shortFaces v).card = 2^bigOmega (pairAddress v) := by
  have he := (mem_filter.mp (mem_sdiff.mp hv).1).1
  obtain ⟨_,hp,ht,_⟩ := paid_pair_spec he
  let j := v.2+1
  have hs := pure_column_sqfree hv
  have hh : j.sqrt*j.sqrt < j := by
    apply lt_of_le_of_ne (Nat.sqrt_le _)
    intro e
    have hu := Nat.isUnit_iff.mp (hs j.sqrt (dvd_of_eq e))
    change 2 ≤ j at ht
    rw [hu] at e
    linarith only [e,ht]
  have hu : j ≤ j.sqrt*j.sqrt+2*j.sqrt := by
    have h : j < (j.sqrt+1)*(j.sqrt+1) := Nat.lt_succ_sqrt j
    linarith only [h]
  have hf := short_card hh hu
  rw [pure_divisor_count (show 0 < j from Nat.succ_pos _) hs] at hf
  rw [pairAddress,bigOmega_mul_prime_gpf hp (Nat.succ_pos _),pow_succ,hf]
  change 4*(shortDivisors j.sqrt j).card = _
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
