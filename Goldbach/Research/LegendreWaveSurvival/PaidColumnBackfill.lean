import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.FLogCurves.StageRulers
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import ExactSpecies.RSC_canonicalDefinitions
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PowerBitmapAndBackfillClock FLogPLogGLogCurves CubicRSCTrapezoidGrammar
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion ExactSpecies.RSC_canonicalDefinitions
open Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

theorem cofactor_head_clear {j n : ℕ} (hc : j.Coprime (genPrimorial n)) :
    isZRough (genPrimeAt (n+1)-1) j := by
  apply above_bank_iff.mpr
  intro p hp hd
  have hh := genPrimeAt_and_genPrimorial_spec n
  have hl : genPrimeAt n < p := lt_of_not_ge fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd ((hh.2.2.2.1 p hp).mpr h) hc
  have hv : genPrimeAt (n+1) ≤ p := le_of_not_gt fun h => hh.2.2.2.2.2 p hl h hp
  exact (Nat.sub_lt (genPrimeAt_and_genPrimorial_spec (n+1)).2.1.pos
    (by norm_num : 0 < 1)).trans_le hv

theorem earlier_rank_cut {N p j n k : ℕ} (hp : p.Prime) (hj : 2 ≤ j)
    (hl : j ≤ N) (hc : j.Coprime (genPrimorial n))
    (hk : N < genPrimeAt (n+1)^k) : bigOmega (p*j) ≤ k := by
  rw [bigOmega_mul_prime_gpf hp (by linarith)]
  rw [←Nat.sub_add_cancel (genPrimeAt_and_genPrimorial_spec (n+1)).2.1.pos] at hk
  exact power_stretch_reverse_backfill_omega_lt (by linarith : 1 ≤ j)
    (cofactor_head_clear hc) (hl.trans_lt hk)

theorem paid_pure_two {N p j n : ℕ} (hp : p.Prime) (hP : N < p)
    (hj : 2 ≤ j) (hl : j ≤ N) (hc : j.Coprime (genPrimorial n))
    (hk : N.sqrt < genPrimeAt (n+1)) : j.Prime ∧ IsPurePk 2 (p*j) := by
  have he : N < genPrimeAt (n+1)^2 := by
    rw [pow_two,←Nat.sqrt_lt]
    exact hk
  have ha := earlier_rank_cut hp hj hl hc he
  obtain ⟨hv,hw⟩ := clock_hyperbola hp.pos (by linarith : 1 ≤ j)
  have hh : (primeDivisorSupport p ∩ primeDivisorSupport j).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨h1,h2⟩ := mem_inter.mp hq
    obtain ⟨hpr,hdiv⟩ := (mem_primeDivisorSupport_iff hp.pos).mp h1
    have h := (mem_primeDivisorSupport_iff (by linarith : 1 ≤ j)).mp h2
    exact (hl.trans_lt hP).not_ge (((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdiv).symm.le.trans
      (Nat.le_of_dvd (by linarith) h.2))
  have h1 := clock_nonunit hp.two_le
  have h2 := clock_nonunit hj
  have h3 := clock_bounds hp.pos
  have h4 := clock_bounds (by linarith : 1 ≤ j)
  have hx := Nat.mul_pos hp.pos (by linarith : 0 < j)
  exact ⟨bigOmega_eq_one_imp_prime hj (by linarith),
    (clock_pure_iff hx).mpr ⟨Nat.sub_eq_zero_of_le (by linarith),by linarith⟩⟩

theorem paid_birth_cut {N p j n k : ℕ} (hp : p.Prime) (hP : N < p)
    (hh : genPrimeAt n ≤ N) (hc : j.Coprime (genPrimorial n))
    (hx : p*j ≤ N*N+2*N) (hk : IsPurePk k (p*j)) :
    k ≤ plog (genPrimorial n * (N*N+2*N)) - (n+1) := by
  have ht : p.Coprime (genPrimorial n) := hp.coprime_iff_not_dvd.mpr
    (fun h => (hh.trans_lt hP).not_ge (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p hp).mp h))
  exact pure_k_ceiling hk (Nat.coprime_mul_iff_left.mpr ⟨ht,hc⟩) hx

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
