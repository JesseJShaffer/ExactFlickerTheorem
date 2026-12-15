import RankRulerSchedule
import EarlierPowerBitmap
import PowerTailPayment
import OwnerPairs
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import ExactSpecies.RSC_canonicalDefinitions
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

open PowerBitmapAndBackfillClock ExactSpecies.RSC_canonicalDefinitions CubicRSCTrapezoidGrammar

def openOwners (N z : ℕ) := (ownerPairs N).filter
  (fun v => (v.2+1).Coprime (primorialUpTo z))

def pureOwners (N z : ℕ) := openOwners N z \ latePowers N z 1

theorem open_owner_over {N z : ℕ} {v : ℕ × ℕ} (he : v ∈ openOwners N z) :
    isZRough z (v.2+1) := by
  apply above_bank_iff.mpr
  intro p hp hd
  exact lt_of_not_ge fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd
    ((prime_dvd_primorialUpTo_iff hp).mpr h) (mem_filter.mp he).2

theorem pure_owner_purity {N z : ℕ} {v : ℕ × ℕ} (he : v ∈ pureOwners N z) :
    IsPurePk (bigOmega (pairAddress v)) (pairAddress v) := by
  obtain ⟨ht,hh⟩ := mem_sdiff.mp he
  have hv := (mem_filter.mp ht).1
  have hx : 1 ≤ pairAddress v := (Nat.zero_le _).trans_lt (paid_pair_spec hv).2.2.2.2.1
  rw [clock_pure_iff hx,and_iff_left rfl,repeatIndexDelta_eq_zero_iff_all_exp_one hx]
  intro q hq
  obtain ⟨hp,hd⟩ := (mem_primeDivisorSupport_iff hx).mp hq
  have hl : 1 ≤ eDepthExec (pairAddress v) q := (depth_gate hp hx).mpr (by rwa [pow_one])
  apply le_antisymm _ hl
  by_contra! h
  obtain ⟨hu,he⟩ := repeated_in_column hv hp
    ((depth_gate hp hx).mp (show 2 ≤ eDepthExec (pairAddress v) q from h))
  have hz := above_bank_iff.mp (open_owner_over ht) q hp
    (dvd_trans (by rw [pow_two];exact dvd_mul_right .. : q ∣ q^2) he)
  exact hh (mem_filter.mpr ⟨hv,q,mem_Ioc.mpr ⟨hz,hu⟩,hp,he⟩)

theorem open_owner_ceiling {N z r : ℕ} {v : ℕ × ℕ}
    (he : v ∈ openOwners N z) (hu : N < z^r) :
    2 ≤ bigOmega (pairAddress v) ∧ bigOmega (pairAddress v) ≤ r := by
  obtain ⟨_,hp,hj,hr,_,_⟩ := paid_pair_spec (mem_filter.mp he).1
  have ht := power_stretch_reverse_backfill_omega_lt (Nat.succ_pos v.2)
    (open_owner_over he) (hr.trans_lt (hu.trans_le (Nat.pow_le_pow_left (Nat.le_succ z) r)))
  rw [pairAddress,bigOmega_mul_prime_gpf hp (Nat.succ_pos _)]
  exact ⟨Nat.succ_le_succ (le_trans (clock_nonunit hj) (clock_bounds (Nat.succ_pos _))),ht⟩

theorem stable_owner_classes {N : ℕ} (hl : 568000 ≤ Nat.log 2 N)
    {v : ℕ × ℕ} (he : v ∈ pureOwners N (rankRuler N)) :
    ∃ k ∈ Icc 2 1136000, IsPurePk k (pairAddress v) := by
  have hr := rank_ruler_horizon hl
  exact ⟨_,mem_Icc.mpr (open_owner_ceiling (mem_sdiff.mp he).1 hr),pure_owner_purity he⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
