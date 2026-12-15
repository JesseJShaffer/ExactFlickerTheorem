import RemoteColumns
import OwnerDividendColumns
import ExactSpecies.SignedRSC_CarrierBridge
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open ExactSpecies.SignedRSC_CarrierBridge
open PrimePulseGenerator.FactorialPrimorialGeneratorSource

def echoedGaps (M j : ℕ) :=
  j.primeFactors.biUnion fun p => powerStrikeInterval 0 M p

theorem echoed_gaps_iff {M j t : ℕ} :
    t ∈ echoedGaps M j ↔ 0 < t ∧ t ≤ M ∧ ∃ p ∈ j.primeFactors, p ∣ t := by
  simp only [echoedGaps,mem_biUnion,powerStrikeInterval,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨p,hp,⟨h,k⟩,hh⟩
    exact ⟨h,k,p,hp,hh⟩
  · rintro ⟨h,k,p,hp,hh⟩
    exact ⟨p,hp,⟨h,k⟩,hh⟩

theorem column_rank_log {j N : ℕ} (hj : 0 < j) (hn : j ≤ N) :
    j.primeFactors.card ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
  have he : 2^j.primeFactors.card ≤ ∏ p ∈ j.primeFactors, p := by
    rw [←prod_const]
    exact prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact he.trans ((Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)).trans hn)

theorem echoed_gaps_count {N j J z : ℕ} (hj : j ∈ remoteColumns N z J) (M : ℕ) :
    z*(echoedGaps M j).card ≤ Nat.log 2 N * M := by
  obtain ⟨hi,hc⟩ := mem_filter.mp (mem_filter.mp hj).1
  obtain ⟨hp,hu⟩ := mem_Icc.mp hi
  have hx := column_rank_log (by linarith only [hp] : 0<j) hu
  refine (Nat.mul_le_mul_left z card_biUnion_le).trans ?_
  rw [mul_sum]
  apply le_trans _ (Nat.mul_le_mul_right M hx)
  rw [←smul_eq_mul,←sum_const]
  refine sum_le_sum fun p h => ?_
  have ht := Nat.prime_of_mem_primeFactors h
  have hg : z < p := lt_of_not_ge fun a => Nat.not_coprime_of_dvd_of_dvd ht.one_lt
    (Nat.dvd_of_mem_primeFactors h) ((prime_dvd_primorialUpTo_iff ht).mpr a) hc
  rw [powerStrikeInterval_card_eq_floor_diff (Nat.zero_le M) ht.pos,Nat.zero_div,Nat.sub_zero]
  exact (Nat.mul_le_mul_right _ hg.le).trans (Nat.mul_div_le _ _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
