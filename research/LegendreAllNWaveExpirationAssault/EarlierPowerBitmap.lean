import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.FLogCurves.StageRulers
import FlickerWaveform.EuclideanAnchorBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import ExactSpecies.RSC_canonicalDefinitions
import Topologies.Domains.ExactExponentDomains_PrimeEx
import OwnerPairs
import PowerTailPayment
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PowerBitmapAndBackfillClock FLogPLogGLogCurves FlickerWaveform.EuclideanAnchorBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion ExactSpecies.RSC_canonicalDefinitions
open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem native_bitmap {n q : ℕ} (hq : q ∣ genPrimorial n) (x : ℕ) :
    (q^2 ∣ x ↔ q^2 ∣ x%(genPrimorial n)^2) ∧
    (q^3 ∣ x ↔ q^3 ∣ x%(genPrimorial n)^3) := by
  have he : primorialAnchor.prod (n+1) = genPrimorial n := by
    rw [generated_mark]
    exact (sc_ef07_anchor_prod_eq_stage_and_lighthouses (n+1)).1
  have hg : q ∣ primorialAnchor.prod (n+1) := he ▸ hq
  have h2 := (higher_anchor_power_locks (r := x%(genPrimorial n)^2) hg (x/(genPrimorial n)^2)).1
  have h3 := (higher_anchor_power_locks (r := x%(genPrimorial n)^3) hg (x/(genPrimorial n)^3)).2
  obtain ⟨ha,hb⟩ := sc_ef02_squareorial_cuborial_pow_identities (n+1)
  rw [ha,he,mul_comm,Nat.div_add_mod] at h2
  rw [hb,he,mul_comm,Nat.div_add_mod] at h3
  exact ⟨h2,h3⟩

theorem repeated_in_column {q N : ℕ} {v : ℕ × ℕ} (hv : v ∈ ownerPairs N)
    (hq : q.Prime) (he : q^2 ∣ pairAddress v) :
    q ≤ N ∧ q^2 ∣ v.2+1 := by
  obtain ⟨hl,hp,_,hu,_,_⟩ := paid_pair_spec hv
  have hh : q ≠ v.1 := by
    intro h
    rw [h,pow_two,pairAddress,Nat.mul_dvd_mul_iff_left hp.pos] at he
    exact (hu.trans_lt hl).not_ge (Nat.le_of_dvd (Nat.succ_pos _) he)
  have hc := hq.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp hh)
  have hd := (hc.pow_left 2).dvd_of_dvd_mul_left he
  exact ⟨(Nat.le_of_dvd (Nat.succ_pos _)
    (dvd_trans (by rw [pow_two]; exact dvd_mul_right q q : q ∣ q^2) hd)).trans hu,hd⟩

def staticClean (W x : ℕ) := ∀ q : ℕ, q.Prime → q ∣ W → ¬q^2 ∣ x%W^2

theorem paid_bitmap_purity {n N : ℕ} {v : ℕ × ℕ} (hv : v ∈ ownerPairs N)
    (ht : v ∉ latePowers N (genPrimeAt n) 1) :
    IsPurePk (bigOmega (pairAddress v)) (pairAddress v) ↔
      staticClean (genPrimorial n) (pairAddress v) := by
  have hx : 1 ≤ pairAddress v := (Nat.zero_le _).trans_lt (paid_pair_spec hv).2.2.2.2.1
  rw [clock_pure_iff hx,and_iff_left rfl,repeatIndexDelta_eq_zero_iff_all_exp_one hx]
  constructor
  · intro h q hp hd hs
    have hi := (native_bitmap hd _).1.mpr hs
    have hq : q ∈ primeDivisorSupport (pairAddress v) :=
      (mem_primeDivisorSupport_iff hx).mpr ⟨hp,dvd_trans
        (by rw [pow_two]; exact dvd_mul_right _ _) hi⟩
    have he := (depth_gate hp hx).mpr hi
    rw [h q hq] at he
    norm_num at he
  intro hs q hq
  obtain ⟨hp,hd⟩ := (mem_primeDivisorSupport_iff hx).mp hq
  have hl : 1 ≤ eDepthExec (pairAddress v) q := (depth_gate hp hx).mpr (by rwa [pow_one])
  apply le_antisymm _ hl
  by_contra! hh
  have hi := (depth_gate hp hx).mp (show 2 ≤ eDepthExec (pairAddress v) q from hh)
  by_cases hc : q ∣ genPrimorial n
  · exact hs q hp hc ((native_bitmap hc _).1.mp hi)
  have hk := lt_of_not_ge (mt ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 q hp).mpr hc)
  obtain ⟨hu,he⟩ := repeated_in_column hv hp hi
  exact ht (mem_filter.mpr ⟨hv,q,mem_Ioc.mpr ⟨hk,hu⟩,hp,he⟩)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
