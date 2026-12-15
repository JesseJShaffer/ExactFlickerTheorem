import RulerHeadFit
import BandTransferScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import PowerTailPayment
import EarlierPowerBitmap
import OwnerPairs
import Topologies.Domains.ExactExponentDomains_PrimeEx
import ExactSpecies.RSC_canonicalDefinitions
import CuborialOwnerLanes
import SharedSquareBudget
import BitmapTurnPressure
import EarlierClipCharge
import OwnerTurnoverRead
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open FirstWave PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Topologies.Domains.ExactExponentDomains_PrimeEx ExactSpecies.RSC_canonicalDefinitions

theorem static_front_read {N n : ℕ} (hl : sharedHead N < genPrimeAt (n+1))
    {v : ℕ × ℕ}
    (hv : v ∈ ownerPairs N \ latePowers N (sharedHead N) 1) :
    IsPurePk (bigOmega (pairAddress v)) (pairAddress v) ↔
      staticClean (genPrimorial n) (pairAddress v) := by
  obtain ⟨ha,he⟩ := mem_sdiff.mp hv
  apply paid_bitmap_purity ha
  intro h
  obtain ⟨hm,q,hq,hp,hd⟩ := mem_filter.mp h
  obtain ⟨hg,hu⟩ := mem_Ioc.mp hq
  have hc : sharedHead N < q := lt_of_not_ge fun hi =>
    (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 q hg (hi.trans_lt hl) hp
  exact he (mem_filter.mpr ⟨hm,q,mem_Ioc.mpr ⟨hc,hu⟩,hp,hd⟩)

theorem shared_ruler_pressure {N n k : ℕ} (hl : 3072 ≤ Nat.log 2 N)
    (hs : ¬ ShellPrime N) (hh : genPrimeAt n ≤ sharedHead N)
    (hk : 2^k ≤ sharedHead N) (hp : 76800000 ≤ k)
    {u d : ℕ → ℕ} (hr : isReturn N (turnScale N) ((genPrimorial n)^3) u d) :
    let T := turnScale N
    2197*(N:ℤ)^2 < 300*(2*pricedFront N (N/T) (sharedHead N) 1 +
      ownerTurns N (N/T) N T ((genPrimorial n)^3) u d) := by
  intro T
  have h0 : 1020 ≤ Nat.log 2 N := by linarith
  have h1 := (block_floor h0).2.2
  have hm := full_pressure h1 hs
  have hn : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le _)
  have he := turn_consumption h0 (pow_pos hn _) (cuborial_fit hl hh) hr
  have hf := common_head_cost hl (Nat.div_le_self N T) hk
  have hp' : (76800000:ℤ) ≤ k := by exact_mod_cast hp
  have hb := (mul_le_mul_of_nonneg_right hp' (abs_nonneg _)).trans hf
  have h3 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 76800000)).trans hb
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 200)).trans he
  linarith only [hm,h3,h4]

theorem common_turns_forced {N k : ℕ} (hk : 76800000 ≤ k) (hl : 2^k ≤ sharedHead N) (hs : ¬ ShellPrime N) :
    ∃ n, genPrimeAt n ≤ sharedHead N ∧ sharedHead N < genPrimeAt (n+1) ∧
      (∃ u d, isReturn N (turnScale N) ((genPrimorial n)^3) u d) ∧
      ∀ u d, isReturn N (turnScale N) ((genPrimorial n)^3) u d →
        let T := turnScale N
        2197*(N:ℤ)^2 < 300*(2*pricedFront N (N/T) (sharedHead N) 1 +
          ownerTurns N (N/T) N T ((genPrimorial n)^3) u d) := by
  have hh : 6 ≤ sharedHead N := (le_trans (by norm_num : 6 ≤ 2^3)
    (Nat.pow_le_pow_right (by norm_num) (by linarith : 3 ≤ k))).trans hl
  obtain ⟨n,ha,hb⟩ := last_head (by linarith : 2 ≤ sharedHead N)
  have hm : 3072 ≤ Nat.log 2 N := (Nat.le_div_iff_mul_le (by norm_num : 0 < 512)).mp hh
  obtain ⟨u,d,hr,_⟩ := return_on_cuborial hm ha
  exact ⟨n,ha,hb,⟨u,d,hr⟩,fun _ _ h => shared_ruler_pressure hm hs ha hl hk h⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
