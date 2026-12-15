import AnalyticLagQuota
import LagWindow
import LagScale
import LagPower
import LagPeerCount
import LagExact
import ReciprocalBankScale
import LegendreClosure.KorialFTDMFilterBank
import CrossingRulerThreshold
import TurnResidual
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar FirstWave
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N k r M : ℕ} {A : Finset ℕ}

/-- Estimate distinct active proper sources on arbitrary screened subsets. -/
theorem occupied_source_limit (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N)
    (hr : (phaseFactor N).sqrt ≤ r) (ha : A ⊆ (shellSet N).filter (isZRough r)) :
    k*lagScale N * ((gapPrimes 0 N).filter fun p =>
      0 < LegendreClosure.KorialFTDMFilterBank.channelHitCount A p).card < N := by
  rw [←lag_active_count]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (lag_quota_cost hk hl hr ha (Subset.refl _))
  exact sum_le_sum fun _ _ => min_le_min_right _ Nat.one_le_two_pow

/-- The same clock works on the whole window and every subcollection of its slots.
    The count error has no remaining contact, rank or prime assumptions. -/
theorem lag_prime_approximation (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N)
    (ha : A ⊆ pulse1Survivors 2 N (icbrtNat (N*N+2*N)))
    (hm : 1 ≤ M) (hq : M ≤ lagQuota N k) :
    (A.filter Nat.Prime).card ≤ (lagLight A M).card ∧
    k * lagScale N * ((lagLight A M).card - (A.filter Nat.Prime).card) < N := by
  have he := lag_peers_exact ha (icbrtNat_spec _).2 hm
  have hf := (short_scale_room (lag_power_room hk hl).1).2.1
  have hr := (Nat.sqrt_le_sqrt ((Nat.le_self_pow (by norm_num : (9:ℕ) ≠ 0) _).trans hf)).trans
    (outer_cut_ge N)
  have ha' : A ⊆ (shellSet N).filter (isZRough (icbrtNat (N*N+2*N))) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp (ha hx)
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩
  have h := lag_light_quota hk hl hr ha' hq
  rw [he,mul_add,add_lt_add_iff_left] at h
  rw [he,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right ..,h⟩

theorem lag_shell_survives (hk : 1 ≤ k) (hl : 200000*k*(128+k) ≤ Nat.log 2 N)
    (h : N ≤ k*lagScale N *
      (lagLight (pulse1Survivors 2 N (icbrtNat (N*N+2*N))) (lagQuota N k)).card) :
    ShellPrime N := by
  have ha := (lag_prime_approximation hk hl (Subset.refl _) Nat.one_le_two_pow le_rfl).2
  have hp : 0 < ((pulse1Survivors 2 N (icbrtNat (N*N+2*N))).filter Nat.Prime).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.sub_zero] at ha
    exact ha.not_ge h
  obtain ⟨p,hs⟩ := card_pos.mp hp
  obtain ⟨hu,ht⟩ := mem_filter.mp hs
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1
  exact ⟨p,ht,ha,by nlinarith only [hb]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
