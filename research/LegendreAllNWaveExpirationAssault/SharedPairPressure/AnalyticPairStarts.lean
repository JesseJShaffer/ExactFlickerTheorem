import AnalyticFirstHits
import AnalyticSupplyHeight
import LagClipped
import LagScale
import CrossingRulerThreshold
import PairHeadRoom
import PairBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b t : ℕ}

theorem all_starts (b : ℕ) (ht : t ≤ gridRoot N) :
    columnStarts N b t ≤ firstHits (headRows N b) (gapPrimes 0 N) 1 := by
  have hd : Disjoint (gapPrimes (gridRoot N) N) (gapPrimes b t) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_Ioc.mp (mem_filter.mp hp).1).1.not_ge
      ((mem_Ioc.mp (mem_filter.mp hq).1).2.trans ht)
  have hs : gapPrimes (gridRoot N) N ∪ gapPrimes b t ⊆ gapPrimes 0 N := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨h,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,(mem_Ioc.mp h).2⟩,hp⟩
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨hp.pos,(mem_Ioc.mp h).2.trans (ht.trans (grid_root_le N))⟩,hp⟩
  unfold columnStarts firstHits
  rw [←sum_union hd]
  exact sum_le_sum_of_subset hs

theorem first_slot_budget (hl : 2^53 ≤ Nat.log 2 N) (ht : t ≤ gridRoot N) :
    200000000 * lagScale N * columnStarts N (icbrtNat N) t ≤ N := by
  obtain ⟨h1,_,_,h4⟩ := pair_head_room hl
  have h := first_hits_bound (N:=N) (M:=1) (le_trans (by norm_num) hl) le_rfl h4
    ((Nat.sqrt_le_self _).trans h1) (A:=headRows N (icbrtNat N)) (Subset.refl _)
    (Subset.refl (gapPrimes 0 N))
  have he := start_log_room (B:=lagScale N) (hl.trans (Nat.le_add_right ..))
  have hb : 0 < lagScale N := by unfold lagScale; positivity
  apply le_trans (Nat.mul_le_mul_left _ (all_starts _ ht))
  apply le_of_mul_le_mul_left _ hb
  linarith only [Nat.mul_le_mul_left 200000000 h, Nat.mul_le_mul_left N he]

theorem cube_pair_floor (hl : 2^53 ≤ Nat.log 2 N) :
    N ≤ 5000000 * lagScale N * (headRows N (icbrtNat N)).card := by
  have h := (icbrtNat_spec N).1
  have hl' := Nat.log_mono_right (b:=2) ((Nat.le_self_pow (by norm_num) _).trans h)
  have he : Nat.log 2 (icbrtNat N) + 1 ≤ lagScale N := by unfold lagScale; linarith
  exact (cube_clear_integer (pair_head_room hl).2.1 h (N*N)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5000000 he))

theorem column_start_share (hl : 2^53 ≤ Nat.log 2 N) (ht : t ≤ gridRoot N) :
    40 * columnStarts N (icbrtNat N) t ≤ (headRows N (icbrtNat N)).card := by
  have hb : 0 < 5000000 * lagScale N := by unfold lagScale; positivity
  apply le_of_mul_le_mul_left _ hb
  linarith only [first_slot_budget hl ht,cube_pair_floor hl]

theorem duplicate_share (hl : 2^53 ≤ Nat.log 2 N) :
    40*(N:ℚ)^2/icbrtNat N ≤ ((headRows N (icbrtNat N)).card:ℚ)^2/40 := by
  have h := cube_pair_floor hl
  have h3 := (pair_head_room hl).2.2.1
  have hp : 0 < icbrtNat N := lt_of_lt_of_le (by unfold lagScale; positivity) h3
  have he := Nat.pow_le_pow_left h 2
  have ha := Nat.mul_le_mul_right ((headRows N (icbrtNat N)).card^2) h3
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show 40*N^2*40 ≤ (headRows N (icbrtNat N)).card^2*icbrtNat N from
    by linarith only [ha,he])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
