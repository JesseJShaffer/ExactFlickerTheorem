import AnalyticPairStarts
import AnalyticLiftedBarrier
import PairHeadRoom
import PairBandRead
import PairRates
import PairBalance
import HighPairSeparation
import LagBudget
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N t : ℕ}

theorem large_pair_order (hl : 2^53 ≤ Nat.log 2 N) : (2^216)^3 ≤ N :=
  height_order (pair_head_room hl).2.1 (icbrtNat_spec N).1

theorem large_pair_inputs (hl : 2^53 ≤ Nat.log 2 N) :
    let b := icbrtNat N
    2 ≤ b ∧ b ≤ N.sqrt ∧ pairRate N b N.sqrt ≤ 7/30 ∧ pairRate N b (gridRoot N) ≤ 3/10 := by
  have ho := large_pair_order hl
  obtain ⟨h2,hu⟩ := short_lift_range ((by norm_num : 8 ≤ (2^216)^3).trans ho)
  exact ⟨h2,hu,pair_rates ho (icbrtNat_spec N).2 hu⟩

/-- The losses from first hits and repeated pair owners have different dimensions. -/
theorem joint_pair_bound (hl : 2^53 ≤ Nat.log 2 N) (ht : t ≤ gridRoot N)
    {r : ℚ} (hr : 0 ≤ r) (hc : pairRate N (icbrtNat N) t ≤ r) :
    let b := icbrtNat N
    let A := ((headRows N b).card:ℚ)
    (max 0 (39*A/40 - bandRead N b t))^2 ≤
      r * (uniqueExposure N b t + A^2/40) := by
  let b := icbrtNat N
  let A := ((headRows N b).card:ℚ)
  obtain ⟨h2,hs,_⟩ := large_pair_inputs hl
  have hsum : A ≤ (bandRead N b t:ℚ) + columnStarts N b t + afterBoth N b t := by
    unfold A
    exact_mod_cast pair_balance b (ht.trans (grid_root_le N))
  have hhit : 40 * (columnStarts N b t:ℚ) ≤ A := by unfold A; exact_mod_cast column_start_share hl ht
  have h : max 0 (39*A/40 - bandRead N b t) ≤ (afterBoth N b t:ℚ) :=
    max_le (by positivity) (by linarith only [hsum,hhit])
  have hh := joint_pair_cost (icbrtNat_spec N).2 h2 (hs.trans (outer_cut_ge N)) (ht.trans (grid_root_le N))
  refine (pow_le_pow_left₀ (le_max_left ..) h 2).trans ((after_both_square _ _ _).trans ?_)
  exact mul_le_mul hc (hh.trans (add_le_add le_rfl (duplicate_share hl))) (by positivity) hr

theorem pair_cost_small {A C U r x : ℚ} (hA : 0 < A) (hr : 0 ≤ r) (hx : x < 39/40)
    (h : (max 0 (39*A/40-C))^2 ≤ r*(U+A^2/40)) (hu : U ≤ 3*A^2)
    (hk : r*(3+1/40) < (39/40-x)^2) : x*A < C := by
  by_contra! hc
  have hp : 0 ≤ (39/40-x)*A := mul_nonneg (sub_nonneg.mpr hx.le) hA.le
  have hw : (39/40-x)*A ≤ max 0 (39*A/40-C) :=
    le_trans (by linarith only [hc]) (le_max_right ..)
  have hh := (pow_le_pow_left₀ hp hw 2).trans h
  linarith only [hh, mul_le_mul_of_nonneg_left hu hr, mul_lt_mul_of_pos_right hk (pow_pos hA 2)]

theorem large_head_pos (hl : 2^53 ≤ Nat.log 2 N) :
    0 < ((headRows N (icbrtNat N)).card:ℚ) := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) (large_pair_order hl)
  have he := Nat.pos_of_mul_pos_left (hn.trans_le (cube_pair_floor hl))
  exact_mod_cast he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
