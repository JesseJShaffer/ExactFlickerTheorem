import AnalyticBilateralStop
import AnalyticGridInterior
import AnalyticGridTurn
import AnalyticSignedHead
import AnalyticTowerGain
import BilateralDigits
import LagPower
import LagScale
import ReciprocalBankScale
import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}


open RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
variable {k : ℕ}

def innerGridHead (N k : ℕ) := 2^(lagDepth N k / 100)

theorem interior_depth (hk : 1 ≤ k) (hl : 200000*k*(4500+k) ≤ Nat.log 2 N) :
    32 ≤ innerGridHead N k ∧ 30 ≤ Real.log (innerGridHead N k) ∧
    innerGridHead N k ^ 100 ≤ lagQuota N k := by
  have he : 4500+k ≤ lagDepth N k := by
    rw [lagDepth, Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact hl
  have hi : 45 ≤ lagDepth N k / 100 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr (by linarith)
  have hu : 2^45 ≤ innerGridHead N k := Nat.pow_le_pow_right (by norm_num) hi
  have hp := Real.log_le_log (show (0:ℝ) < 2^45 by positivity)
    (show (2:ℝ)^45 ≤ innerGridHead N k by exact_mod_cast hu)
  rw [Real.log_pow] at hp
  norm_num at hp
  refine ⟨le_trans (by norm_num) hu,by linarith [log_two_atanh_threeTerm_sandwich.1],?_⟩
  rw [innerGridHead,←pow_mul,lagQuota]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self ..)

theorem grid_gain_scale (hb : 32 ≤ b)
    (hl : 30 ≤ Real.log b) (hz : b^100 ≤ gridRoot N) :
    1000 * headGain (gridRoot N) ≤ 983 * (lagScale N:ℝ) := by
  obtain ⟨hr,hh⟩ := grid_tower_depth hb hl hz
  have hg := tower_gain hr hh
  have hzc : gridRoot N ^ 3 ≤ (2^lagScale N)^2 := by
    have ht : N+1 ≤ 2^lagScale N :=
      le_trans (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (icbrtNat_spec (N*N+2*N)).1.trans
      ((show N*N+2*N ≤ (N+1)^2 by nlinarith).trans (Nat.pow_le_pow_left ht 2))
  have hzp : 0 < gridRoot N := Nat.zero_lt_of_lt hr
  have hq := Real.log_le_log (show 0 < (gridRoot N:ℝ)^3 by positivity)
    (show (gridRoot N:ℝ)^3 ≤ ((2:ℝ)^lagScale N)^2 by exact_mod_cast hzc)
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at hq
  norm_num at hq
  linarith only [hq,hg,mul_le_mul_of_nonneg_left log_two_atanh_threeTerm_sandwich.2
    (Nat.cast_nonneg (lagScale N) : (0:ℝ) ≤ lagScale N),Nat.cast_nonneg
      (α:=ℝ) (lagScale N)]

theorem interior_costs (hk : 1 ≤ k) (hl : 200000*k*(4500+k) ≤ Nat.log 2 N) :
    let c := gridStop N k
    let b := innerGridHead N k
    b ≤ gridRoot N ∧
    1000 * headGain (gridRoot N) ≤ 983 * (lagScale N:ℝ) ∧
    1367 * (N:ℝ) * headGain (gridRoot N) < 1000 * gridMargin N c b := by
  intro c b
  have hu : 200000*k*(128+k) ≤ Nat.log 2 N := le_trans
    (Nat.mul_le_mul_left _ (show 128+k ≤ 4500+k by linarith)) hl
  obtain ⟨hl',_,hf,_⟩ := lag_power_room hk hu
  obtain ⟨hc,_⟩ := grid_suffix_small hk hu
  obtain ⟨hb,hlog,hbq⟩ := interior_depth hk hl
  have he : 2 ≤ lagScale N^2 := by
    apply le_trans _ (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) _)
    unfold lagScale
    linarith
  have ht : lagQuota N k ≤ lagQuota N k * lagScale N ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt he)
  have hw : b^100 ≤ lagQuota N k * lagScale N ^ 2 := hbq.trans ht
  have hp : gridStop N k * (lagQuota N k * lagScale N ^ 2) ≤ N := Nat.div_mul_le_self ..
  have h2 : 2 ≤ lagQuota N k * lagScale N ^ 2 :=
    he.trans (Nat.le_mul_of_pos_left _ (show 0 < lagQuota N k from pow_pos (by norm_num) _))
  have hd : 2*c ≤ N := by rw [mul_comm]; exact (Nat.mul_le_mul_left c h2).trans hp
  have hfit : b^100*c ≤ N := by rw [mul_comm]; exact (Nat.mul_le_mul_left c hw).trans hp
  have ha : b^100 ≤ gridRoot N := by
    apply le_icbrtNat_of_cube_le
    have h3 := Nat.pow_le_pow_left (hw.trans hf) 3
    rw [←pow_mul (phaseFactor N)] at h3
    exact (h3.trans (short_scale_room hl').2.1).trans
      ((Nat.le_mul_self N).trans (Nat.le_add_right ..))
  have ha' := (Nat.le_self_pow (by norm_num : (100:ℕ) ≠ 0) b).trans ha
  have hn := hb.trans (ha'.trans (grid_root_le N))
  exact ⟨ha',grid_gain_scale hb hlog ha,
    grid_inner_floor (le_trans (by norm_num) hn) hc hd hb hlog ha hfit⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
