import AnalyticPositiveStack
import AnalyticColumnScale
import AnalyticColumnRead
import AnalyticLayerDensity
import BandSchedule
import GatedColumn
import RankRulerSchedule
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


theorem stacked_interval_count {T d a : ℕ} (x : ℕ) (hd : 1 ≤ d)
    (hc : d.Coprime (primorialUpTo (2^(2^a)))) (hr : d*(2^(2^a))^200 ≤ T) :
    ((2^a:ℕ):ℝ) * |d*((gatedColumn x T (primorialUpTo (2^(2^a))) d).card:ℝ) -
      unitShare (2^(2^a))*T| * 1024 ≤ T := by
  have h := positive_stack (i:=0) (column_dominates x T) (column_seed x T) hd hc hr
  rw [column_read_eq x T _ hd,columnSlack,le_div_iff₀ (by unfold layerWeight;positivity : (0:ℝ) <
    ((2^a:ℕ):ℝ)*layerWeight 0)] at h
  rw [show layerWeight 0 = 1024 by rfl,Nat.cast_ofNat] at h
  rwa [mul_assoc,mul_left_comm]

theorem short_stack_room {d N : ℕ} (hl : 568000 ≤ Nat.log 2 N) (hd : d ≤ N.sqrt) :
    d*(rankRuler N)^200 ≤ N := by
  have hx : d*d ≤ N := (Nat.mul_le_mul hd hd).trans (Nat.sqrt_le _)
  have he : (rankRuler N)^200*(rankRuler N)^200 ≤ N := by
    rw [←pow_add,rankRuler,←pow_mul]
    refine (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_).trans
      (Nat.pow_log_le_self _ (show N ≠ 0 by linarith only [hl,Nat.log_le_self 2 N]))
    linarith only [(bank_scale hl).1,Nat.zero_le (bankExponent N)]
  rcases le_total d ((rankRuler N)^200) with h|h
  · exact (Nat.mul_le_mul_right _ h).trans (he)
  exact (Nat.mul_le_mul_left _ h).trans (hx)

theorem short_stack_cap {d N : ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hd : 1 ≤ d) (hs : d ≤ N.sqrt) (hc : d.Coprime (primorialUpTo (rankRuler N))) :
    bankExponent N*d*(gatedColumn (N*N) (2*N) (primorialUpTo (rankRuler N)) d).card ≤ 5*N := by
  have ht := stacked_interval_count (a:=Nat.log 2 (Nat.log 2 N/568000)) (N*N) hd hc
    ((short_stack_room hl hs).trans (Nat.le_mul_of_pos_left N (by norm_num : 0<2)))
  let b := bankExponent N
  let z := rankRuler N
  let w : ℝ := (gatedColumn (N*N) (2*N) (primorialUpTo z) d).card
  change (b:ℝ)*|d*w-unitShare z*((2*N:ℕ):ℝ)| * 1024 ≤ ((2*N:ℕ):ℝ) at ht
  push_cast at ht
  obtain ⟨h0,h1⟩ := unit_share_bounds b
  have hu : (b:ℝ)*unitShare z ≤ 2 := by
    change (b:ℝ)*unitShare (2^b) ≤ 2
    linarith only [h1,h0]
  have hv := mul_le_mul_of_nonneg_left (le_abs_self ((d:ℝ)*w-unitShare z*(2*N)))
    (Nat.cast_nonneg (α:=ℝ) b)
  have hf : (b:ℝ)*d*w ≤ 5*N := by
    linarith only [ht,hv,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) N),
      Nat.cast_nonneg (α:=ℝ) N]
  unfold w at hf
  exact_mod_cast hf

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
