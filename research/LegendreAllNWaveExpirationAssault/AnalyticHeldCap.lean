import AnalyticColumnLift
import AnalyticLayerDensity
import AnalyticReferenceHead
import RankRulerSchedule
import HeldColumnRows
import GatedColumn
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem column_stack_scale {d N : ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hd : 1 ≤ d) (hs : d ≤ N.sqrt) (hc : d.Coprime (primorialUpTo (rankRuler N))) (s : ℕ) :
    20*bankExponent N*d*
      (gatedColumn (N*N+s) (2*N-N/3) (primorialUpTo (rankRuler N)) d).card ≤
      41*(2*N-N/3) := by
  let H := 2*N-N/3
  have hh : N ≤ H := by
    unfold H
    exact Nat.le_sub_of_add_le (by linarith only [Nat.div_le_self N 3])
  have hm := (short_stack_room hl hs).trans hh
  have ht := stacked_interval_count (a:=Nat.log 2 (Nat.log 2 N/568000)) (N*N+s) hd hc hm
  let b := bankExponent N
  let z := rankRuler N
  let m := (gatedColumn (N*N+s) H (primorialUpTo z) d).card
  change (b:ℝ)*|d*(m:ℝ)-unitShare z*H| * 1024 ≤ H at ht
  obtain ⟨h0,h1⟩ := unit_share_bounds b
  have hu : (b:ℝ)*unitShare z ≤ 2 := by
    change (b:ℝ)*unitShare (2^b) ≤ 2
    linarith only [h1,h0]
  have hv := mul_le_mul_of_nonneg_left (le_abs_self ((d:ℝ)*m-unitShare z*H))
    (Nat.cast_nonneg (α:=ℝ) b)
  have hf : 20*(b:ℝ)*d*m ≤ 41*H := by
    linarith only [ht,hv,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) H),
      Nat.cast_nonneg (α:=ℝ) H]
  exact_mod_cast hf

theorem stacked_demand_bound {d N : ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hd : 1 ≤ d) (hs : d ≤ N.sqrt) (hc : d.Coprime (primorialUpTo (rankRuler N))) (D : ℕ) :
    20*bankExponent N*d*heldDemand N (rankRuler N) D d ≤ 41*heldVolume N := by
  apply (Nat.mul_le_mul_left _ (held_demand_fits (rank_ruler_under hl).2 D d)).trans
  rw [mul_sum]
  have h := sum_le_sum (s:=range (N/3)) fun i _ => column_stack_scale hl hd hs hc i
  rw [sum_const,card_range,smul_eq_mul] at h
  exact h.trans_eq (by rw [heldVolume,mul_left_comm])
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
