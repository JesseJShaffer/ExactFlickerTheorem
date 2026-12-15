import AnalyticFactorialShift
import ChargedColumns
import ExactCarryArea
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem logs_at_quotients {a b : ℕ} (h : a ≤ b) :
    Real.log (b.factorial:ℝ) - Real.log (a.factorial:ℝ) =
    ∑ v ∈ Ioc a b, Real.log (v:ℝ) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero b),←ih]
    ring

theorem projected_columns (N H L d : ℕ) :
    projectedLog N H L d = ∑ s ∈ range L,
      ∑ v ∈ markedColumn (N*N+s) H d, Real.log (v:ℝ) := by
  rw [projectedLog,shiftLog,shiftLog,←sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [markedColumn,add_right_comm (N*N) H s,
    logs_at_quotients (Nat.div_le_div_right (Nat.le_add_right (N*N+s) H))]

noncomputable def logAtBase (N d : ℕ) := 2*Real.log N - Real.log d

theorem mark_rung_gap {N H L d s v : ℕ} (hn : 0 < N) (hd : 0 < d)
    (hl : H+L ≤ 2*N) (hs : s ∈ range L) (hv : v ∈ markedColumn (N*N+s) H d) :
    |Real.log v - logAtBase N d| ≤ 2/(N:ℝ) := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hv
  have ht := (Nat.div_lt_iff_lt_mul hd).mp h1
  have hu := (Nat.le_div_iff_mul_le hd).mp h2
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ha : (N:ℝ)*N < v*d := by exact_mod_cast lt_of_le_of_lt (Nat.le_add_right _ _) ht
  have hb : (v:ℝ)*d ≤ N*N+2*N := by
    exact_mod_cast hu.trans (by linarith only [mem_range.mp hs,hl])
  have hv' : (0:ℝ) < v := pos_of_mul_pos_left ((mul_pos hn' hn').trans ha) hd'.le
  have he : Real.log v-logAtBase N d = Real.log ((v:ℝ)*d/(N*N)) := by
    rw [logAtBase,Real.log_div (by positivity) (by positivity),
      Real.log_mul hv'.ne' hd'.ne', Real.log_mul hn'.ne' hn'.ne']
    ring
  have hh := Real.log_nonneg ((one_le_div (mul_pos hn' hn')).mpr ha.le)
  rw [he,abs_of_nonneg hh]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith only [hb]

theorem projected_area_error {N H L d : ℕ} (hn : 0 < N) (hd : 0 < d)
    (hl : H+L ≤ 2*N) :
    |projectedLog N H L d - phaseArea (N*N) H L d * logAtBase N d| ≤
      phaseArea (N*N) H L d * (2/(N:ℝ)) := by
  rw [projected_columns,←marked_area hd,Nat.cast_sum,sum_mul,sum_mul,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun s hs => ?_
  rw [←nsmul_eq_mul,←nsmul_eq_mul,←sum_const,←sum_const,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => mark_rung_gap hn hd hl hs hv)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
