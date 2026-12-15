import AnalyticPrimeTones
import AnalyticClippedAxis
import AnalyticRulerPhase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def sourceRate (p : ℕ) : ℝ := p*Real.log p

theorem source_rate_mono : Monotone sourceRate := by
  intro a b h
  have aux (t : ℕ) : 0 ≤ Real.log (t:ℝ) := by
    rcases Nat.eq_zero_or_pos t with he|he
    · simp [he]
    exact Real.log_nonneg (by exact_mod_cast he)
  rcases Nat.eq_zero_or_pos a with he|he
  · simp only [sourceRate,he,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (aux b)
  have ht : (a:ℝ) ≤ b := by exact_mod_cast h
  exact mul_le_mul ht (Real.log_le_log (by exact_mod_cast he) ht) (aux a) (by positivity)

theorem source_rate_zero : sourceRate 0 = 0 := by simp [sourceRate]

theorem source_rate_nonneg (p : ℕ) : 0 ≤ sourceRate p :=
  source_rate_zero ▸ source_rate_mono (Nat.zero_le p)

theorem spectrum_by_increments (A U : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ (Ioc A U).filter Nat.Prime, (sourceRate p:ℂ)*f p =
    ∑ z ∈ range U, ((sourceRate (z+1)-sourceRate z:ℝ):ℂ) *
      ∑ p ∈ (Ioc (max A z) U).filter Nat.Prime, f p := by
  have hs (z : ℕ) : (Ioc (max A z) U).filter Nat.Prime =
      ((Ioc A U).filter Nat.Prime).filter (fun p => z < p) := by
    ext
    simp only [mem_filter,mem_Ioc,max_lt_iff]
    tauto
  simp_rw [hs]
  simp only [sum_filter (s:=(Ioc A U).filter Nat.Prime),mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=range U)]
  refine sum_congr rfl fun p hp => ?_
  have hh := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have ht : (range U).filter (fun z => z<p) = range p := by
    ext z
    simp only [mem_range,mem_filter]
    exact and_iff_right_of_imp fun h => h.trans_le hh
  rw [←sum_filter,ht,←sum_mul,←Complex.ofReal_sum,sum_range_sub,source_rate_zero,sub_zero]

theorem source_tone_bound {A U D R V : ℕ} {Z : ℝ}
    (h : axisRoom A U D R V) (he : D=R^4) (ha : A ≤ U)
    (hz : (A:ℝ)^2 ≤ 30*Z) (hz' : Z ≤ (R:ℝ)^4*A^2) :
    (R:ℝ)*‖∑ p ∈ (Ioc A U).filter Nat.Prime, (sourceRate p:ℂ)*wavePhase (-Z/p)‖ ≤
      sourceRate U*(9*V*((Nat.log 2 A:ℝ)+2)*A) := by
  rw [spectrum_by_increments A U (fun p => wavePhase (-Z/p))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  trans ∑ z ∈ range U, (sourceRate (z+1)-sourceRate z)*(9*V*((Nat.log 2 A:ℝ)+2)*A)
  · refine sum_le_sum fun z hz0 => ?_
    have hn := sub_nonneg.mpr (source_rate_mono (Nat.le_succ z))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (prime_tone_bound h he (le_max_left A z)
      (max_le ha (mem_range.mp hz0).le) hz hz') hn
  rw [←sum_mul,sum_range_sub,source_rate_zero,sub_zero]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
